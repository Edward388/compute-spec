"""First step on a new machine: the right versions, a GPU that PyTorch can use, and arithmetic that is right to the last bit.
usage: machine_check.py TORCH_VERSION [cuda|cpu] [--spoil N]
The GPU answers the questions in machine_bits.txt (right bits written down beforehand, from fractions in Python; no tolerance), once with kernels compiled with the options of our own kernels and once through PyTorch's operations.
Before that, for each item one wrong answer of a typical fault is put in, and it must be noticed under the name of that item. --spoil N: item N is computed wrong, to see that the whole program then ends as FAIL.
At the end the same questions with bad compiler options (joined a*b+c, subnormal numbers set to 0, fast-math): for information, a compiler may ignore an option.
Every answer goes to $BITS_OUT, if set."""
import collections, ctypes, glob, os, subprocess, sys, tempfile, torch, transformers
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
want = sys.argv[1]; dev = sys.argv[2] if len(sys.argv) > 2 else "cuda"; big = "--bigroot" in sys.argv; spoil = int(sys.argv[sys.argv.index("--spoil") + 1]) if "--spoil" in sys.argv else None
have = (torch.__version__, transformers.__version__); print("versions", have, "| HIP", torch.version.hip, "| CUDA", torch.version.cuda)
if have != (want, "4.57.1"): sys.exit(f"GPU MACHINE FAIL: versions, wanted {want} and 4.57.1")
if dev == "cuda" and not torch.cuda.is_available(): sys.exit("GPU MACHINE FAIL: PyTorch sees no GPU")
OPS = "fmul fadd fdiv fsqrt fmuladd fmulsub ffma feq flt dmul dadd ddiv dsqrt dmuladd dmulsub dfma deq dlt d2f mulhi mullo shl shr sar clz u2d i2d".split()
cases = lambda t, T, U, S, F: "".join(f"case {OPS.index(t + k)}: return {U}({e}); " for k, e in (("mul", f"{T}(a) * {T}(b)"), ("add", f"{T}(a) + {T}(b)"), ("div", f"{T}(a) / {T}(b)"), ("sqrt", f"{S}({T}(a))"), ("fma", f"{F}({T}(a), {T}(b), {T}(c))"))) + f"case {OPS.index(t + 'muladd')}: {{ auto q = {T}(a) * {T}(b); return {U}(q + {T}(c)); }} case {OPS.index(t + 'mulsub')}: {{ auto q = {T}(a) * {T}(b); return {U}(q - {T}(c)); }} case {OPS.index(t + 'eq')}: return {T}(a) == {T}(b); case {OPS.index(t + 'lt')}: return {T}(a) < {T}(b); "
TEXT = """
typedef unsigned long long U;
FN float f(U x) { union { unsigned u; float v; } z; z.u = (unsigned)x; return z.v; }
FN U uf(float x) { union { unsigned u; float v; } z; z.v = x; return z.u; }
FN double d(U x) { union { U u; double v; } z; z.u = x; return z.v; }
FN U ud(double x) { union { U u; double v; } z; z.v = x; return z.u; }
FN U one(int op, U a, U b, U c) { switch (op) { """ + cases("f", "f", "uf", "sqrtf", "fmaf") + cases("d", "d", "ud", "sqrt", "fma") + "".join(f"case {OPS.index(k)}: return {e}; " for k, e in (("d2f", "uf((float)d(a))"), ("mulhi", "(U)(((unsigned __int128)a * b) >> 64)"), ("mullo", "a * b"), ("shl", "a << b"), ("shr", "a >> b"), ("sar", "(U)((long long)a >> b)"), ("clz", "CLZ(a)"), ("u2d", "ud((double)a)"), ("i2d", "ud((double)(long long)a)"))) + "} return 0; }\n"
KERNEL = "#define FN static __device__ __forceinline__\n#define CLZ __clzll\n" + TEXT + 'extern "C" __global__ void machine(const int *op, const U *a, const U *b, const U *c, U *o, long n) { long i = (long)blockIdx.x * blockDim.x + threadIdx.x; if (i < n) o[i] = one(op[i], a[i], b[i], c[i]); }\n'
Q = [l.split("|") for l in open(HERE + "/machine_bits.txt").read().split("\n") if l]; item, name, abc, right, wrong = zip(*Q); ITEMS = list(dict.fromkeys(item))
i64 = lambda v: torch.tensor([x - (1 << 64) if x >> 63 else x for x in v], dtype=torch.int64, device=dev)
A = [i64([int(s.split()[k], 16) for s in abc]) for k in range(3)]; O = torch.tensor([OPS.index(k) for k in name], dtype=torch.int32, device=dev)
SAME = {b"-fmad=false": None, b"-ftz=false": None, b"-prec-div=true": None, b"-prec-sqrt=true": None}
src = open(HERE + "/same.py").read(); assert all(f'b"{k.decode()}"' in src for k in SAME), "same.py compiles with other options"
def kernels(bad=()):
    """compiled with the options of our own kernels; bad: options that replace or follow them"""
    if dev == "cpu":
        so = f"{tempfile.mkdtemp()}/m.so"; subprocess.run(["g++", "-O2", "-march=native", "-ffp-contract=off", "-frounding-math", *[b.decode() for b in bad], "-shared", "-fPIC", "-x", "c++", "-", "-o", so], input=("#include <cmath>\n#define FN static inline\n#define CLZ __builtin_clzll\n" + TEXT + 'extern "C" void machine(const int *op, const U *a, const U *b, const U *c, U *o, long n) { for (long i = 0; i < n; i++) o[i] = one(op[i], a[i], b[i], c[i]); }\n').encode(), check=True)
        return ctypes.CDLL(so)
    import cspec; g = cspec.Gpu.__new__(cspec.Gpu)
    if torch.version.hip: import hip; hip.load(g, KERNEL, {}, ("machine",), list(bad)); return g
    import nvidia.cuda_nvrtc as p
    rt = ctypes.CDLL(glob.glob(list(p.__path__)[0] + "/lib/libnvrtc.so*")[0]); g.cu = ctypes.CDLL("libcuda.so.1"); V, C = ctypes.c_void_p, ctypes.c_char_p; pr, n = V(), ctypes.c_size_t(); torch.zeros(1, device="cuda"); a = torch.cuda.get_device_capability()
    o = [f"--gpu-architecture=compute_{a[0]}{a[1]}".encode(), b"-default-device", b"--std=c++20", b"-device-int128", *[k for k in SAME if k.split(b"=")[0] not in [b.split(b"=")[0] for b in bad]], *bad]
    rt.nvrtcCreateProgram(ctypes.byref(pr), KERNEL.encode(), b"machine.cu", 0, None, None); r = rt.nvrtcCompileProgram(pr, len(o), (C * len(o))(*o))
    if r: rt.nvrtcGetProgramLogSize(pr, ctypes.byref(n)); b = ctypes.create_string_buffer(n.value); rt.nvrtcGetProgramLog(pr, b); raise RuntimeError(b.value.decode()[:3000])
    rt.nvrtcGetPTXSize(pr, ctypes.byref(n)); b = ctypes.create_string_buffer(n.value); rt.nvrtcGetPTX(pr, b); m, f = V(), V(); g.ok(g.cu.cuModuleLoadData(ctypes.byref(m), b)); g.ok(g.cu.cuModuleGetFunction(ctypes.byref(f), m, b"machine")); g.f = {"machine": f}; return g
def answers(g):
    o = torch.full((len(Q),), -1, dtype=torch.int64, device=dev); t = (O, *A, o)
    if dev == "cpu": g.machine(*[ctypes.c_void_p(x.data_ptr()) for x in t], ctypes.c_long(len(Q)))
    else: g.run("machine", t, len(Q))
    return [x & (1 << 64) - 1 for x in o.tolist()]
def through_pytorch():
    """the operations our code leaves to PyTorch. None: not asked"""
    out = [None] * len(Q)
    for k, op in enumerate(OPS):
        at = (O == k).nonzero()[:, 0]; w = op[0]; rest = op[1:]
        if op == "d2f": r = A[0][at].view(torch.float64).float()
        elif w in "fd" and rest in ("mul", "add", "div", "sqrt"):
            x, y = [(v[at].int().view(torch.float32) if w == "f" else v[at].view(torch.float64)) for v in A[:2]]; r = x.sqrt() if rest == "sqrt" else {"mul": torch.mul, "add": torch.add, "div": torch.div}[rest](x, y)
        else: continue
        z = r.view(torch.int32).long() & 0xffffffff if r.dtype == torch.float32 else r.view(torch.int64)
        for i, v in zip(at.tolist(), z.tolist()): out[i] = v & (1 << 64) - 1
    return out
def is_nan(i, v): return (v & 0x7fffffff) > 0x7f800000 if name[i][0] == "f" or name[i] == "d2f" else (v & (1 << 63) - 1) > 0x7ff << 52
def same(i, v): return is_nan(i, v) if right[i] == "nan" else v == int(right[i], 16)
def compare(got): return collections.Counter(item[i] for i, v in enumerate(got) if v is not None and not same(i, v))
def fault(got, k):      # item k gets the wrong answer of one of its questions
    got = list(got); i = next(i for i in range(len(Q)) if item[i] == ITEMS[k] and got[i] is not None); got[i] = (0x7fc00000 if name[i][0] == "f" else 0x7ff8 << 48) if wrong[i] == "nan" else int(wrong[i], 16); return got
truth = [(0x7fc00000 if name[i][0] == "f" or name[i] == "d2f" else 0x7ff8 << 48) if r == "nan" else int(r, 16) for i, r in enumerate(right)]
noticed = [compare(fault(truth, k)) == {ITEMS[k]: 1} for k in range(len(ITEMS))]; nothing = not compare(truth); every = all(not same(i, int(w, 16) if w != "nan" else 0x7fc00000 if name[i][0] == "f" else 0x7ff8 << 48) for i, w in enumerate(wrong))
print(f"MACHINE before the comparison: a wrong answer in one item is noticed under its name: {sum(noticed)} of {len(ITEMS)} | the right answers alone: {'nothing noticed' if nothing else 'FAIL'} | every one of the {len(Q)} wrong answers differs from the right one: {every}", flush=True)
if not (all(noticed) and nothing and every and len(Q) == 1678 and len(ITEMS) == 24): sys.exit("GPU MACHINE FAIL: this check does not work, nothing was compared")
own, py = answers(kernels()), through_pytorch()
if spoil is not None: own = fault(own, spoil)
if big: py[next(i for i, k in enumerate(name) if k == "dsqrt")] ^= 4      # testing: a root wrong by four last places
bo, bp = compare(own), compare(py)
# PyTorch's square root (fp64) is used by us only inside the error bound, which is made 1 % larger than needed (sameops.h, decide): one unit in the last place does no harm there and is reported; anything more is a FAIL.
near = collections.Counter(item[i] for i, v in enumerate(py) if v is not None and name[i][1:] == "sqrt" and right[i] != "nan" and abs(v - int(right[i], 16)) == 1); bp = +(bp - near)
num = collections.Counter(item); asked = collections.Counter(item[i] for i, v in enumerate(py) if v is not None)
for k in ITEMS: print(f"MACHINE {k}: our kernels {num[k] - bo[k]} of {num[k]} right" + (f", PyTorch {asked[k] - bp[k] - near[k]} of {asked[k]}" + (f" and {near[k]} beside it by one last place (allowed, see the text above)" if near[k] else "") if asked[k] else "") + (" | PASS" if not bo[k] + bp[k] else " | FAIL"))
show = lambda i, v: f"  {item[i]}: {name[i]} {abc[i]} gave {v:x}, right is {right[i]}, the typical fault gives {wrong[i]}"
for way, got in (("our kernels", own), ("PyTorch", py)):
    for i in [i for i, v in enumerate(got) if v is not None and not same(i, v)][:20]: print(way + show(i, got[i]))
g = torch.Generator().manual_seed(7); X, Y = [torch.randint(-1000, 1001, (4, 64, 300), generator=g) for _ in range(2)]; mm = int(((X.to(dev).double() @ Y.to(dev).double().transpose(1, 2)).cpu() != (X @ Y.transpose(1, 2))).sum()); print(f"MACHINE matrix product of whole numbers in fp64, PyTorch: {16384 - mm} of 16384 right | {'PASS' if mm == 0 else 'FAIL'}")
if os.environ.get("BITS_OUT"): open(os.environ["BITS_OUT"], "w").write("".join(f"{'|'.join(q)}|our kernels {v:x}|PyTorch {'-' if w is None else f'{w:x}'}\n" for q, v, w in zip(Q, own, py)))
hip = bool(torch.version.hip); BAD = {"a*b+c joined": [b"-ffp-contract=fast"] if hip or dev == "cpu" else [b"-fmad=true"], "subnormal numbers set to 0": [b"-fgpu-flush-denormals-to-zero"] if hip else [] if dev == "cpu" else [b"-ftz=true"], "quick quotients and roots": [b"-fno-hip-fp32-correctly-rounded-divide-sqrt"] if hip else [] if dev == "cpu" else [b"-prec-div=false", b"-prec-sqrt=false"], "fast-math": [b"-ffast-math"] if hip or dev == "cpu" else [b"-use_fast_math"]}
for k, o in BAD.items():
    if not o: continue
    try: b = compare(answers(kernels(o))); print(f"MACHINE compiled badly on purpose, {k}: {sum(b.values())} wrong answers" + (f" in: {', '.join(b)}" if b else ", so this option changes nothing here"))
    except Exception as e: print(f"MACHINE compiled badly on purpose, {k}: not tried, {str(e)[:200]}")
r = lambda q: subprocess.run(q, shell=True, capture_output=True, text=True).stdout.strip()
print("driver:", r("cat /sys/module/amdgpu/version 2> /dev/null") or r("nvidia-smi --query-gpu=driver_version --format=csv,noheader 2> /dev/null"), "| ROCm of the machine:", r("cat /opt/rocm/.info/version 2> /dev/null") or "none", "|", r("lscpu | grep 'Model name'"), "|", r("g++ --version | head -1"))
wrongs = sorted(set(bo) | set(bp) | ({"matrix product"} if mm else set())); chip = "CPU" if dev == "cpu" else torch.cuda.get_device_name() + " " + getattr(torch.cuda.get_device_properties(0), "gcnArchName", "")
print(f"GPU MACHINE {'PASS' if not wrongs else 'FAIL'}: {chip} | {len(Q)} questions in {len(ITEMS)} items, wrong answers: our kernels {sum(bo.values())}, PyTorch {sum(bp.values())} ({sum(near.values())} square roots off by one last place)" + (f" | wrong in: {'; '.join(wrongs)}" if wrongs else "")); sys.exit(bool(wrongs))
