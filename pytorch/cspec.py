"""bf16 linear layers of an unchanged PyTorch program through the software unit (unit.h), on the CPU or on an NVIDIA GPU. The two run the same text.
  python cspec.py SCRIPT [ARGS...]     runs SCRIPT, which does not know about this file
How: the operator aten::linear gets another implementation for bf16 inputs without a bias (torch.library). Everything else stays as PyTorch does it, and so do linear layers of other types: both are counted.
For inference only: no gradients. CSPEC_CHECK=1 also computes every output with the exact routine (cell_exact, written without the unit) and counts differences. CSPEC_REPORT=FILE gets the counts."""
import atexit, ctypes, json, os, runpy, subprocess, sys, tempfile, threading
import torch
HERE = os.path.dirname(os.path.abspath(__file__)); C = dict(calls=0, outputs=0, products=0, first=0, later=0, software=0, refused=0, most_passes=0, checked=0, wrong=0, left_to_pytorch=0); CHECK = os.environ.get("CSPEC_CHECK") == "1"; FAST = os.environ.get("CSPEC_FAST") == "1"; ANY = os.environ.get("CSPEC_ANY") == "1"      # ANY: the unit for any bf16 input (-DUNIT_ALL), no check at the entrance
GEN = os.environ.get("CSPEC_GENERATED")
if os.environ.get("CSPEC_GENERATED32"):
    import atexit, gen_ops; gen_ops.start(); atexit.register(gen_ops.report); _gen = None      # GEN: a folder with answer.c as generate/Print.lean wrote it; then every bf16 product on the CPU is computed by that printed code
_cpu = None; _gpu = None; PER = {}      # PER: address of the weights -> [calls, rows, outputs, decided in the first pass, later passes, software, refused]
def gen():
    """the printed answer.c with the glue gen_cpu.c (loops only), built once; its hash goes into the counts"""
    global _gen
    if _gen is None:
        import hashlib; a = os.path.join(os.path.abspath(GEN), "answer.c"); so = os.path.join(os.environ.get("CSPEC_DIR") or tempfile.mkdtemp(prefix="cspec_"), "libgen.so")
        subprocess.run(["gcc", "-std=gnu11", "-O3", "-march=native", "-fopenmp", "-shared", "-fPIC", f'-DANSWER="{a}"', "-o", so, HERE + "/gen_cpu.c"], check=True); _gen = ctypes.CDLL(so)
        print(f"GENERATED answer.c sha256 {hashlib.sha256(open(a, 'rb').read()).hexdigest()} | glue gen_cpu.c sha256 {hashlib.sha256(open(HERE + '/gen_cpu.c', 'rb').read()).hexdigest()}", flush=True)
    return _gen
_gencu = None
def gencu():
    """the printed gpu/answer.cu (kernel and the loop that starts it), built once with nvcc (hipcc on AMD: gpu/answer.hip)"""
    global _gencu
    if _gencu is None:
        import hashlib; hip = bool(torch.version.hip); a = os.path.join(os.path.abspath(GEN), "gpu", "answer.hip" if hip else "answer.cu"); so = os.path.join(os.environ.get("CSPEC_DIR") or tempfile.mkdtemp(prefix="cspec_"), "libgencu.so")
        subprocess.run(["hipcc", "-O3", "-shared", "-fPIC", "-o", so, a] if hip else ["nvcc", "-O3", "-shared", "-Xcompiler", "-fPIC", "-o", so, a], check=True); _gencu = ctypes.CDLL(so)
        print(f"GENERATED {os.path.basename(a)} sha256 {hashlib.sha256(open(a, 'rb').read()).hexdigest()}", file=sys.stderr, flush=True)
    return _gencu
def cpu():
    global _cpu
    if _cpu is None:
        so = os.path.join(os.environ.get("CSPEC_DIR") or tempfile.mkdtemp(prefix="cspec_"), "libunit.so")
        subprocess.run(["g++", "-O3", "-march=native", "-fopenmp", "-shared", "-fPIC", *["-DUNIT_ALL"] * ANY, "-o", so, HERE + "/unit_cpu.cpp"], check=True); _cpu = ctypes.CDLL(so)
    return _cpu
KERNELS = """
#define FN static __device__ __forceinline__
#include "unit.h"
extern "C" __global__ void first(const u16 *x, const u16 *w, u32 *out, long N, int K, long n) { long c = (long)blockIdx.x * blockDim.x + threadIdx.x; if (c < n) out[c] = cell_first(x + c / N * K, w + c % N * K, K); }
extern "C" __global__ void again(const u16 *x, const u16 *w, const i64 *at, u32 *out, int *np, long N, int K, long n) { long t = (long)blockIdx.x * blockDim.x + threadIdx.x; if (t < n) { i64 c = at[t]; out[t] = cell_again(x + c / N * K, w + c % N * K, K, np + t); } }
extern "C" __global__ void rows(const u16 *a, unsigned char *b, int K, long n) { long i = (long)blockIdx.x * blockDim.x + threadIdx.x; if (i < n) { int r = 0; for (int k = 0; k < K; k++) r |= refused(a[i * K + k]); b[i] = r; } }
extern "C" __global__ void exact_at(const u16 *x, const u16 *w, const i64 *at, u32 *out, long N, int K, long n) { long t = (long)blockIdx.x * blockDim.x + threadIdx.x; if (t < n) { i64 c = at[t]; out[t] = cell_exact(x + c / N * K, w + c % N * K, K); } }
extern "C" __global__ void exact(const u16 *x, const u16 *w, u32 *out, long N, int K, long n) { long c = (long)blockIdx.x * blockDim.x + threadIdx.x; if (c < n) out[c] = cell_exact(x + c / N * K, w + c % N * K, K); }
"""
from launch import fits, launch
class Gpu:
    """The same text through NVIDIA's run-time compiler, which comes with PyTorch."""
    def __init__(s):
        if torch.version.hip: import hip; hip.load(s, KERNELS, {"unit.h": open(HERE + "/unit.h").read()}, ("first", "again", "exact", "exact_at", "rows"), [b"-DUNIT_ALL"] * ANY); return
        import glob, nvidia.cuda_nvrtc as p
        rt = ctypes.CDLL(glob.glob(list(p.__path__)[0] + "/lib/libnvrtc.so*")[0]); s.cu = ctypes.CDLL("libcuda.so.1"); P = ctypes.c_void_p; pr = P(); h = open(HERE + "/unit.h", "rb").read()
        torch.zeros(1, device="cuda"); a = torch.cuda.get_device_capability(); opt = [f"--gpu-architecture=compute_{a[0]}{a[1]}".encode(), b"-default-device"] + [b"-DUNIT_ALL"] * ANY
        rt.nvrtcCreateProgram(ctypes.byref(pr), KERNELS.encode(), b"cspec.cu", 1, (ctypes.c_char_p * 1)(h), (ctypes.c_char_p * 1)(b"unit.h")); r = rt.nvrtcCompileProgram(pr, len(opt), (ctypes.c_char_p * len(opt))(*opt)); n = ctypes.c_size_t()
        if r: rt.nvrtcGetProgramLogSize(pr, ctypes.byref(n)); b = ctypes.create_string_buffer(n.value); rt.nvrtcGetProgramLog(pr, b); raise RuntimeError(b.value.decode()[:3000])
        rt.nvrtcGetPTXSize(pr, ctypes.byref(n)); b = ctypes.create_string_buffer(n.value); rt.nvrtcGetPTX(pr, b); m = P(); s.ok(s.cu.cuModuleLoadData(ctypes.byref(m), b)); s.f = {}
        for k in ("first", "again", "exact", "exact_at", "rows"): f = P(); s.ok(s.cu.cuModuleGetFunction(ctypes.byref(f), m, k.encode())); s.f[k] = f
    def ok(s, r):
        if r: raise RuntimeError(f"CUDA driver error {r}")
    def once(s, k, args, n):      # as before: everything built for one launch. Only to measure what keeping brings
        v = [ctypes.c_void_p(a.data_ptr()) if isinstance(a, torch.Tensor) else a for a in args] + [ctypes.c_long(n)]; q = (ctypes.c_void_p * len(v))(*[ctypes.cast(ctypes.byref(a), ctypes.c_void_p) for a in v])
        launch(s.cu, s.f[k], q, n)
    def run(s, k, args, n):
        if not KEPT: s.once(k, args, n); return
        kept = s.__dict__.setdefault("kept", {}); w = (k, threading.get_ident()); c = kept.get(w)      # the driver copies the arguments at the launch, so their places can be used again; each thread has its own
        if c is None: v = [ctypes.c_void_p() if isinstance(a, torch.Tensor) else type(a)() for a in args] + [ctypes.c_long()]; c = kept[w] = (v, (ctypes.c_void_p * len(v))(*[ctypes.cast(ctypes.byref(a), ctypes.c_void_p) for a in v]))
        v, q = c; assert len(v) == len(args) + 1; v[-1].value = n
        for p, a in zip(v, args): p.value = a.data_ptr() if isinstance(a, torch.Tensor) else a.value
        launch(s.cu, s.f[k], q, n)
KEPT = True; _seen = {}
def I(n):
    """A size for a kernel, 32 bits there. ctypes would cut off what does not fit without a word; the kernels also add up to 255 to it."""
    if not -2 ** 31 <= n <= 2 ** 31 - 256: raise OverflowError(f"{n} is too large for the kernels: at most 2^31 - 256 numbers in one sum")
    return ctypes.c_int(n)
def entrance(A, keep):
    """The check at the entrance: which rows hold a subnormal number, an infinity or a NaN. For weights the answer is kept as long as PyTorch says that the tensor has not been changed."""
    global _gpu
    if ANY: return torch.zeros(A.shape[0], dtype=torch.uint8, device=A.device)
    if keep:
        try: k = (A.device, A.data_ptr(), tuple(A.shape), A._version)
        except RuntimeError: k = None
        if k in _seen and _seen[k][1]() is not None: return _seen[k][0]
    b = torch.empty(A.shape[0], dtype=torch.uint8, device=A.device); K = A.shape[1]
    if A.device.type == "cpu": cpu().refused_rows(ctypes.c_void_p(A.data_ptr()), ctypes.c_long(A.shape[0]), ctypes.c_long(K), ctypes.c_void_p(b.data_ptr()))
    else:
        if _gpu is None: _gpu = Gpu()
        _gpu.run("rows", (A, b, I(K)), A.shape[0])
    if keep and k: _seen[k] = (b, lambda s=A: s)   # holds the tensor, so that its address cannot be used again
    return b
def matmul(X, W, keep=True):
    """X: M x K, W: N x K, both bf16 and contiguous. Returns M x N, every entry the exact sum rounded once."""
    global _gpu
    if GEN and X.device.type != "cpu":
        M, K = X.shape; N = W.shape[0]; assert K <= 2 ** 20; o = torch.empty(M, N, dtype=torch.int16, device=X.device); p = lambda t: ctypes.c_void_p(t.data_ptr()); U = ctypes.c_uint64
        if gencu().start_all(p(X.view(torch.int16)), p(W.view(torch.int16)), p(o), U(M), U(N), U(K)): raise RuntimeError("the printed kernel did not start or did not finish")
        C["calls"] += 1; C["outputs"] += M * N; C["products"] += M * N * K; C["generated"] = C.get("generated", 0) + M * N; return o.view(torch.bfloat16)
    if GEN and X.device.type == "cpu":
        M, K = X.shape; N = W.shape[0]; assert K <= 2 ** 20; o = torch.empty(M, N, dtype=torch.int16); p = lambda t: ctypes.c_void_p(t.data_ptr()); L = ctypes.c_long
        gen().gen_matmul(p(X.view(torch.int16)), p(W.view(torch.int16)), p(o), L(M), L(N), L(K)); C["calls"] += 1; C["outputs"] += M * N; C["products"] += M * N * K; C["generated"] = C.get("generated", 0) + M * N; return o.view(torch.bfloat16)
    if FAST: import same; return same.fast(X[None], W[None], keep)[0]      # the same numbers by another way: fp64 with a bound, the rest exactly
    M, K = X.shape; N = W.shape[0]; n = M * N; assert K <= 2 ** 20; C["calls"] += 1; C["outputs"] += n; C["products"] += n * K; x, w = X.view(torch.int16), W.view(torch.int16); bx, bw = entrance(X, False), entrance(W, keep)
    if X.device.type == "cpu":
        o = torch.empty(M, N, dtype=torch.int16); p = lambda t: ctypes.c_void_p(t.data_ptr()); c = (ctypes.c_longlong * 6)(); L = ctypes.c_long; cpu().unit_matmul(p(x), p(w), p(o), L(M), L(N), L(K), p(bx), p(bw), c); C["refused"] += c[5]
        C["first"] += c[0]; C["later"] += c[1]; C["software"] += c[2]; C["most_passes"] = max(C["most_passes"], c[3])
        if CHECK: e = torch.empty_like(o); cpu().exact_matmul(p(x), p(w), p(e), L(M), L(N), L(K))
    else:
        if _gpu is None: _gpu = Gpu()
        r = torch.empty(n, dtype=torch.int32, device=X.device); ln, k = ctypes.c_long(N), I(K); _gpu.run("first", (x, w, r, ln, k), n); v = r >> 1; f = (r & 1).bool(); s = None
        if bool(bx.any()) or bool(bw.any()): B = (bx[:, None] | bw).flatten().bool(); f &= ~B; s = B.nonzero().flatten(); a = torch.empty(s.numel(), dtype=torch.int32, device=X.device); _gpu.run("exact_at", (x, w, s, a, ln, k), s.numel()); v[s] = a; C["refused"] += s.numel()
        un = f.nonzero().flatten(); u = un.numel(); C["first"] += n - u - (0 if s is None else s.numel())
        if u:
            a = torch.empty(u, dtype=torch.int32, device=X.device); q = torch.empty_like(a); _gpu.run("again", (x, w, un, a, q, ln, k), u); v[un] = a; sw = int((q >= 100).sum()); C["software"] += sw; C["later"] += u - sw; C["most_passes"] = max(C["most_passes"], int((q % 100).max()))
        low = lambda z: torch.where(z >= 32768, z - 65536, z).to(torch.int16); o = low(v).view(M, N)
        if CHECK: e = torch.empty(n, dtype=torch.int32, device=X.device); _gpu.run("exact", (x, w, e, ln, k), n); e = low(e).view(M, N)
    if CHECK: z = lambda t: torch.where(t == -32768, 0, t); C["checked"] += n; C["wrong"] += int((z(o) != z(e)).sum())
    return o.view(torch.bfloat16)
def exact_all(X, W):
    """every output with the exact routine"""
    global _gpu
    M, K = X.shape; N = W.shape[0]; x, w = X.view(torch.int16), W.view(torch.int16)
    if X.device.type == "cpu": e = torch.empty(M, N, dtype=torch.int16); p = lambda t: ctypes.c_void_p(t.data_ptr()); L = ctypes.c_long; cpu().exact_matmul(p(x), p(w), p(e), L(M), L(N), L(K)); return e
    if _gpu is None: _gpu = Gpu()
    e = torch.empty(M * N, dtype=torch.int32, device=X.device); _gpu.run("exact", (x, w, e, ctypes.c_long(N), I(K)), M * N); return torch.where(e >= 32768, e - 65536, e).to(torch.int16).view(M, N)
_plain = torch._C._nn.linear
def linear(input, weight, bias=None):
    b = [C[k] for k in ("calls", "outputs", "first", "later", "software", "refused")]; r = _linear(input, weight, bias); q = PER.setdefault(weight.data_ptr(), [0] * 7); d = [C[k] - v for k, v in zip(("calls", "outputs", "first", "later", "software", "refused"), b)]
    for i, v in enumerate([d[0], d[1] // weight.shape[0]] + d[1:]): q[i] += v
    return r
def _linear(input, weight, bias=None):
    if input.dtype != torch.bfloat16 or weight.dtype != torch.bfloat16 or bias is not None or weight.dim() != 2 or input.dim() < 1:
        C["left_to_pytorch"] += 1; r = torch.matmul(input, weight.t()); return r if bias is None else r + bias
    if FAST and not CHECK and input.device.type != "cpu":
        import same; o = same.linear1(input, weight)
        if o is not None: return o
    X = input.detach().reshape(-1, input.shape[-1]).contiguous(); return matmul(X, weight.detach().contiguous()).view(*input.shape[:-1], weight.shape[0])
def install():
    lib = torch.library.Library("aten", "IMPL")
    for k in ("CPU", "CUDA"): lib.impl("linear", linear, k)
    if os.environ.get("CSPEC_SAME"): import same; lib = (lib, same.install(os.environ["CSPEC_SAME"]))      # other operations with the same bits on every chip
    return lib
def report():
    s = json.dumps(C); print("CSPEC " + s, file=sys.stderr)
    if os.environ.get("CSPEC_REPORT"): open(os.environ["CSPEC_REPORT"], "w").write(s + "\n")
if __name__ == "__main__":
    import cspec; cspec._lib = cspec.install(); atexit.register(cspec.report); sys.argv = sys.argv[1:]; sys.path[0] = os.path.dirname(os.path.abspath(sys.argv[0])); runpy.run_path(sys.argv[0], run_name="__main__")
