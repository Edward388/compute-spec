"""All 2^32 fp32 inputs: the unchanged C files of CORE-MATH, the port on the CPU, the port on the GPU. usage: cr_all.py DIR [cpu]"""
import ctypes, glob, os, subprocess, sys, time, torch
H = os.path.dirname(os.path.abspath(__file__)) + "/"; D = sys.argv[1] + "/"; NAMES = ["cos", "sin", "exp", "rsqrt"]; ONLY_CPU = len(sys.argv) > 2
run = lambda *a: subprocess.run(a, check=True); objs = []; NOFMA = ["-O3", "-march=native", "-ffp-contract=off", "-fPIC"]
for n in ("cosf", "sinf", "expf", "rsqrtf"): run("gcc", *NOFMA, "-frounding-math", f"-Dcr_{n}=o_{n}", "-c", "-o", D + n + ".o", H + f"core-math/{n}.c"); objs.append(D + n + ".o")
run("g++", *NOFMA, "-std=c++20", "-fopenmp", "-shared", "-o", D + "cr.so", H + "cr_all.cpp", *objs, "-lmpfr", "-lgmp"); L = ctypes.CDLL(D + "cr.so"); L.exact.restype = ctypes.c_long
KERNEL = '''#define FN static __device__ __forceinline__
#include "crmath.h"
extern "C" __global__ void all(int f, unsigned from, unsigned *o, long n) { long i = (long)blockIdx.x * blockDim.x + threadIdx.x; if (i >= n) return; b32u32_u t; t.u = from + (unsigned)i; float x = t.f; t.f = f == 0 ? cr_cos(x) : f == 1 ? cr_sin(x) : f == 2 ? cr_exp(x) : cr_rsqrt(x); o[i] = t.u; }'''
class Gpu:
    def __init__(s, h, flags=(b"-fmad=false", b"-ftz=false", b"-prec-div=true", b"-prec-sqrt=true")):
        import nvidia.cuda_nvrtc as p
        rt = ctypes.CDLL(glob.glob(list(p.__path__)[0] + "/lib/libnvrtc.so*")[0]); s.cu = ctypes.CDLL("libcuda.so.1"); P = ctypes.c_void_p; pr = P(); torch.zeros(1, device="cuda"); a = torch.cuda.get_device_capability(); o = [f"--gpu-architecture=compute_{a[0]}{a[1]}".encode(), b"-default-device", b"--std=c++20", b"-device-int128", *flags]
        rt.nvrtcCreateProgram(ctypes.byref(pr), KERNEL.encode(), b"cr.cu", 1, (ctypes.c_char_p * 1)(h.encode()), (ctypes.c_char_p * 1)(b"crmath.h")); r = rt.nvrtcCompileProgram(pr, len(o), (ctypes.c_char_p * len(o))(*o)); n = ctypes.c_size_t()
        if r: rt.nvrtcGetProgramLogSize(pr, ctypes.byref(n)); b = ctypes.create_string_buffer(n.value); rt.nvrtcGetProgramLog(pr, b); sys.exit(b.value.decode()[:4000])
        rt.nvrtcGetPTXSize(pr, ctypes.byref(n)); b = ctypes.create_string_buffer(n.value); rt.nvrtcGetPTX(pr, b); s.ptx = b.value.decode(); m = P(); s.f = P(); assert not s.cu.cuModuleLoadData(ctypes.byref(m), b); assert not s.cu.cuModuleGetFunction(ctypes.byref(s.f), m, b"all")
    def __call__(s, f, start, out):
        n = out.numel(); v = [ctypes.c_int(f), ctypes.c_uint(start), ctypes.c_void_p(out.data_ptr()), ctypes.c_long(n)]; q = (ctypes.c_void_p * 4)(*[ctypes.cast(ctypes.byref(a), ctypes.c_void_p) for a in v]); assert not s.cu.cuLaunchKernel(s.f, ctypes.c_uint((n + 255) // 256), 1, 1, 256, 1, 1, 0, ctypes.c_void_p(torch.cuda.current_stream().cuda_stream), q, None)
text = open(H + "crmath.h").read(); ok = True; N = 1 << 28
if not ONLY_CPU:
    g = Gpu(text); import re; print("GPU", torch.cuda.get_device_name(), "| fma instructions in the PTX:", len(re.findall(r"\bfma\.rn\.f(?:32|64)", g.ptx)), "| fused by the compiler (mad):", len(re.findall(r"\bmad\.(?:rn\.)?f", g.ptx)), "| flush to zero:", g.ptx.count(".ftz"))
    a, b = "0x1.a9b66290ea1a3p-1", "0x1.a9b66290ea1a3p-2"; assert a in text; broken = Gpu(text.replace(a, b)); go = torch.empty(N, dtype=torch.int32, device="cuda"); gb = torch.empty_like(go)
p = torch.empty(N, dtype=torch.int32); o = torch.empty(N, dtype=torch.int32); ptr = lambda t: ctypes.c_void_p(t.data_ptr())
for f, name in enumerate(NAMES):
    t = time.time(); n = po = pg = br = own = 0
    for c in range(16):
        L.range(f, ctypes.c_uint(c * N), ctypes.c_long(N), ptr(p), ptr(o)); n += N; po += int((p != o).sum()); x = torch.arange(c * N, (c + 1) * N).to(torch.int32).view(torch.float32)
        r = {"cos": torch.cos, "sin": torch.sin, "exp": torch.exp, "rsqrt": torch.rsqrt}[name](x); own += int(((r.view(torch.int32) != p) & ~r.isnan()).sum())
        if not ONLY_CPU: g(f, c * N, go); broken(f, c * N, gb); pp = p.cuda(); pg += int((go != pp).sum()); br += int((gb != pp).sum()); r = getattr(torch, name)(x.cuda()); ownG = globals().setdefault("OG", {}); ownG[name] = ownG.get(name, 0) + int(((r.view(torch.int32) != pp) & ~r.isnan()).sum())
    k = ctypes.c_long(); u = ctypes.c_uint(); step = 101; bad = L.exact(f, ctypes.c_long(step), ctypes.c_long(f), ctypes.byref(k), ctypes.byref(u)); good = n == 1 << 32 and po == 0 and bad == 0 and k.value == ((1 << 32) - f + step - 1) // step and (ONLY_CPU or pg == 0); ok &= good
    print(f"CR {name}: compared {n} / expected {1 << 32} | original against port on the CPU: different {po} | port CPU against GPU: different {'not run' if ONLY_CPU else pg} | against MPFR: compared {k.value}, different {bad} (first {u.value:#x}) | spoiled constant on the GPU: different {'not run' if ONLY_CPU else br} | PyTorch's own {name} not the exact value rounded once: CPU {own}, GPU {'not run' if ONLY_CPU else OG[name]} | {time.time() - t:.0f} s | {'PASS' if good else 'FAIL'}", flush=True)
print("CR_ALL", "PASS" if ok else "FAIL")
