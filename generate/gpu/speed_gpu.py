"""Speed of the printed kernel beside the two kernels written by hand, on the same card, with the same numbers, in turn, five times; the middle value. The bits are compared too.
usage: speed_gpu.py ANSWER.cu UNIT_FOLDER     (UNIT_FOLDER: pytorch/ of the public repository)     NVCC: the compiler"""
import ctypes, os, statistics, subprocess, sys, tempfile, time
ans, unit = [os.path.abspath(a) for a in sys.argv[1:3]]; sys.path.insert(0, unit); import torch, cspec, same
d = tempfile.mkdtemp(); open(d + "/hand.cu", "w").write("""#include <cuda_runtime.h>
#define FN static __device__ inline
#include "unit.h"
extern "C" __global__ void hand(const u16 *x, const u16 *y, u16 *z, long N, int K, long n) { long c = (long)blockIdx.x * blockDim.x + threadIdx.x; if (c < n) z[c] = cell_exact(x + c / N * K, y + c % N * K, K); }
extern "C" int start_hand(const u16 *x, const u16 *y, u16 *z, long R, long C, int K) { hand<<<(unsigned)((R * C + 127) / 128), 128>>>(x, y, z, C, K, R * C); return cudaGetLastError() != cudaSuccess || cudaDeviceSynchronize() != cudaSuccess; }
""")
hip = bool(torch.version.hip)      # on an AMD card: the .hip file, hipcc, and the same text with the names of HIP
if hip: t = open(d + "/hand.cu").read().replace("cuda_runtime.h", "hip/hip_runtime.h").replace("cudaDev", "hipDev").replace("cudaGet", "hipGet").replace("cudaSuccess", "hipSuccess"); open(d + "/hand.cu", "w").write(t)
cc = [os.environ.get("HIPCC", "hipcc"), "-x", "hip", "--offload-arch=" + os.environ.get("ARCH", "gfx942"), "-fPIC"] if hip else [os.environ.get("NVCC", "nvcc"), "-x", "cu", "-Xcompiler", "-fPIC"]
subprocess.run(cc + ["-std=c++17", "-O3", "-w", "-shared", "-I" + unit, "-o", d + "/k.so", ans, d + "/hand.cu"], check=True); L = ctypes.CDLL(d + "/k.so"); U = ctypes.c_uint64; P = ctypes.c_void_p
print("CARD", torch.cuda.get_device_name(0), "| torch", torch.__version__, flush=True); wrong = 0
def run(f, x, y, R, C, K): z = torch.empty(R, C, dtype=torch.int16, device="cuda"); a = [P(t.data_ptr()) for t in (x, y, z)]; assert f(*a, *K_(R, C, K)) == 0; return z
K_ = lambda *v: [U(i) for i in v]
nan = lambda t: torch.where((t & 0x7fff) > 0x7f80, 0x7fc0, torch.where(t == -32768, 0, t))
for R, C, K in ((128, 2048, 2048), (1, 2048, 2048), (128, 128, 128), (64, 6144, 2048)):
    torch.manual_seed(1); x, y = [(torch.randn(n, K, device="cuda") * s).to(torch.bfloat16) for n, s in ((R, 1.0), (C, 0.05))]; X, Y = x.view(torch.int16), y.view(torch.int16)
    ways = {"printed from the definition": lambda: run(L.start_all, X, Y, R, C, K), "by hand, exact sum": lambda: run(L.start_hand, X, Y, R, C, K), "by hand, fp64 with a bound, then exact": lambda: same.fast(x[None], y[None])[0].reshape(R, C).view(torch.int16)}
    t = {w: [] for w in ways}; out = {}
    for k in range(6):
        for w, f in ways.items(): torch.cuda.synchronize(); a = time.perf_counter(); out[w] = f(); torch.cuda.synchronize(); t[w].append(time.perf_counter() - a)
    a = nan(out["printed from the definition"].int())
    for w in ways: q = t[w][1:]; m = statistics.median(q); e = int((nan(out[w].int()) != a).sum()); wrong += e; print(f"SPEED {R} x {C}, {K} products | {w} | {m * 1e3:.3f} ms ({min(q) * 1e3:.3f} to {max(q) * 1e3:.3f}) | {R * C * K / m / 1e9:.2f} thousand million products a second | places that differ from the printed one {e} of {R * C}", flush=True)
print("SPEED DONE" if not wrong else "SPEED FAILED: other bits"); sys.exit(wrong > 0)
