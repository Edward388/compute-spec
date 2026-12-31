"""The same bits on every chip: operations that PyTorch computes differently on a CPU and on a GPU get one definition, computed by one text (sameops.h). The program does not change.
CSPEC_SAME=cos,sin,mean,rsqrt,silu,attention,pow (or all) chooses them; the linear layers go through the unit as before.
  cos sin exp rsqrt (fp32)   the exact value rounded once (CORE-MATH)          cos sin exp rsqrt silu sigmoid tanh (bf16)   a table of all 65,536 inputs, the exact value rounded once (tables.c, MPFR)
  number ** tensor (fp32)   powf of CORE-MATH, unchanged, always on the CPU. Rotary embeddings use it once, when the model is made
  mean over the last dimension (fp32)   exact sum, rounded to fp64; divided in fp64; rounded to fp32
  attention (bf16), every place that rounds:
    1  scores  q . k      bf16 in, bf16 out      exact dot product rounded once: the unit
    2  times the scale    fp32                   one rounding; the scale itself is rounded to fp32
    3  mask               fp32                   minus infinity where masked; a mask of numbers is added, one rounding
    4  s_i - max          fp32                   one rounding
    5  exp                fp32                   the exact value rounded once
    6  sum of the exps    320-bit integer        exact, then one rounding to fp64
    7  exp / sum          fp64, then bf16        one rounding each
    8  weights . v        bf16 in, bf16 out      exact dot product rounded once: the unit
  That is CSPEC_ATTENTION=1. 2: step 1 gives fp32, rounded once from the exact sum; the rest as above. 3: as 2, and step 7 gives fp32, so that step 8 takes fp32 weights: exact sum in software, rounded once to bf16.
Not for training. Anything else (other types, other dimensions) stays with PyTorch and is counted in LEFT."""
import collections, ctypes, glob, hashlib, math, os, subprocess, tempfile, torch, cspec
HERE = cspec.HERE; KERNELS = ("s_fun", "s_mean", "s_soft", "s_d2b", "s_dec", "s_soft32", "s_dec32", "s_bb32", "s_fb16", "s_unit32", "s_pick", "s_again", "s_over", "s_one", "s_mean1", "s_table", "s_soft1", "s_see", "s_new", "s_fill", "s_lens"); FILES = ("unit.h", "att.h", "sameops.h", "cr/crmath.h"); WINDOW = os.environ.get("CSPEC_WINDOW", "38")      # only for the counts of CSPEC_UNIT32
ATTENTION = os.environ.get("CSPEC_ATTENTION", "1"); assert ATTENTION in ("1", "2", "3")
F = dict(cos=0, sin=1, exp=2, rsqrt=3); TABLES = ("silu", "sigmoid", "tanh", "cos", "sin", "exp", "rsqrt"); ALL = ("pow", "cos", "sin", "exp", "rsqrt", "mean", "silu", "sigmoid", "tanh", "attention")
DONE = collections.Counter(); LEFT = collections.Counter(); ATT = collections.Counter(); _c = None; _g = None; _t = {}
P = lambda t: ctypes.c_void_p(t.data_ptr()); I = cspec.I; fits = cspec.fits; L = ctypes.c_long
def cpu():
    global _c
    if _c is None: so = os.path.join(os.environ.get("CSPEC_DIR") or tempfile.mkdtemp(prefix="cspec_"), f"libsame{os.getpid()}.so"); subprocess.run(["gcc", "-O3", "-march=native", "-ffp-contract=off", "-frounding-math", "-fPIC", "-Dcr_powf=o_powf", "-c", "-o", so + ".o", HERE + "/cr/core-math/powf.c"], check=True); subprocess.run(["g++", "-O3", "-march=native", "-ffp-contract=off", "-std=c++20", "-DWIN=" + WINDOW, "-fopenmp", "-shared", "-fPIC", "-I", HERE + "/cr", "-o", so, HERE + "/same_cpu.cpp", so + ".o"], check=True); _c = ctypes.CDLL(so)
    return _c
K = """#define FN static __device__ __forceinline__
#define u64 unit_u64
#define i64 unit_i64
#include "unit.h"
#include "att.h"
#undef u64
#undef i64
#include "sameops.h"
#define ID long i = (long)blockIdx.x * blockDim.x + threadIdx.x; if (i >= n) return
extern "C" __global__ void s_fun(int f, const float *x, float *o, long n) { ID; o[i] = fun(f, x[i]); }
extern "C" __global__ void s_mean(const float *x, float *o, int K, long n) { ID; o[i] = mean_row(x + i * K, K); }
extern "C" __global__ void s_soft(const float *x, b16 *o, int K, long n) { ID; softmax_row(x + i * K, o + i * K, K); }
extern "C" __global__ void s_soft32(const float *x, float *o, int K, long n) { ID; softmax_row32(x + i * K, o + i * K, K); }
extern "C" __global__ void s_dec32(const double *s, const double *nx, const double *nw, const double *gx, const double *gw, int *o, int M, int N, int K, long n) { ID; long h = i / ((long)M * N), r = i / N % M, c = i % N; o[i] = (int)decide32(s[i], nx[h * M + r], nw[h * N + c], gx[h * M + r] * gw[h * N + c], K); }
extern "C" __global__ void s_bb32(const u16 *x, const u16 *w, const long long *at, int *o, long N, int K, long n) { ID; o[i] = (int)dot_to<268, 24>(x + at[i] / N * K, w + at[i] % N * K, K); }
extern "C" __global__ void s_fb16(const float *x, const u16 *w, const long long *at, int *o, long N, int K, long n) { ID; o[i] = (int)dot_to<284, 8>(x + at[i] / N * K, w + at[i] % N * K, K); }
extern "C" __global__ void s_unit32(const u16 *x, const u16 *w, int *o, int *np, long N, int K, long n) { ID; o[i] = (int)unit_to<24>(x + i / N * K, w + i % N * K, K, np + i); }
// what fp64 did not decide, without waiting for the GPU: s_pick puts the numbers of these outputs in a list of fixed length CAP, s_again computes exactly these, s_over the rest if there were more than CAP
FN int exact_one(int kind, const void *x, const void *w, long j, int M, int N, int K) { long h = j / ((long)M * N), a = (h * M + j / N % M) * K, b = (h * N + j % N) * K;
  return kind == 0 ? (int)cell_exact((const u16 *)x + a, (const u16 *)w + b, K) : kind == 1 ? (int)dot_to<268, 24>((const u16 *)x + a, (const u16 *)w + b, K) : (int)dot_to<284, 8>((const float *)x + a, (const u16 *)w + b, K); }
extern "C" __global__ void s_pick(const int *o, int mark, int *list, int *count, int CAP, long n) { ID; if (o[i] == mark) { int k = atomicAdd(count, 1); if (k < CAP) list[k] = (int)i; } }
extern "C" __global__ void s_again(int kind, const void *x, const void *w, const int *list, const int *count, int *done, int M, int N, int K, int *o, long n) { ID; if (i >= *count) return; long j = list[i]; o[j] = exact_one(kind, x, w, j, M, N, K); atomicAdd(done, 1); }
extern "C" __global__ void s_over(int kind, const void *x, const void *w, int mark, const int *count, int *done, int CAP, int M, int N, int K, int *o, long n) { ID; if (*count <= CAP || o[i] != mark) return; o[i] = exact_one(kind, x, w, i, M, N, K); atomicAdd(done, 1); }
// everything for one output in one block of 256 threads: the bf16 numbers are read as they are, s = the sum and a = the sum of the absolute products in fp64, the bound, and if that does not decide, the exact routine at once. Nothing is left for later, the CPU never waits. Each product goes through at most h = ceil(K / 256) + 8 additions. f: 1; other values only for testing: the bound times f
extern "C" __global__ void s_one(int kind, const u16 *x, const u16 *w, void *o, int *count, double f, int M, int N, int K, long n) { __shared__ double S[256], A[256]; const int t = threadIdx.x; const long j = blockIdx.x, h = j / ((long)M * N); const u16 *a = x + (h * M + j / N % M) * K, *b = w + (h * N + j % N) * K;
  double s = 0, z = 0; for (int k = t; k < K; k += 256) { b32u32_u p, q; p.u = (unsigned)a[k] << 16; q.u = (unsigned)b[k] << 16; double y = (double)p.f * (double)q.f; s += y; z += y < 0 ? -y : y; } S[t] = s; A[t] = z; __syncthreads();
  for (int d = 128; d; d >>= 1) { if (t < d) { S[t] += S[t + d]; A[t] += A[t + d]; } __syncthreads(); }
  if (t) return; if (kind & 4) atomicAdd(count + 1, 1); kind &= 3; unsigned v = decide_abs(S[0], A[0], (K + 255) / 256 + 8, f, kind); if (v == (kind ? 0x7fffffffu : 0x10000u)) { atomicAdd(count, 1); v = (unsigned)exact_one(kind, x, w, j, M, N, K); }
  if (kind) ((unsigned *)o)[j] = v; else ((u16 *)o)[j] = (u16)v; }
// mean of one row in one block of 256 threads, in the same way; not decided: mean_row, the exact sum
extern "C" __global__ void s_mean1(const float *x, float *o, int *count, double f, int counted, int K, long n) { __shared__ double S[256], A[256]; const int t = threadIdx.x; const long j = blockIdx.x; const float *a = x + j * K;
  double s = 0, z = 0; for (int k = t; k < K; k += 256) { double y = (double)a[k]; s += y; z += y < 0 ? -y : y; } S[t] = s; A[t] = z; __syncthreads();
  for (int d = 128; d; d >>= 1) { if (t < d) { S[t] += S[t + d]; A[t] += A[t + d]; } __syncthreads(); }
  if (t) return; if (counted) atomicAdd(count + 1, 1); float v = decide_mean(S[0], A[0], (K + 255) / 256 + 8, f, K); if (v != v) { atomicAdd(count, 1); v = mean_row(a, K); } o[j] = v; }
// softmax of one row in one block of 256 threads: sum of the e_i in fp64 with a bound (they are not negative, so the bound is relative), then every weight from both ends; one weight not decided, or a row with NaN, +infinity or everything masked: the whole row by softmax_row
extern "C" __global__ void s_soft1(const float *x, b16 *o, int *count, double f, int counted, int K, long n) { __shared__ double S[256]; __shared__ float M[256]; __shared__ int left[2]; const int t = threadIdx.x; const float *a = x + (long)blockIdx.x * K; b16 *w = o + (long)blockIdx.x * K;
  float m = -(1.0f / 0.0f); int odd = 0; for (int k = t; k < K; k += 256) { if (a[k] != a[k]) odd = 1; if (a[k] > m) m = a[k]; } if (odd) m = 1.0f / 0.0f; M[t] = m; if (!t) left[0] = 0; __syncthreads();
  for (int d = 128; d; d >>= 1) { if (t < d && M[t + d] > M[t]) M[t] = M[t + d]; __syncthreads(); }
  m = M[0]; if (m - m != 0.0f) { if (!t) { softmax_row(a, w, K); atomicAdd(count, 1); if (counted) atomicAdd(count + 1, 1); } return; }
  double s = 0; for (int k = t; k < K; k += 256) s += (double)cr_exp(a[k] - m); S[t] = s; __syncthreads();
  for (int d = 128; d; d >>= 1) { if (t < d) S[t] += S[t + d]; __syncthreads(); }
  double e = f * (1.01 * (double)((K + 255) / 256 + 12) * 0x1p-53), lo = S[0] * (1.0 - e), hi = S[0] * (1.0 + e); int bad = !(e < 0.5);
  if (!bad) for (int k = t; k < K; k += 256) { double y = (double)cr_exp(a[k] - m); b16 p = d2b(y / hi), q = d2b(y / lo); w[k] = p; if (p != q) bad = 1; }
  if (bad) atomicAdd(left, 1); __syncthreads();
  if (!t) { if (counted) atomicAdd(count + 1, 1); if (left[0]) { softmax_row(a, w, K); atomicAdd(count, 1); } } }
// weights kept in fp64 with their lengths. st: [0] mark of the weights that were copied, [1] mark being computed, [2] 1: they changed, copy again, [3] how often copied. s_see looks at ALL weights before EVERY use, so a change by any way is seen, in a recorded program too:
// mark = sum of (4 weights as one 64-bit number) * (an odd number that depends on the place), modulo 2^64. A change within one group of four always changes it; changes in several groups could cancel, by chance about once in 2^64
FN unsigned long long odd_of(long j) { unsigned long long c = ((unsigned long long)j + 1) * 0x9E3779B97F4A7C15ull; c ^= c >> 32; c *= 0xD6E8FEB86659FD93ull; return (c ^ (c >> 32)) | 1; }
extern "C" __global__ void s_see(const unsigned long long *w, unsigned long long *st, long groups, long n) { __shared__ unsigned long long S[256]; const long i = (long)blockIdx.x * 256 + threadIdx.x; const int t = threadIdx.x; unsigned long long s = 0; if (i < n) for (long j = i; j < groups; j += n) s += w[j] * odd_of(j); S[t] = s; __syncthreads();
  for (int d = 128; d; d >>= 1) { if (t < d) S[t] += S[t + d]; __syncthreads(); } if (!t) atomicAdd(st + 1, S[0]); }
extern "C" __global__ void s_new(unsigned long long *st, long n) { ID; st[2] = st[0] != st[1] || !st[3]; if (st[2]) { st[0] = st[1]; st[3]++; } st[1] = 0; }
extern "C" __global__ void s_fill(const u16 *w, double *d, const unsigned long long *st, long all, long n) { ID; if (!st[2]) return; for (long j = i; j < all; j += n) { b32u32_u p; p.u = (unsigned)w[j] << 16; d[j] = (double)p.f; } }
extern "C" __global__ void s_lens(const double *d, double *o, const unsigned long long *st, int K, long n) { __shared__ double S[256]; const int t = threadIdx.x; if (!st[2]) return; const double *a = d + (long)blockIdx.x * K; double s = 0; for (int k = t; k < K; k += 256) { double y = a[k] * a[k]; s += y; } S[t] = s; __syncthreads();
  for (int d = 128; d; d >>= 1) { if (t < d) S[t] += S[t + d]; __syncthreads(); } if (!t) o[blockIdx.x] = sqrt(S[0]); }
extern "C" __global__ void s_table(const b16 *x, const b16 *t, b16 *o, long n) { ID; o[i] = t[x[i]]; }
extern "C" __global__ void s_d2b(const double *x, b16 *o, long n) { ID; o[i] = d2b(x[i]); }
extern "C" __global__ void s_dec(const double *s, const double *nx, const double *nw, const double *gx, const double *gw, int *o, int M, int N, int K, long n) { ID; long h = i / ((long)M * N), r = i / N % M, c = i % N; o[i] = (int)decide(s[i], nx[h * M + r], nw[h * N + c], gx[h * M + r] * gw[h * N + c], K); }
"""
class Gpu(cspec.Gpu):
    def __init__(s):
        if torch.version.hip: import hip; hip.load(s, K, {os.path.basename(f): open(f"{HERE}/{f}").read() for f in FILES}, KERNELS, [b"-DWIN=" + WINDOW.encode()]); return
        import nvidia.cuda_nvrtc as p
        rt = ctypes.CDLL(glob.glob(list(p.__path__)[0] + "/lib/libnvrtc.so*")[0]); s.cu = ctypes.CDLL("libcuda.so.1"); V = ctypes.c_void_p; pr = V(); torch.zeros(1, device="cuda"); a = torch.cuda.get_device_capability(); C = ctypes.c_char_p
        o = [f"--gpu-architecture=compute_{a[0]}{a[1]}".encode(), b"-default-device", b"--std=c++20", b"-device-int128", b"-fmad=false", b"-ftz=false", b"-prec-div=true", b"-prec-sqrt=true", b"-DWIN=" + WINDOW.encode()]; H = [open(f"{HERE}/{f}", "rb").read() for f in FILES]
        rt.nvrtcCreateProgram(ctypes.byref(pr), K.encode(), b"same.cu", 4, (C * 4)(*H), (C * 4)(*[os.path.basename(f).encode() for f in FILES])); r = rt.nvrtcCompileProgram(pr, len(o), (C * len(o))(*o)); n = ctypes.c_size_t()
        if r: rt.nvrtcGetProgramLogSize(pr, ctypes.byref(n)); b = ctypes.create_string_buffer(n.value); rt.nvrtcGetProgramLog(pr, b); raise RuntimeError(b.value.decode()[:3000])
        rt.nvrtcGetPTXSize(pr, ctypes.byref(n)); b = ctypes.create_string_buffer(n.value); rt.nvrtcGetPTX(pr, b); m = V(); s.ok(s.cu.cuModuleLoadData(ctypes.byref(m), b)); s.f = {}
        for k in KERNELS: f = V(); s.ok(s.cu.cuModuleGetFunction(ctypes.byref(f), m, k.encode())); s.f[k] = f
def run(k, args, n, dev):
    global _g
    if dev.type == "cpu": getattr(cpu(), k)(*[P(a) if isinstance(a, torch.Tensor) else a for a in args], L(n))
    else:
        if _g is None: _g = Gpu()
        _g.run(k, args, n)
CAP = 4096      # length of the list; more undecided outputs than that in one product: s_over
KIND = {"exact_at": 0, "s_bb32": 1, "s_fb16": 2}; COUNTS = {}
ONE_M = int(os.environ["CSPEC_ONE_M"]) if "CSPEC_ONE_M" in os.environ else None      # None: by size, see by_one
FACTOR = 1.0; ONES = {}; COUNT_ONE = os.environ.get("CSPEC_COUNT") == "1"; WAYS = collections.Counter()      # COUNT_ONE (tests): the kernel itself counts every output that it computes; WAYS: how many outputs went the long way. one kernel does everything (s_one) where by_one says so. ONES: how often it needed the exact routine, kept on the GPU until settle()
def ones(kernel, dev):
    if not WAY["zeros"]: return ONES.setdefault((kernel, dev), torch.zeros(2, dtype=torch.int32, device=dev))      # as before: makes a tensor in vain every time. Only for steps.py
    c = ONES.get((kernel, dev))
    if c is None: c = ONES[kernel, dev] = torch.zeros(2, dtype=torch.int32, device=dev)
    return c
def linear1(x, w):
    """A linear layer straight to the single kernel, without the views and copies in between; None: this size goes another way."""
    N, K = w.shape; M = x.numel() // K if K else 0
    if not M or K > 2 ** 20 or not WAY["one"] or not WAY["short"] or not few(M, M * N) or M * N > most(): return None
    d = x.device; n = M * N; C = cspec.C; C["calls"] += 1; C["outputs"] += n; C["products"] += n * K; C["fp64"] = C.get("fp64", 0) + n; o = torch.empty(x.shape[:-1] + (N,), dtype=torch.bfloat16, device=d)
    run("s_one", (I(4 * COUNT_ONE), x.contiguous(), w.contiguous(), o, ones("exact_at", d), ctypes.c_double(FACTOR), I(M), I(N), I(K)), 256 * n, d); return o
MOST = None      # for tests: another limit
def most():
    """How many outputs one launch may have where every output takes 256 threads; see cspec.fits. More: several launches (products) or the exact routine (mean, softmax)."""
    return MOST or 2 ** 24 - 1
def one(kernel, X, W):
    H, M, K = X.shape; N = W.shape[1]; k = KIND[kernel]
    if H * M * N > most():
        X, W = X.contiguous(), W.contiguous(); s = max(1, most() // N); o = torch.empty(H, M, N, dtype=torch.float32 if k else torch.bfloat16, device=X.device)
        for h in range(H):
            for a in range(0, M, s): o[h, a:a + s] = one(kernel, X[h:h + 1, a:a + s], W[h:h + 1])[0] if N <= most() else fits(256 * N)
        return o
    o = torch.empty(H, M, N, dtype=torch.float32 if k else torch.bfloat16, device=X.device); c = ones(kernel, X.device)
    run("s_one", (I(k + 4 * COUNT_ONE), X.contiguous(), W.contiguous(), o, c, ctypes.c_double(FACTOR), I(M), I(N), I(K)), 256 * H * M * N, X.device); return o
def few(M, n): return M <= 4 or n <= 65536 if ONE_M is None else M <= ONE_M      # where the single kernel was the quicker one on the A100 (where.py, December 30, 2026): 1,024 outputs in a row up to 64 rows, 3,072 up to about 20, 151,936 up to 4. Changes only the time
def by_one(X, W): return WAY["one"] and X.device.type != "cpu" and few(X.shape[1], X.shape[0] * X.shape[1] * W.shape[1])
def lengths(d):
    """Euclidean length of each row, in fp64."""
    return (d * d).sum(-1).sqrt().contiguous()
KEPT = {}; SEE = 65536
def kept(W):
    """The fp64 copy of a matrix of weights (1 x N x K) and the lengths of its rows, kept between calls: (copy, lengths), or None where that is not possible. Costs 4 times the memory of the weights. Before every use the GPU goes through the weights (s_see) and makes both again if one of them changed, however it was changed.
    An entry stays until forget(): a recorded program holds its address. If other weights come to the same place in memory, that is a change like any other."""
    H, N, K = W.shape; E = N * K
    if H != 1 or W.device.type == "cpu" or E % 4 or W.data_ptr() % 8 or not W.is_contiguous(): return None
    q = (W.device, W.data_ptr(), N, K); e = KEPT.get(q)
    if e is None:
        try: e = KEPT[q] = (torch.empty(1, N, K, dtype=torch.float64, device=W.device), torch.empty(1, N, dtype=torch.float64, device=W.device), torch.zeros(4, dtype=torch.int64, device=W.device))
        except torch.OutOfMemoryError: return None
    w, l, st = e; g, z = ctypes.c_long(E // 4), min(SEE, E // 4); run("s_see", (W, st, g), z, W.device); run("s_new", (st,), 1, W.device); run("s_fill", (W, w, st, ctypes.c_long(E)), min(SEE, E), W.device); run("s_lens", (w, l, st, I(K)), 256 * N, W.device); return w, l
def forget(): KEPT.clear()      # gives the memory back; not while a recorded program is still played
def copied(): return sum(int(e[2][3]) for e in KEPT.values())      # how often a copy was made, all matrices together
def listed(kernel, X, W, o, mark):
    """The undecided outputs exactly, all heads together. The CPU never waits for the GPU here; the counts stay on the GPU until settle()."""
    H, M, K = X.shape; N = W.shape[1]; n = H * M * N; x, w = X.contiguous(), W.contiguous()
    if n >= 2 ** 31: raise OverflowError(f"{n} outputs in one product: the list holds numbers below 2^31")
    at = torch.empty(CAP, dtype=torch.int32, device=X.device); c, d = torch.zeros(1, dtype=torch.int32, device=X.device), torch.zeros(1, dtype=torch.int32, device=X.device); k = I(KIND[kernel])
    run("s_pick", (o, ctypes.c_int(mark), at, c, I(CAP)), n, X.device); run("s_again", (k, x, w, at, c, d, I(M), I(N), I(K), o), min(CAP, n), X.device); run("s_over", (k, x, w, ctypes.c_int(mark), c, d, I(CAP), I(M), I(N), I(K), o), n, X.device)
    s = COUNTS.setdefault((kernel, X.device), torch.zeros(4, dtype=torch.int64, device=X.device)); s[0] += c[0]; s[1] += c[0] > CAP; s[2] = torch.maximum(s[2], c[0].long()); s[3] += c[0] != d[0]
def settle():
    """Brings the counts of listed() to the CPU. Returns {kernel: (undecided, matrix products with more than CAP, most in one, matrix products where not all were computed)} since the last call. The last one has to be 0: otherwise an answer is missing, and this stops."""
    d = {}
    for (k, _), s in COUNTS.items(): v = s.tolist(); s.zero_(); d[k] = v
    for (k, _), s in ONES.items(): v = d.setdefault(k, [0, 0, 0, 0]); v[0] += int(s[0]); WAYS[k + ", one kernel" if k in ("mean", "softmax") else "one kernel"] += int(s[1]); s.zero_()
    for k, v in d.items():
        if k == "exact_at": cspec.C["exactly_again"] = cspec.C.get("exactly_again", 0) + v[0]; cspec.C["fp64"] = cspec.C.get("fp64", 0) - v[0]
        elif k != "softmax": A32["exactly_again"] += v[0]; A32["fp64"] -= v[0]
    if STRICT and any(v[3] for v in d.values()): raise RuntimeError(f"undecided outputs were left out: {d}")
    return d
STRICT = True
# exact: costs more than it saves on the A100 (1.7B, whole model: 2.55 s without, 4.05 s with; speed_why.py, December 30, 2026). The scores (fp32) always use that test: there it settles most of the sums
# keep: the weights in fp64 (4 times their memory: 3.3 GiB more for Qwen3-0.6B, 10.5 GiB for 1.7B), see kept(). As it comes: only inside a recording of a whole text (replay.py), because without the recording looking after the weights costs a small model more than it saves. CSPEC_KEEP=0: never, CSPEC_KEEP=1: always
# soft: softmax in one kernel; on since December 31, 2026 (proof, nasty rows, 14,777 records). CSPEC_SOFT=0: the way before
RECORDING = False      # replay.py sets it while it records a whole text
def keeps(): return RECORDING if WAY["keep"] == "recorded" else WAY["keep"]
WAY = dict(one=True, keep={"0": False, "1": True}.get(os.environ.get("CSPEC_KEEP"), "recorded"), exact=False, scores=True, together=True, list=True, zeros=True, table=True, short=True, mean=True, soft=os.environ.get("CSPEC_SOFT") != "0")      # scores: the same test for them. All of these only change the time, never a bit; speed_why.py turns them off
def place(t):
    """For each row of bf16 numbers a power of two (fp64) that divides all of them: the last place of the smallest one that is not 0."""
    b = t.contiguous().view(torch.int16).long(); e = torch.where(b & 32767 == 0, 512, ((b >> 7) & 255).clamp(min=1) - 134).amin(-1); return ((e.clamp(max=0) + 1023) << 52).view(torch.float64).contiguous()
def places(X, W, use): return [place(t) if use and t.dtype == torch.bfloat16 else torch.zeros(t.shape[:-1], dtype=torch.float64, device=t.device) for t in (X, W)]      # 0: "fp64 was exact" is never concluded
def again(kernel, X, W, u, together):
    """The outputs with the numbers u (head, row, column), exactly. together: all heads in one call, as one tall pair of matrices."""
    H, M, K = X.shape; N = W.shape[1]; h = u // (M * N); r, c = u // N % M, u % N; xx, ww = [t.contiguous().view(torch.int16 if t.dtype == torch.bfloat16 else t.dtype) for t in (X, W)]
    if kernel == "exact_at": go = lambda x, w, at, q, n: cspec.cpu().exact_cells(P(x), P(w), P(at), P(q), L(n), L(K), L(at.numel())) if X.device.type == "cpu" else gpu0().run("exact_at", (x, w, at, q, L(n), I(K)), at.numel())
    else: go = lambda x, w, at, q, n: run(kernel, (x, w, at, q, L(n), I(K)), at.numel(), X.device)
    q = torch.empty(u.numel(), dtype=torch.int32, device=X.device)
    if together: go(xx.view(-1, K), ww.view(-1, K), ((h * M + r) * (H * N) + h * N + c).contiguous(), q, H * N); return q
    for b in h.unique().tolist(): i = h == b; z = torch.empty(int(i.sum()), dtype=torch.int32, device=X.device); go(xx[b].contiguous(), ww[b].contiguous(), (r[i] * N + c[i]).contiguous(), z, N); q[i] = z
    return q
def gpu0():
    if cspec._gpu is None: cspec._gpu = cspec.Gpu()
    return cspec._gpu
def fast(X, W, keep=False):
    """The same numbers as from the unit, sooner. X: H x M x K, W: H x N x K, bf16. First in fp64 with the BLAS of the machine and a bound; what the bound does not decide is computed exactly. Assumes that this BLAS adds up the K products in some order (no Strassen)."""
    H, M, K = X.shape; N = W.shape[1]; n = H * M * N; C = cspec.C; C["calls"] += H; C["outputs"] += n; C["products"] += n * K; o = torch.empty(n, dtype=torch.int32, device=X.device)
    if K > 2 ** 20: raise ValueError("more than 2^20 products")
    if by_one(X, W): C["fp64"] = C.get("fp64", 0) + n; o = one("exact_at", X, W).view(torch.int16)
    else: o = longer(X, W, o, keep, n, H, M, N, K, C)
    if cspec.CHECK:
        z = lambda t: torch.where(t == -32768, 0, t)
        for h in range(H): e = cspec.exact_all(X[h].contiguous(), W[h].contiguous()); C["checked"] += e.numel(); C["wrong"] += int((z(o[h]) != z(e)).sum())
    return o.view(torch.bfloat16)
def longer(X, W, o, keep, n, H, M, N, K, C):
    WAYS["long way"] += n
    x = X.double(); e = kept(W) if keep and keeps() else None; w, nw = e or (lambda w: (w, lengths(w)))(W.double()); s = torch.bmm(x, w.transpose(1, 2)).contiguous(); nx = lengths(x); run("s_dec", (s, nx, nw, *places(X, W, WAY["exact"]), o, I(M), I(N), I(K)), n, X.device); u = None
    if WAY["list"] and X.device.type != "cpu": listed("exact_at", X, W, o, 65536); C["fp64"] = C.get("fp64", 0) + n
    else: u = (o == 65536).nonzero().flatten(); C["fp64"] = C.get("fp64", 0) + n - u.numel()
    if u is not None and u.numel():
        C["exactly_again"] = C.get("exactly_again", 0) + u.numel(); o[u] = again("exact_at", X, W, u, WAY["together"])
    return torch.where(o >= 32768, o - 65536, o).to(torch.int16).view(H, M, N)
def many(X, W): return fast(X, W) if cspec.FAST else torch.stack([cspec.matmul(X[h], W[h], False) for h in range(len(X))])
A32 = dict(outputs=0, fp64=0, exactly_again=0, unit_outputs=0, unit_first=0, unit_later=0, unit_software=0, unit_most_passes=0, unit_different=0)
def other(X, W, exact, to32):
    """Exact dot products rounded once with other types: bf16 . bf16 -> fp32 (to32) or fp32 . bf16 -> bf16. Same way as fast."""
    if exact == "s_bb32" and by_one(X, W) and os.environ.get("CSPEC_UNIT32") != "1": assert X.shape[2] <= 2 ** 20; n = X.shape[0] * X.shape[1] * W.shape[1]; A32["outputs"] += n; A32["fp64"] += n; return one(exact, X, W)
    H, M, K = X.shape; N = W.shape[1]; n = H * M * N; WAYS["long way"] += n; o = torch.empty(n, dtype=torch.int32, device=X.device); x, w = X.double(), W.double(); s = torch.bmm(x, w.transpose(1, 2)).contiguous(); nx, nw = [(t * t).sum(-1).sqrt().contiguous() for t in (x, w)]
    if K > 2 ** 20: raise ValueError("more than 2^20 products")
    run("s_dec32" if to32 else "s_dec", (s, nx, nw, *places(X, W, to32 and WAY["scores"]), o, I(M), I(N), I(K)), n, X.device); u = None; mark = 0x7fffffff if to32 else 65536; A32["outputs"] += n; A32["fp64"] += n
    if WAY["list"] and X.device.type != "cpu": listed(exact, X, W, o, mark)
    else: u = (o == mark).nonzero().flatten(); A32["fp64"] -= u.numel(); A32["exactly_again"] += u.numel()
    if u is not None and u.numel():
        o[u] = again(exact, X, W, u, WAY["together"])
    if to32 and os.environ.get("CSPEC_UNIT32") == "1":      # what the unit would say with an fp32 output: counts, and the same number?
        for b in range(H):
            z, p = torch.empty(M * N, dtype=torch.int32, device=X.device), torch.empty(M * N, dtype=torch.int32, device=X.device); run("s_unit32", (X[b].contiguous(), W[b].contiguous(), z, p, L(N), I(K)), M * N, X.device); d = o.view(H, -1)[b]
            A32["unit_outputs"] += M * N; A32["unit_first"] += int((p == 1).sum()); A32["unit_later"] += int(((p > 1) & (p < 100)).sum()); A32["unit_software"] += int((p >= 100).sum()); A32["unit_most_passes"] = max(A32["unit_most_passes"], int((p % 100).max())); A32["unit_different"] += int(((z != d) & ((z | d) & 0x7fffffff != 0)).sum())
    return o.view(H, M, N).view(torch.float32) if to32 else torch.where(o >= 32768, o - 65536, o).to(torch.int16).view(H, M, N).view(torch.bfloat16)
def table(name, dev):
    if (name, dev) not in _t: _t[name, dev] = torch.frombuffer(bytearray(open(f"{HERE}/tables/{name}.bf16", "rb").read()), dtype=torch.int16).to(dev)
    return _t[name, dev]
def unary(name):
    def f(x):
        if x.dtype == torch.bfloat16 and name in TABLES: DONE[name, "bf16"] += 1
        if x.dtype == torch.bfloat16 and name in TABLES and WAY["table"] and x.device.type != "cpu": x = x.contiguous(); o = torch.empty_like(x); run("s_table", (x, table(name, x.device), o), x.numel(), x.device); return o
        if x.dtype == torch.bfloat16 and name in TABLES: return table(name, x.device)[x.contiguous().view(torch.int16).long() & 65535].view(torch.bfloat16)
        if x.dtype == torch.float32 and name in F: DONE[name, "fp32"] += 1; x = x.contiguous(); o = torch.empty_like(x); run("s_fun", (I(F[name]), x, o), x.numel(), x.device); return o
        LEFT[name, str(x.dtype)] += 1; o = torch.empty(0, dtype=torch.result_type(x, 1.0), device=x.device); g = getattr(torch._C._nn, name, None) if name == "silu" else getattr(torch, name); return g(x, out=o)
    return f
def pow(b, y):
    if y.dtype != torch.float32: LEFT["pow", str(y.dtype)] += 1; return torch.pow(b, y, out=torch.empty(0, dtype=torch.result_type(b, y), device=y.device))
    DONE["pow", "fp32"] += 1; x = y.cpu().contiguous(); o = torch.empty_like(x); cpu().s_pow(ctypes.c_float(b), P(x), P(o), L(x.numel())); return o.to(y.device)
def square(x, y):
    if y == 2 and x.dtype in (torch.float32, torch.bfloat16): DONE["square", str(x.dtype)] += 1; return torch.mul(x, x)      # one product, rounded once: not left to a power function
    LEFT["pow", f"{x.dtype} to the power {y}"] += 1; return torch.pow(x, y, out=torch.empty(0, dtype=torch.result_type(x, y), device=x.device))
def mean(x, dim=None, keepdim=False, *, dtype=None):
    d = [dim] if isinstance(dim, int) else list(dim or [])
    if x.dtype != torch.float32 or dtype not in (None, torch.float32) or len(d) != 1 or d[0] not in (-1, x.dim() - 1) or x.dim() == 0: LEFT["mean", str(x.dtype)] += 1; return torch.mean(x, dim, keepdim, dtype=dtype, out=torch.empty(0, dtype=dtype or x.dtype, device=x.device))
    DONE["mean", "fp32"] += 1; x = x.contiguous(); o = torch.empty(x.shape[:-1] + ((1,) if keepdim else ()), dtype=x.dtype, device=x.device)
    if WAY["one"] and WAY["mean"] and x.device.type != "cpu" and o.numel() <= most(): c = ones("mean", x.device); run("s_mean1", (x, o, c, ctypes.c_double(FACTOR), I(COUNT_ONE), I(x.shape[-1])), 256 * o.numel(), x.device)
    else: run("s_mean", (x, o, I(x.shape[-1])), o.numel(), x.device)
    return o
def softmax16(s):      # last dimension, fp32 in, bf16 out
    K = s.shape[-1]; n = s.numel() // K if K else 0; w = torch.empty(s.shape, dtype=torch.int16, device=s.device)
    if WAY["one"] and WAY["soft"] and s.device.type != "cpu" and n <= most(): run("s_soft1", (s, w, ones("softmax", s.device), ctypes.c_double(FACTOR), I(COUNT_ONE), I(K)), 256 * n, s.device)
    else: run("s_soft", (s, w, I(K)), n, s.device)
    return w.view(torch.bfloat16)
def attention(q, k, v, attn_mask=None, dropout_p=0.0, is_causal=False, *, scale=None, enable_gqa=False):
    if q.dtype != torch.bfloat16 or dropout_p: raise NotImplementedError("same bits: attention only for bf16 and without dropout")
    if enable_gqa and k.shape[-3] != q.shape[-3]: n = q.shape[-3] // k.shape[-3]; assert n * k.shape[-3] == q.shape[-3]; k, v = k.repeat_interleave(n, -3), v.repeat_interleave(n, -3)      # several heads of the query share one of the keys
    DONE["attention", "bf16"] += 1; Lq, D = q.shape[-2:]; Lk = k.shape[-2]; B = q.shape[:-2]; scale = 1 / math.sqrt(D) if scale is None else scale; q, k, v = [t.contiguous().reshape(-1, *t.shape[-2:]) for t in (q, k.expand(*B, *k.shape[-2:]), v.expand(*B, *v.shape[-2:]))]; b = [cspec.C[n] for n in ("outputs", "first", "later", "software", "refused")]
    s = (many(q, k).float() if ATTENTION == "1" else other(q, k, "s_bb32", True)) * scale; m = None
    if is_causal: m = torch.ones(Lq, Lk, dtype=torch.bool, device=q.device).tril()
    elif attn_mask is not None: m = attn_mask.expand(*B, Lq, Lk).reshape(-1, Lq, Lk)
    if m is not None: s = s.masked_fill(~m, -math.inf) if m.dtype == torch.bool else s + m.float()
    s = s.contiguous(); w = softmax16(s)
    if ATTENTION == "3": w = torch.empty(s.shape, dtype=torch.float32, device=s.device); run("s_soft32", (s, w, I(Lk)), s.shape[0] * Lq, s.device); o = other(w, v.transpose(1, 2).contiguous(), "s_fb16", False).view(*B, Lq, v.shape[-1])
    else: o = many(w, v.transpose(1, 2).contiguous()).view(*B, Lq, v.shape[-1])
    for n, y in zip(("outputs", "first", "later", "software", "refused"), b): ATT[n] += cspec.C[n] - y
    return o
def install(names):
    names = ALL if names == "all" else [n for n in names.split(",") if n]; lib = torch.library.Library("aten", "IMPL"); assert set(names) <= set(ALL), names
    for d in ("CPU", "CUDA"):
        for n in names: lib.impl({"mean": "mean.dim", "attention": "scaled_dot_product_attention", "pow": "pow.Scalar"}.get(n, n), mean if n == "mean" else pow if n == "pow" else attention if n == "attention" else unary(n), d)
        if "pow" in names: lib.impl("pow.Tensor_Scalar", square, d)
    return lib
def setting():
    """One line: how the answers of this process are computed, and with which code. Scripts that change WAY or ATTENTION afterwards say so in their own lines."""
    v = next((open(f).read().strip() for f in (HERE + "/VERSION", os.path.dirname(HERE) + "/VERSION") if os.path.exists(f)), "not recorded"); h = hashlib.sha256(b"".join(open(f"{HERE}/{f}", "rb").read() for f in ("cspec.py", "same.py", *FILES))).hexdigest()[:12]
    small = ("small products" if ONE_M is None else f"up to {ONE_M} rows") + " everything in one kernel, else: " if WAY["one"] else ""
    way = f"fp64 first; undecided outputs: {small}{f'one list of {CAP} on the GPU' if WAY['list'] else 'collected by the CPU'}; test for exact fp64 sums: scores {'on' if WAY['scores'] else 'off'}, second product and linear layers {'on' if WAY['exact'] else 'off'}" if cspec.FAST else "integer model of the circuit" + (", any input" if cspec.ANY else ", recommended unit")
    return f"SETTING commit {v} | code {h} | attention version {ATTENTION} | {way}; weights kept in fp64 {'in recorded texts' if WAY['keep'] == 'recorded' else 'on' if WAY['keep'] else 'off'}; softmax in one kernel {'on' if WAY['soft'] else 'off'}"
print(setting(), flush=True)
