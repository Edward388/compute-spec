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
Not for training. Anything else (other types, other dimensions) stays with PyTorch and is counted in LEFT."""
import collections, ctypes, glob, math, os, subprocess, tempfile, torch, cspec
HERE = cspec.HERE; F = dict(cos=0, sin=1, exp=2, rsqrt=3); TABLES = ("silu", "sigmoid", "tanh", "cos", "sin", "exp", "rsqrt"); ALL = ("pow", "cos", "sin", "exp", "rsqrt", "mean", "silu", "sigmoid", "tanh", "attention")
DONE = collections.Counter(); LEFT = collections.Counter(); ATT = collections.Counter(); _c = None; _g = None; _t = {}
P = lambda t: ctypes.c_void_p(t.data_ptr()); I = ctypes.c_int; L = ctypes.c_long
def cpu():
    global _c
    if _c is None: so = os.path.join(os.environ.get("CSPEC_DIR") or tempfile.mkdtemp(prefix="cspec_"), f"libsame{os.getpid()}.so"); subprocess.run(["gcc", "-O3", "-march=native", "-ffp-contract=off", "-frounding-math", "-fPIC", "-Dcr_powf=o_powf", "-c", "-o", so + ".o", HERE + "/cr/core-math/powf.c"], check=True); subprocess.run(["g++", "-O3", "-march=native", "-ffp-contract=off", "-std=c++20", "-fopenmp", "-shared", "-fPIC", "-I", HERE + "/cr", "-o", so, HERE + "/same_cpu.cpp", so + ".o"], check=True); _c = ctypes.CDLL(so)
    return _c
K = """#define FN static __device__ __forceinline__
#include "sameops.h"
#define ID long i = (long)blockIdx.x * blockDim.x + threadIdx.x; if (i >= n) return
extern "C" __global__ void s_fun(int f, const float *x, float *o, long n) { ID; o[i] = fun(f, x[i]); }
extern "C" __global__ void s_mean(const float *x, float *o, int K, long n) { ID; o[i] = mean_row(x + i * K, K); }
extern "C" __global__ void s_soft(const float *x, b16 *o, int K, long n) { ID; softmax_row(x + i * K, o + i * K, K); }
extern "C" __global__ void s_d2b(const double *x, b16 *o, long n) { ID; o[i] = d2b(x[i]); }
extern "C" __global__ void s_dec(const double *s, const double *nx, const double *nw, int *o, int M, int N, int K, long n) { ID; long h = i / ((long)M * N), r = i / N % M, c = i % N; o[i] = (int)decide(s[i], nx[h * M + r], nw[h * N + c], K); }
"""
class Gpu(cspec.Gpu):
    def __init__(s):
        if torch.version.hip: import hip; hip.load(s, K, {"sameops.h": open(HERE + "/sameops.h").read(), "crmath.h": open(HERE + "/cr/crmath.h").read()}, ("s_fun", "s_mean", "s_soft", "s_d2b", "s_dec")); return
        import nvidia.cuda_nvrtc as p
        rt = ctypes.CDLL(glob.glob(list(p.__path__)[0] + "/lib/libnvrtc.so*")[0]); s.cu = ctypes.CDLL("libcuda.so.1"); V = ctypes.c_void_p; pr = V(); torch.zeros(1, device="cuda"); a = torch.cuda.get_device_capability(); C = ctypes.c_char_p
        o = [f"--gpu-architecture=compute_{a[0]}{a[1]}".encode(), b"-default-device", b"--std=c++20", b"-device-int128", b"-fmad=false", b"-ftz=false", b"-prec-div=true", b"-prec-sqrt=true"]; H = [open(HERE + f, "rb").read() for f in ("/sameops.h", "/cr/crmath.h")]
        rt.nvrtcCreateProgram(ctypes.byref(pr), K.encode(), b"same.cu", 2, (C * 2)(*H), (C * 2)(b"sameops.h", b"crmath.h")); r = rt.nvrtcCompileProgram(pr, len(o), (C * len(o))(*o)); n = ctypes.c_size_t()
        if r: rt.nvrtcGetProgramLogSize(pr, ctypes.byref(n)); b = ctypes.create_string_buffer(n.value); rt.nvrtcGetProgramLog(pr, b); raise RuntimeError(b.value.decode()[:3000])
        rt.nvrtcGetPTXSize(pr, ctypes.byref(n)); b = ctypes.create_string_buffer(n.value); rt.nvrtcGetPTX(pr, b); m = V(); s.ok(s.cu.cuModuleLoadData(ctypes.byref(m), b)); s.f = {}
        for k in ("s_fun", "s_mean", "s_soft", "s_d2b", "s_dec"): f = V(); s.ok(s.cu.cuModuleGetFunction(ctypes.byref(f), m, k.encode())); s.f[k] = f
def run(k, args, n, dev):
    global _g
    if dev.type == "cpu": getattr(cpu(), k)(*[P(a) if isinstance(a, torch.Tensor) else a for a in args], L(n))
    else:
        if _g is None: _g = Gpu()
        _g.run(k, args, n)
def fast(X, W):
    """The same numbers as from the unit, sooner. X: H x M x K, W: H x N x K, bf16. First in fp64 with the BLAS of the machine and a bound; what the bound does not decide is computed exactly. Assumes that this BLAS adds up the K products in some order (no Strassen)."""
    H, M, K = X.shape; N = W.shape[1]; n = H * M * N; C = cspec.C; C["calls"] += H; C["outputs"] += n; C["products"] += n * K; o = torch.empty(n, dtype=torch.int32, device=X.device)
    if K > 2 ** 20: raise ValueError("more than 2^20 products")
    x, w = X.double(), W.double(); s = torch.bmm(x, w.transpose(1, 2)).contiguous(); nx, nw = [(t * t).sum(-1).sqrt().contiguous() for t in (x, w)]; run("s_dec", (s, nx, nw, o, I(M), I(N), I(K)), n, X.device); u = (o == 65536).nonzero().flatten(); C["fp64"] = C.get("fp64", 0) + n - u.numel()
    if u.numel():
        C["exactly_again"] = C.get("exactly_again", 0) + u.numel(); a = u // (M * N); xx, ww = [t.contiguous().view(torch.int16) for t in (X, W)]
        for h in a.unique().tolist():
            at = u[a == h] - h * M * N; q = torch.empty(at.numel(), dtype=torch.int32, device=X.device)
            if X.device.type == "cpu": cspec.cpu().exact_cells(P(xx[h]), P(ww[h]), P(at), P(q), L(N), L(K), L(at.numel()))
            else:
                if cspec._gpu is None: cspec._gpu = cspec.Gpu()
                cspec._gpu.run("exact_at", (xx[h].contiguous(), ww[h].contiguous(), at.contiguous(), q, L(N), I(K)), at.numel())
            o[u[a == h]] = q
    o = torch.where(o >= 32768, o - 65536, o).to(torch.int16).view(H, M, N)
    if cspec.CHECK:
        z = lambda t: torch.where(t == -32768, 0, t)
        for h in range(H): e = cspec.exact_all(X[h].contiguous(), W[h].contiguous()); C["checked"] += e.numel(); C["wrong"] += int((z(o[h]) != z(e)).sum())
    return o.view(torch.bfloat16)
def many(X, W): return fast(X, W) if cspec.FAST else torch.stack([cspec.matmul(X[h], W[h], False) for h in range(len(X))])
def table(name, dev):
    if (name, dev) not in _t: _t[name, dev] = torch.frombuffer(bytearray(open(f"{HERE}/tables/{name}.bf16", "rb").read()), dtype=torch.int16).to(dev)
    return _t[name, dev]
def unary(name):
    def f(x):
        if x.dtype == torch.bfloat16 and name in TABLES: DONE[name, "bf16"] += 1; return table(name, x.device)[x.contiguous().view(torch.int16).long() & 65535].view(torch.bfloat16)
        if x.dtype == torch.float32 and name in F: DONE[name, "fp32"] += 1; x = x.contiguous(); o = torch.empty_like(x); run("s_fun", (I(F[name]), x, o), x.numel(), x.device); return o
        LEFT[name, str(x.dtype)] += 1; o = torch.empty(0, dtype=torch.result_type(x, 1.0), device=x.device); g = getattr(torch._C._nn, name, None) if name == "silu" else getattr(torch, name); return g(x, out=o)
    return f
def pow(b, y):
    if y.dtype != torch.float32: LEFT["pow", str(y.dtype)] += 1; return torch.pow(b, y, out=torch.empty(0, dtype=torch.result_type(b, y), device=y.device))
    DONE["pow", "fp32"] += 1; x = y.cpu().contiguous(); o = torch.empty_like(x); cpu().s_pow(ctypes.c_float(b), P(x), P(o), L(x.numel())); return o.to(y.device)
def mean(x, dim=None, keepdim=False, *, dtype=None):
    d = [dim] if isinstance(dim, int) else list(dim or [])
    if x.dtype != torch.float32 or dtype not in (None, torch.float32) or len(d) != 1 or d[0] not in (-1, x.dim() - 1) or x.dim() == 0: LEFT["mean", str(x.dtype)] += 1; return torch.mean(x, dim, keepdim, dtype=dtype, out=torch.empty(0, dtype=dtype or x.dtype, device=x.device))
    DONE["mean", "fp32"] += 1; x = x.contiguous(); o = torch.empty(x.shape[:-1] + ((1,) if keepdim else ()), dtype=x.dtype, device=x.device); run("s_mean", (x, o, I(x.shape[-1])), o.numel(), x.device); return o
def attention(q, k, v, attn_mask=None, dropout_p=0.0, is_causal=False, *, scale=None, enable_gqa=False):
    if q.dtype != torch.bfloat16 or dropout_p: raise NotImplementedError("same bits: attention only for bf16 and without dropout")
    if enable_gqa and k.shape[-3] != q.shape[-3]: n = q.shape[-3] // k.shape[-3]; assert n * k.shape[-3] == q.shape[-3]; k, v = k.repeat_interleave(n, -3), v.repeat_interleave(n, -3)      # several heads of the query share one of the keys
    DONE["attention", "bf16"] += 1; Lq, D = q.shape[-2:]; Lk = k.shape[-2]; B = q.shape[:-2]; scale = 1 / math.sqrt(D) if scale is None else scale; q, k, v = [t.contiguous().reshape(-1, *t.shape[-2:]) for t in (q, k.expand(*B, *k.shape[-2:]), v.expand(*B, *v.shape[-2:]))]; b = [cspec.C[n] for n in ("outputs", "first", "later", "software", "refused")]
    s = many(q, k).float() * scale; m = None
    if is_causal: m = torch.ones(Lq, Lk, dtype=torch.bool, device=q.device).tril()
    elif attn_mask is not None: m = attn_mask.expand(*B, Lq, Lk).reshape(-1, Lq, Lk)
    if m is not None: s = s.masked_fill(~m, -math.inf) if m.dtype == torch.bool else s + m.float()
    s = s.contiguous(); w = torch.empty(s.shape, dtype=torch.int16, device=s.device); run("s_soft", (s, w, I(Lk)), s.shape[0] * Lq, s.device); w = w.view(torch.bfloat16)
    o = many(w, v.transpose(1, 2).contiguous()).view(*B, Lq, v.shape[-1])
    for n, y in zip(("outputs", "first", "later", "software", "refused"), b): ATT[n] += cspec.C[n] - y
    return o
def install(names):
    names = ALL if names == "all" else [n for n in names.split(",") if n]; lib = torch.library.Library("aten", "IMPL"); assert set(names) <= set(ALL), names
    for d in ("CPU", "CUDA"):
        for n in names: lib.impl({"mean": "mean.dim", "attention": "scaled_dot_product_attention", "pow": "pow.Scalar"}.get(n, n), mean if n == "mean" else pow if n == "pow" else attention if n == "attention" else unary(n), d)
    return lib
