"""fv2 in one kernel on AMD Matrix Cores (stage3/fv2_mfma.hip): the same bits as fv2.linear. usage: import; prepare(w) once per weight, then linear(x, pw).
The weights go into the shape of v_mfma_i32_32x32x16_i8 once (wprep); the kernel multiplies both input pieces with them, joins and rounds once."""
import ctypes, os, torch, fv1, fv2, fv2fast
H = os.path.dirname(os.path.abspath(__file__)); KERNEL = None
def wprep(q):
    """q (N, K) int8 -> (N/32 * K/16 * 64,) int64: Wp[(ct * K/16 + kb) * 64 + l] = column 32 ct + l % 32, k 16 kb + 8 (l / 32) .. + 7"""
    N, K = q.shape; assert N % 32 == 0 and K % 16 == 0
    return q.reshape(N // 32, 32, K // 16, 2, 8).permute(0, 2, 3, 1, 4).contiguous().view(torch.int64).reshape(-1)
class Prepared(fv2fast.Prepared):
    def __init__(s, w):
        super().__init__(w); s.Wp = wprep(s.qT.T.contiguous())
def heads():
    """every header the kernels include: the one list for the loader, the bench and the practice in the image"""
    return {n: open(f"{H}/{n}").read() for n in ("fv2_join.h", "fv2_round_fast.h", "fv2_xscale.h")}
XS = None      # the kernel fv2_xscale (input scaling and split in whole numbers, fv2_xscale.hip); FUSED: linear() uses it in place of the torch operations of fv2.xscale and fv2.split
FUSED = True
def source(bounds="__launch_bounds__(256)", defines=()):
    """the kernel text; defines: FV2_LDSB (weights through LDS), FV2_PREFETCH (next tile into registers while multiplying; needs FV2_LDSB)"""
    return "".join(f"#define {d}\n" for d in defines) + open(f"{H}/fv2_mfma.hip").read().replace("__launch_bounds__(256)", bounds)
def load_kernel(defines=()):
    """defines: see source(); always two waves a SIMD (the quicker budget on the MI300X, results/amd/2027-01-01_int8_race_MI300X_kernel)"""
    global KERNEL
    import hip
    class G: pass
    g = G(); hip.load(g, source("__launch_bounds__(256, 2)", defines), heads(), ("fv2_mfma",)); KERNEL = g
    global XS
    if XS is None: x = G(); hip.load(x, open(f"{H}/fv2_xscale.hip").read(), heads(), ("fv2_xscale",)); XS = x
def run(hi, lo, e, rowbad, pw, raw=False):
    """hi, lo int8 (M, K) with M % 128 == 0; returns bf16 (M, N), or the two int32 sums if raw"""
    M, K = hi.shape; N = pw.N; assert M % 128 == 0 and N % 128 == 0 and K % 64 == 0 and K == pw.K
    dev = hi.device; out = torch.empty(M, N, dtype=torch.bfloat16, device=dev)
    rh = torch.empty(M, N, dtype=torch.int32, device=dev) if raw else torch.empty(1, dtype=torch.int32, device=dev); rl = torch.empty_like(rh)
    P = lambda t: ctypes.c_void_p(t.data_ptr()); I = ctypes.c_int
    args = [P(hi), P(lo), P(pw.Wp), P(e), P(rowbad), P(pw.ms), P(pw.k), P(pw.bad), P(out), P(rh), P(rl), I(M), I(N), I(K), I(1 if raw else 0)]
    arr = (ctypes.c_void_p * len(args))(*[ctypes.cast(ctypes.pointer(a), ctypes.c_void_p) for a in args])
    r = KERNEL.cu.cuLaunchKernel(KERNEL.f["fv2_mfma"], N // 128, M // 128, 1, 256, 1, 1, 0, ctypes.c_void_p(torch.cuda.current_stream().cuda_stream), arr, None)
    if r: raise RuntimeError(f"fv2_mfma launch error {r}")
    return (rh, rl) if raw else out
def xscale_fused(x2, Mp):
    """fv2.xscale and fv2.split of x2 (M, K) bf16 by the kernel fv2_xscale: hi, lo int8 (Mp, K), e int32 (Mp), bad uint8 (Mp); rows M .. Mp-1 zero"""
    M, K = x2.shape; dev = x2.device; x2 = x2.contiguous(); hi = torch.empty(Mp, K, dtype=torch.int8, device=dev); lo = torch.empty_like(hi); e = torch.empty(Mp, dtype=torch.int32, device=dev); bad = torch.empty(Mp, dtype=torch.uint8, device=dev)
    P = lambda t: ctypes.c_void_p(t.data_ptr()); I = ctypes.c_int; args = [P(x2), P(hi), P(lo), P(e), P(bad), I(M), I(K)]
    arr = (ctypes.c_void_p * len(args))(*[ctypes.cast(ctypes.pointer(a), ctypes.c_void_p) for a in args])
    r = XS.cu.cuLaunchKernel(XS.f["fv2_xscale"], Mp, 1, 1, 256, 1, 1, 0, ctypes.c_void_p(torch.cuda.current_stream().cuda_stream), arr, None)
    if r: raise RuntimeError(f"fv2_xscale launch error {r}")
    return hi, lo, e, bad
def linear(x, pw, fused=None):
    """fv2.linear by the one kernel (rows padded to 128); fused (default FUSED): the input scaling by fv2_xscale, else by the torch operations of fv2"""
    fused = FUSED if fused is None else fused; shape = x.shape; x2 = x.reshape(-1, shape[-1]); M = x2.shape[0]
    if fused:
        hi, lo, e, bad = xscale_fused(x2, M + (-M) % 128); return run(hi, lo, e, bad, pw)[:M].reshape(*shape[:-1], pw.N)
    e, qx, bx = fv2.xscale(x2); hi, lo = fv2.split(qx); pad = (-M) % 128
    hi, lo = hi.to(torch.int8), lo.to(torch.int8)
    if pad: hi = torch.cat([hi, hi.new_zeros(pad, hi.shape[1])]); lo = torch.cat([lo, lo.new_zeros(pad, lo.shape[1])]); e = torch.cat([e, e.new_zeros(pad)]); bx = torch.cat([bx, bx.new_zeros(pad)])
    o = run(hi.contiguous(), lo.contiguous(), e.to(torch.int32), bx.to(torch.uint8), pw)
    return o[:M].reshape(*shape[:-1], pw.N)
