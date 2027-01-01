"""fv2 the fast way (notes/fv2_speed_plan.md): the same definition as fv2.linear, the same bits.
The two products are int8 x int8 -> int32 (torch._int_mm: cuBLAS on NVIDIA, hipBLASLt on AMD). Whole-number sums are exact in any order while they stay below 2^31
(|hi|, |lo| <= 128, |q_w| <= 127, K <= 16384: |sum| <= 128 * 127 * 16384 < 2^28), so no assumption about the library's order is needed, only that it adds whole numbers correctly.
Joining 256 * hi + lo, the weight scale and the one rounding to bf16: whole numbers only, in one kernel (fv2_join.h), the same text on CPU, NVIDIA and AMD."""
import ctypes, os, torch, fv1, fv2
H = os.path.dirname(os.path.abspath(__file__))
class Prepared:
    """the weights once: q_w as int8 (K, N) for the product, ms and k of s_w = ms * 2^k, bad columns"""
    def __init__(s, w):
        sw, qw, bad = fv2.wscale(w); f, p = torch.frexp(sw.double())
        s.qT = qw.to(torch.int8).T.contiguous(); s.ms = torch.round(f * 256).to(torch.int32); s.k = (p - 8).to(torch.int32); s.bad = bad.to(torch.uint8); s.N, s.K = w.shape
def products(x, pw):
    """e (rows) and the two int32 sums, for x (M, K) bf16"""
    e, qx, bx = fv2.xscale(x); hi, lo = fv2.split(qx); M = x.shape[0]
    a = torch.cat([hi, lo]).to(torch.int8); pad = (-a.shape[0]) % 8 + (16 if a.shape[0] < 17 else 0)      # _int_mm needs more than 16 rows
    if pad: a = torch.cat([a, a.new_zeros(pad, a.shape[1])])
    C = torch._int_mm(a, pw.qT) if a.is_cuda else (a.double() @ pw.qT.double()).to(torch.int32)      # on the CPU (tests only) the same exact sums
    return e.to(torch.int32), bx.to(torch.uint8), C[:M], C[M:2 * M]
def join_torch(e, rowbad, hi, lo, pw):
    """the join in torch ops, whole numbers, used where no kernel is loaded (CPU tests): the same as fv2.linear"""
    S = 256 * hi.double() + lo.double(); o = fv1.round_bf16(S * pw.ms.double(), e.double().unsqueeze(-1) + pw.k.double())
    return torch.where(rowbad.bool().unsqueeze(-1) | pw.bad.bool(), torch.full_like(o, float("nan")), o)
KERNEL = None
def load_kernel():
    """compile fv2_join for this card (NVRTC on NVIDIA, hiprtc on AMD) with the flags of the rest of our kernels"""
    global KERNEL
    text = open(f"{H}/fv2_join_kernel.cu").read(); heads = {"fv2_join.h": open(f"{H}/fv2_join.h").read()}
    class G: pass
    g = G()
    if torch.version.hip: import hip; hip.load(g, text, heads, ("fv2_join",))
    else:      # NVRTC, as cspec.Gpu does it (no fast math is the default there; integer code anyway)
        import glob, nvidia.cuda_nvrtc as p
        rt = ctypes.CDLL(glob.glob(list(p.__path__)[0] + "/lib/libnvrtc.so*")[0]); g.cu = ctypes.CDLL("libcuda.so.1"); V = ctypes.c_void_p; pr = V(); n = ctypes.c_size_t()
        torch.zeros(1, device="cuda"); c = torch.cuda.get_device_capability(); opt = [f"--gpu-architecture=compute_{c[0]}{c[1]}".encode(), b"-default-device"]
        rt.nvrtcCreateProgram(ctypes.byref(pr), text.encode(), b"fv2_join.cu", 1, (ctypes.c_char_p * 1)(heads["fv2_join.h"].encode()), (ctypes.c_char_p * 1)(b"fv2_join.h"))
        if rt.nvrtcCompileProgram(pr, len(opt), (ctypes.c_char_p * len(opt))(*opt)): rt.nvrtcGetProgramLogSize(pr, ctypes.byref(n)); b_ = ctypes.create_string_buffer(n.value); rt.nvrtcGetProgramLog(pr, b_); raise RuntimeError(b_.value.decode()[:3000])
        rt.nvrtcGetPTXSize(pr, ctypes.byref(n)); b_ = ctypes.create_string_buffer(n.value); rt.nvrtcGetPTX(pr, b_); m = V()
        if g.cu.cuModuleLoadData(ctypes.byref(m), b_): raise RuntimeError("CUDA: load fv2_join")
        f = V(); g.f = {"fv2_join": f}
        if g.cu.cuModuleGetFunction(ctypes.byref(f), m, b"fv2_join"): raise RuntimeError("CUDA: kernel fv2_join")
    KERNEL = g
def join_kernel(e, rowbad, hi, lo, pw):
    M, N = hi.shape; out = torch.empty(M, N, dtype=torch.bfloat16, device=hi.device); g = KERNEL
    hi, lo = hi.contiguous(), lo.contiguous(); P = lambda t: ctypes.c_void_p(t.data_ptr())
    args = [P(hi), P(lo), P(e), P(rowbad), P(pw.ms), P(pw.k), P(pw.bad), P(out), ctypes.c_longlong(M), ctypes.c_longlong(N)]
    arr = (ctypes.c_void_p * len(args))(*[ctypes.cast(ctypes.pointer(a), ctypes.c_void_p) for a in args])
    bx, by = min((N + 255) // 256, 4096), min(M, 65535)      # rows along y, columns along x (no division in the kernel)
    r = g.cu.cuLaunchKernel(g.f["fv2_join"], bx, by, 1, 256, 1, 1, 0, ctypes.c_void_p(torch.cuda.current_stream().cuda_stream), arr, None)
    if r: raise RuntimeError(f"fv2_join launch error {r}")
    return out
def linear(x, pw):
    shape = x.shape; x2 = x.reshape(-1, shape[-1]); e, rb, hi, lo = products(x2, pw)
    o = join_kernel(e, rb, hi, lo, pw) if (x.is_cuda and KERNEL is not None) else join_torch(e, rb, hi, lo, pw)
    return o.reshape(*shape[:-1], pw.N)
def install(model):
    """fv2 the fast way on the seven linear layers (the same bits as fv2.install(model, 'fv2')); weights prepared once"""
    n = 0
    if next(model.parameters()).is_cuda and KERNEL is None: load_kernel()
    for name, mod in model.named_modules():
        if name.split(".")[-1] in fv1.LAYERS:
            pw = Prepared(mod.weight.data); mod.forward = lambda x, pw=pw: linear(x, pw); n += 1
    return n
