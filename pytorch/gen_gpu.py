"""The float operations of gen_ops.py on a GPU: every rounded number from the CUDA (HIP on AMD) that Lean printed from the same
programs as the C files of CSPEC_GENERATED32 (One/G/PrintGpu32.lean: DIR/gpu/NAME_rows.cu and NAME_dot.cu, NAME as the .c file).
Each GPU file = the maker's trusted first lines + the letters of the C function (the same letters as NAME.c) + one of two kernels:
  rows: z[i] = answer(x + i*n, y + i*n, n)          dot: z[i] = answer(x + (i/cols)*n, y + (i%cols)*n, n)
and the loop start_all(x, y, z, rows, cols, n) that splits the launches below 2^32 threads (proved in One/GpuTextT.lean).
What PyTorch does here: moves only (copies, stack, broadcast, gather, the view of int64 as two int32, int32 -> int64 of an index).
CSPEC_GPU_EMU=1: the same files are compiled by g++ with the kernel launch turned into a loop over blocks and threads, on CPU
tensors (a test without a card; the printed letters after the trusted lines are used unchanged)."""
import ctypes, hashlib, os, subprocess, sys, tempfile
import torch
HERE = os.path.dirname(os.path.abspath(__file__)); _lib = {}
CU_LINES = ("#include <cuda_runtime.h>\n#include <stdint.h>\ntypedef unsigned long long W;\n#define restrict __restrict__\n"
            "#define START(GRID, BLOCK, ...) if ((cells<<<(unsigned)(GRID), (unsigned)(BLOCK)>>>(__VA_ARGS__), cudaGetLastError()) != cudaSuccess) return 1\n"
            "#define FINISH (cudaDeviceSynchronize() != cudaSuccess)\nstatic __device__\n")
# for the test without a card only: launches become loops; each launch must stay below 2^32 threads, as on the card
EMU_LINES = ("#include <stdint.h>\n#include <stdio.h>\ntypedef unsigned long long W;\n#define restrict __restrict__\n#define __global__\n#define __device__\n"
             "struct D3 { unsigned x; };\nstatic D3 blockIdx, blockDim, threadIdx;\nstatic unsigned long long emu_launch_count = 0, emu_thread_count = 0;\n"
             "extern \"C\" unsigned long long emu_launches(void) { return emu_launch_count; }\nextern \"C\" unsigned long long emu_threads(void) { return emu_thread_count; }\n"
             "#define START(GRID, BLOCK, ...) do { unsigned long long g_ = (GRID), b_ = (BLOCK); if (g_ == 0 || b_ == 0 || g_ * b_ >= (1ull << 32)) return 1; emu_launch_count++; "
             "blockDim.x = (unsigned)b_; for (unsigned long long bi = 0; bi < g_; bi++) for (unsigned long long ti = 0; ti < b_; ti++) { blockIdx.x = (unsigned)bi; threadIdx.x = (unsigned)ti; emu_thread_count++; cells(__VA_ARGS__); } } while (0)\n"
             "#define FINISH 0\nstatic\n")
EMU = os.environ.get("CSPEC_GPU_EMU") == "1" or os.environ.get("GEN32_GPU_EMU_ALL") == "1"
def gdir(): return os.environ.get("CSPEC_GENERATED32GPU") or os.path.join(os.path.abspath(os.environ["CSPEC_GENERATED32"]), "gpu")
def lib(name, kind):
    key = (name, kind)
    if key not in _lib:
        hip = bool(torch.version.hip) and not EMU; a = os.path.join(gdir(), f"{name}_{kind}.{'hip' if hip else 'cu'}")
        h = hashlib.sha256(open(a, "rb").read()).hexdigest()[:16]      # GEN32_GPU_CACHE: a folder kept between runs; a library is named by the hash of its file
        d = os.environ.get("GEN32_GPU_CACHE") or os.environ.get("CSPEC_DIR") or tempfile.mkdtemp(prefix="gengpu_"); os.makedirs(d, exist_ok=True); so = os.path.join(d, f"libgengpu_{name}_{kind}_{h}{'_emu' if EMU else ''}.so")
        if os.path.exists(so): pass
        elif EMU:
            t = open(a).read()
            if not t.startswith(CU_LINES): raise RuntimeError(f"{a}: not the trusted first lines of a printed CUDA file")
            src = os.path.join(d, f"emu_{name}_{kind}.cpp"); open(src, "w").write(EMU_LINES + t[len(CU_LINES):])
            subprocess.run(["g++", "-O2", "-shared", "-fPIC", "-w", "-o", so, src], check=True)
        else:
            subprocess.run(["hipcc", "-O3", "-shared", "-fPIC", "-o", so, a] if hip else ["nvcc", "-O3", "-shared", "-Xcompiler", "-fPIC", "-o", so, a], check=True)
        L = ctypes.CDLL(so); L.start_all.restype = ctypes.c_int; L.start_all.argtypes = [ctypes.c_void_p] * 3 + [ctypes.c_ulonglong] * 3; _lib[key] = L
        print(f"GENERATED32 GPU {os.path.basename(a)} sha256 {hashlib.sha256(open(a, 'rb').read()).hexdigest()}{' (emulated on the CPU)' if EMU else ''}", file=sys.stderr, flush=True)
    return _lib[key]
def _start(name, kind, x, y, z, rows, cols, n):
    for t in (x, y, z): assert t.is_contiguous() and t.device == z.device
    if z.numel() == 0: return z
    if lib(name, kind).start_all(x.data_ptr(), y.data_ptr(), z.data_ptr(), rows, cols, n): raise RuntimeError(f"the printed kernel {name}_{kind} did not start or did not finish")
    return z
POISON = os.environ.get("CSPEC_GPU_POISON") == "1"     # tests only: the answers start as a pattern, so that a place left unwritten shows
def _out(n, dt, dev): return torch.full((n,), 0x7fa5a5a5 if dt == torch.int32 else 0x7fa5, dtype=dt, device=dev) if POISON else torch.empty(n, dtype=dt, device=dev)
def rows(name, x, y, zdt, N, K):
    """z[i] = answer(x + i*K, y + i*K, K) for i < N: x and y hold N rows of K numbers"""
    assert x.numel() == N * K and y.numel() == N * K
    return _start(name, "rows", x, y, _out(N, zdt, x.device), N, 1, K)
def dot(name, x, y, zdt, R, C, K):
    """z[i*C + j] = answer(x + i*K, y + j*K, K): x holds R rows of K numbers, y C rows of K numbers"""
    assert x.numel() == R * K and y.numel() == C * K
    return _start(name, "dot", x, y, _out(R * C, zdt, x.device), R, C, K)
I32, I16 = torch.int32, torch.int16
def _c(v, dev): return torch.tensor([u - 2 ** 32 if u >= 2 ** 31 else u for u in v], dtype=I32, device=dev)
def one_row(dev): return _c([0x3f800000], dev)
def bits32(t): return t.to(torch.float32).contiguous().view(I32).reshape(-1)       # bf16 -> fp32 is exact: a move
def b16(t): return t.contiguous().view(I16).reshape(-1)
# the operations, each as the loop of gen32.c / gen_moves.c with the same C function
def mul(a, b): return rows("answer32_f32", bits32(a), bits32(b), I32, a.numel(), 1).view(torch.float32).reshape(a.shape)
def add(a, b):
    x = torch.stack((bits32(a), bits32(b)), 1).contiguous(); return dot("answer32_f32", x, _c([0x3f800000, 0x3f800000], x.device), I32, a.numel(), 1, 2).view(torch.float32).reshape(a.shape)
def to_b16(r): return dot("answer32_b16", bits32(r), one_row(r.device), I16, r.numel(), 1, 1).view(torch.bfloat16).reshape(r.shape)   # g_one: x * 1.0 rounded to bf16
def unary(name, x, zdt, out):
    f = b16(x) if x.dtype in (torch.bfloat16, torch.int16) else x.contiguous().view(I32).reshape(-1)
    return rows(name, f, f, zdt, f.numel(), 1).view(out).reshape(x.shape)
def i64(x):
    assert sys.byteorder == "little"; w = x.contiguous().reshape(-1).view(I32).reshape(-1, 2); lo, hi = w[:, 0].contiguous(), w[:, 1].contiguous()
    return rows("i64to32", lo, hi, I32, lo.numel(), 1).view(torch.float32).reshape(x.shape)
def per_row(name, x2):      # x2: rows of K fp32 bits; y is the same rows (read, not used)
    return rows(name, x2, x2, I32, x2.shape[0], x2.shape[1])
def argmax_rows(x2): return per_row("argmax32", x2).to(torch.int64)     # the place, below 2^31: an integer copy
def mm(x, y):               # x: M x K fp32, y: N x K fp32 (the columns as rows): the exact sum of each product row, rounded once
    M, K = x.shape; N = y.shape[0]; return dot("answer32_f32", bits32(x), bits32(y), I32, M, N, K).view(torch.float32).reshape(M, N)
def softmax16(s):           # as gen_ops.gen_softmax16: argmax32, answer32_f32 (s - m), exp32, soft_thi, soft_tlo, soft_w
    K = s.shape[-1]; dev = s.device
    if s.dtype != torch.float32 or not 0 < K <= 2 ** 20: raise NotImplementedError(f"generated softmax: fp32 rows of 1 to 2^20 numbers, not {s.dtype} {K}")
    xs = s.contiguous().view(I32).reshape(-1, K); R = xs.shape[0]
    idx = argmax_rows(xs); m = xs.gather(1, idx.view(R, 1)).reshape(R)
    pairs = torch.stack((xs, m.view(R, 1).expand(R, K)), 2).reshape(-1).contiguous()
    d = dot("answer32_f32", pairs, _c([0x3f800000, 0xbf800000], dev), I32, R * K, 1, 2)
    e = rows("exp32", d, d, I32, R * K, 1)
    if bool((e == 0x7fc00001).any()): raise RuntimeError("generated softmax: exp32 gave its flag 0x7fc00001 (not decided)")
    e2 = e.view(R, K); thi = per_row("soft_thi", e2); tlo = per_row("soft_tlo", e2)
    a = torch.stack((e2, tlo.view(R, 1).expand(R, K)), 2).reshape(-1).contiguous(); b = torch.stack((thi.view(R, 1).expand(R, K), m.view(R, 1).expand(R, K)), 2).reshape(-1).contiguous()
    w = rows("soft_w", a, b, I16, R * K, 2)
    if bool((w == -1).any()): raise RuntimeError("generated softmax: soft_w gave its flag 0xffff (e or t outside the range)")
    return w.view(torch.bfloat16).reshape(s.shape)
def widen(x): return unary("b16to32", x, I32, torch.float32)
def attention(q, k, v, attn_mask=None, dropout_p=0.0, is_causal=False, *, scale=None, enable_gqa=False):
    import math, same
    if dropout_p: raise NotImplementedError("generated attention: no dropout")
    if enable_gqa and k.shape[-3] != q.shape[-3]: n = q.shape[-3] // k.shape[-3]; assert n * k.shape[-3] == q.shape[-3]; k, v = k.repeat_interleave(n, -3), v.repeat_interleave(n, -3)
    Lq, D = q.shape[-2:]; Lk = k.shape[-2]; B = q.shape[:-2]; scale = 1 / math.sqrt(D) if scale is None else scale
    q, k, v = [t.contiguous().reshape(-1, *t.shape[-2:]) for t in (q, k, v)]
    if same.ATTENTION == "1": s = widen(same.many(q, k))
    elif same.ATTENTION == "2": s = torch.stack([mm(widen(q[i]), widen(k[i])) for i in range(q.shape[0])])
    else: raise NotImplementedError("generated attention: versions 1 and 2")
    s = mul(s, torch.tensor(scale, dtype=torch.float32).to(s.device).expand(s.shape))   # the Python number made fp32 by PyTorch, as PyTorch does
    m = None
    if is_causal: m = torch.ones(Lq, Lk, dtype=torch.bool, device=s.device).tril()
    elif attn_mask is not None: m = attn_mask.expand(*B, Lq, Lk).reshape(-1, Lq, Lk)
    if m is not None:
        if m.dtype == torch.bool: s = s.masked_fill(~m, -math.inf)
        else:
            mf = m if m.dtype == torch.float32 else widen(m) if m.dtype == torch.bfloat16 else None
            if mf is None: raise NotImplementedError(f"generated attention: mask of {m.dtype}")
            a, b = torch.broadcast_tensors(s, mf); s = add(a.contiguous(), b.contiguous())
    w = softmax16(s.contiguous())
    return same.many(w, v.transpose(1, 2).contiguous()).view(*B, Lq, v.shape[-1])

def _on(args): return [v for v in args if isinstance(v, torch.Tensor)]
def dispatch(f, args, kw, DONE):
    """the operations of gen_ops.Gen for tensors that are not on the CPU; NotImplemented: not one of them (PyTorch does it, counted in LEFT)"""
    A = torch.ops.aten; FLOAT = (torch.float32, torch.bfloat16); ts = _on(args)
    if not ts: return NotImplemented
    dev = next((t.device for t in ts if t.device.type != "cpu"), None)
    if dev is None and not EMU: return NotImplemented
    dev = dev or ts[0].device
    def tens(v, dt): return (v if isinstance(v, torch.Tensor) else torch.tensor(v, dtype=dt)).to(dev)
    if f in (A.mul.Tensor, A.add.Tensor) and not (f is A.add.Tensor and kw.get("alpha", 1) != 1):
        x, y = args[:2]; dt = torch.result_type(x, y)
        if dt in FLOAT:
            a, b = torch.broadcast_tensors(tens(x, dt), tens(y, dt)); a, b = a.to(dt).contiguous(), b.to(dt).contiguous()
            r = (mul if f is A.mul.Tensor else add)(a, b)
            if dt == torch.bfloat16: r = to_b16(r)
            DONE[f.__name__, str(dt) + " gpu"] += 1; return r
    x = args[0] if args and isinstance(args[0], torch.Tensor) else None
    if x is None: return NotImplemented
    cp = f is A._to_copy.default and kw.get("device") in (None, dev) and set(kw) <= {"dtype", "device", "layout", "memory_format"}
    if cp and x.dtype == torch.float32 and kw.get("dtype") == torch.bfloat16: DONE["_to_copy", "fp32 to bf16 gpu"] += 1; return to_b16(x)
    if cp and x.dtype == torch.bfloat16 and kw.get("dtype") == torch.float32: DONE["_to_copy", "bf16 to fp32 gpu"] += 1; return widen(x)
    if cp and x.dtype == torch.int64 and kw.get("dtype") == torch.float32: DONE["_to_copy", "int64 to fp32 gpu"] += 1; return i64(x)
    if f is A.neg.default and x.dtype == torch.bfloat16 and not kw: DONE["neg", "bf16 gpu"] += 1; return unary("neg16", x, I16, torch.bfloat16)
    if f is A.argmax.default and x.dtype == torch.float32:
        dim = args[1] if len(args) > 1 else kw.get("dim"); keep = args[2] if len(args) > 2 else kw.get("keepdim", False)
        if x.numel() > 0 and (dim is None or dim in (-1, x.dim() - 1)) and x.dim() >= 1:
            row = x.reshape(-1) if dim is None else x; K = row.shape[-1]
            if 0 < K < 2 ** 31:
                o = argmax_rows(row.contiguous().view(I32).reshape(-1, K))
                o = o.reshape(()) if dim is None else o.reshape(x.shape[:-1])
                if keep and dim is not None: o = o.unsqueeze(-1)
                elif keep: o = o.reshape([1] * x.dim())
                DONE["argmax", "fp32 gpu"] += 1; return o
    if f is A.mean.dim and x.dtype == torch.float32 and kw.get("dtype") is None and x.dim() > 0 and x.shape[-1] > 0 and list(args[1]) in ([-1], [x.dim() - 1]):
        K = x.shape[-1]; keep = args[2] if len(args) > 2 else kw.get("keepdim", False)
        o = per_row("mean32", x.contiguous().view(I32).reshape(-1, K)).view(torch.float32)
        DONE["mean", "fp32 gpu"] += 1; return o.reshape(x.shape[:-1] + ((1,) if keep else ()))
    if f is A.rsqrt.default and x.dtype == torch.float32: DONE["rsqrt", "fp32 gpu"] += 1; return unary("rsqrt32", x, I32, torch.float32)
    if f is A.silu.default and x.dtype == torch.bfloat16 and not kw:
        o = unary("silu16", x, I16, torch.bfloat16)
        if bool((o.view(I16) == 0x7fc1).any()): raise RuntimeError("silu16 gave its flag 0x7fc1 (proved never to happen)")
        DONE["silu", "bf16 gpu"] += 1; return o
    if f in (A.sin.default, A.cos.default) and x.dtype == torch.float32 and not kw:
        k = "sin" if f is A.sin.default else "cos"; o = unary(k + "32", x, I32, torch.float32)
        if bool((o.view(I32) == 0x7fc00001).any()): raise RuntimeError(f"{k}32 gave its flag 0x7fc00001 (not decided; none on all 2^32 inputs)")
        DONE[k, "fp32 gpu"] += 1; return o
    if f is A.pow.Tensor_Scalar and x.dtype in FLOAT and args[1] == 2:
        r = mul(x.contiguous(), x.contiguous())
        if x.dtype == torch.bfloat16: r = to_b16(r)
        DONE["pow 2", str(x.dtype) + " gpu"] += 1; return r
    if f is A.scaled_dot_product_attention.default and all(isinstance(v, torch.Tensor) and v.dtype == torch.bfloat16 for v in args[:3]):
        import same; o = attention(*args, **kw); DONE["attention", "v" + same.ATTENTION + " gpu"] += 1; return o
    if f is A.bmm.default and all(v.dtype == torch.float32 for v in args[:2]):
        x, y = args[:2]; DONE["bmm", "fp32 gpu"] += 1; return torch.stack([mm(x[i], y[i].t().contiguous()) for i in range(x.shape[0])])
    return NotImplemented
