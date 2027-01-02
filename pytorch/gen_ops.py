"""CSPEC_GENERATED32=DIR (also neg of bf16, bf16 -> fp32 and argmax of fp32 by DIR/neg16.c, b16to32.c, argmax32.c; bf16 results: the fp32 result first, then rounded to bf16, the two steps PyTorch takes): the float operations PyTorch itself would round (mul, add, the change fp32 -> bf16, bmm) run on the CPU
through the C that Lean printed from One/G/Ops.lean (DIR/answer32_f32.c, DIR/answer32_b16.c), with the loops of gen32.c.
What stays with PyTorch here: moves (view, cat, broadcast, bf16 -> fp32, which is exact), and a Python number turned into a
tensor of the operation's type. Counts are kept in DONE and LEFT (by operation and types)."""
import collections, ctypes, hashlib, os, subprocess, sys, tempfile
import torch
from torch.utils._python_dispatch import TorchDispatchMode
HERE = os.path.dirname(os.path.abspath(__file__)); DONE = collections.Counter(); LEFT = collections.Counter(); _lib = {}
A = torch.ops.aten
def lib(out):
    if out not in _lib:
        d = os.path.abspath(os.environ["CSPEC_GENERATED32"]); a = os.path.join(d, f"answer32_{out}.c")
        so = os.path.join(os.environ.get("CSPEC_DIR") or tempfile.mkdtemp(prefix="gen32_"), f"libgen32_{out}.so")
        subprocess.run(["gcc", "-std=gnu11", "-O2", *([] if sys.platform == "darwin" else ["-fopenmp"]), "-shared", "-fPIC", f'-DANSWER="{a}"', "-DOUT=" + ("uint32_t" if out == "f32" else "uint16_t"),
                        "-o", so, os.path.join(HERE, "gen32.c")], check=True)
        _lib[out] = ctypes.CDLL(so)
        print(f"GENERATED32 answer32_{out}.c sha256 {hashlib.sha256(open(a, 'rb').read()).hexdigest()} | glue gen32.c sha256 {hashlib.sha256(open(os.path.join(HERE, 'gen32.c'), 'rb').read()).hexdigest()}", file=sys.stderr, flush=True)
    return _lib[out]
_mv = {}
def moves(kind):     # neg16.c, b16to32.c, argmax32.c printed from One/G/Moves.lean, each with the loop of gen_moves.c
    if kind not in _mv:
        d = os.path.abspath(os.environ["CSPEC_GENERATED32"]); a = os.path.join(d, {"neg": "neg16.c", "widen": "b16to32.c", "argmax": "argmax32.c", "mean": "mean32.c", "rsqrt": "rsqrt32.c", "i64": "i64to32.c", "silu": "silu16.c", "sin": "sin32.c", "cos": "cos32.c"}[kind])
        so = os.path.join(os.environ.get("CSPEC_DIR") or tempfile.mkdtemp(prefix="gen32_"), f"libgenmv_{kind}.so")
        subprocess.run(["gcc", "-std=gnu11", "-O2", *([] if sys.platform == "darwin" else ["-fopenmp"]), "-shared", "-fPIC", f'-DANSWER="{a}"', f"-DKIND_{kind.upper()}",
                        "-o", so, os.path.join(HERE, "gen_moves.c")], check=True)
        _mv[kind] = ctypes.CDLL(so)
        print(f"GENERATED32 {os.path.basename(a)} sha256 {hashlib.sha256(open(a, 'rb').read()).hexdigest()} | glue gen_moves.c sha256 {hashlib.sha256(open(os.path.join(HERE, 'gen_moves.c'), 'rb').read()).hexdigest()}", file=sys.stderr, flush=True)
    return _mv[kind]
P = lambda t: ctypes.c_void_p(t.data_ptr()); L = ctypes.c_long
def bits32(t):          # fp32 bits of a float tensor; bf16 -> fp32 is exact (a move)
    return t.to(torch.float32).contiguous().view(torch.int32)
def run(name, out_dtype, *xs):
    o = torch.empty(xs[0].shape, dtype=torch.int32 if out_dtype == torch.float32 else torch.int16)
    f = getattr(lib("f32" if out_dtype == torch.float32 else "b16"), name); f(*[P(x) for x in xs], P(o), L(o.numel()))
    return o.view(out_dtype)
FLOAT = (torch.float32, torch.bfloat16)
def tens(v, dt): return v if isinstance(v, torch.Tensor) else torch.tensor(v, dtype=dt)   # a Python number: PyTorch makes it a tensor of the type
class Gen(TorchDispatchMode):
    def __torch_dispatch__(s, f, types, args=(), kw=None):
        kw = kw or {}
        if _soft_orig is None: _patch_same()
        try:
            if _gpu() and (EMU_ALL or any(isinstance(v, torch.Tensor) and v.device.type != "cpu" for v in args)):   # on a GPU: the printed CUDA/HIP of gen_gpu.py
                import gen_gpu; r = gen_gpu.dispatch(f, args, kw, DONE)
                if r is not NotImplemented: return r
            if f in (A.mul.Tensor, A.add.Tensor) and not (f is A.add.Tensor and kw.get("alpha", 1) != 1):
                x, y = args[:2]
                if all(not isinstance(v, torch.Tensor) or v.device.type == "cpu" for v in (x, y)):
                    dt = torch.result_type(x, y)
                    if dt in FLOAT:
                        a, b = torch.broadcast_tensors(tens(x, dt), tens(y, dt))
                        r = run("g_mul" if f is A.mul.Tensor else "g_add", torch.float32, bits32(a), bits32(b))
                        if dt == torch.bfloat16: r = run("g_one", torch.bfloat16, r.view(torch.int32))   # as PyTorch: in fp32, then to bf16
                        DONE[f.__name__, str(dt)] += 1; return r
            if f is A._to_copy.default and isinstance(args[0], torch.Tensor) and args[0].device.type == "cpu" and args[0].dtype == torch.float32 \
                    and kw.get("dtype") == torch.bfloat16 and kw.get("device") in (None, torch.device("cpu")) and set(kw) <= {"dtype", "device", "layout", "memory_format"}:
                r = run("g_one", torch.bfloat16, bits32(args[0])).reshape(args[0].shape); DONE["_to_copy", "fp32 to bf16"] += 1; return r
            if f is A.neg.default and isinstance(args[0], torch.Tensor) and args[0].device.type == "cpu" and args[0].dtype == torch.bfloat16 and not kw:
                x = args[0].contiguous().view(torch.int16); o = torch.empty_like(x); moves("neg").g_neg(P(x), P(o), L(x.numel()))
                DONE["neg", "bf16"] += 1; return o.view(torch.bfloat16)
            if f is A._to_copy.default and isinstance(args[0], torch.Tensor) and args[0].device.type == "cpu" and args[0].dtype == torch.bfloat16 \
                    and kw.get("dtype") == torch.float32 and kw.get("device") in (None, torch.device("cpu")) and set(kw) <= {"dtype", "device", "layout", "memory_format"}:
                x = args[0].contiguous().view(torch.int16); o = torch.empty(x.shape, dtype=torch.int32); moves("widen").g_widen(P(x), P(o), L(x.numel()))
                DONE["_to_copy", "bf16 to fp32"] += 1; return o.view(torch.float32)
            if f is A._to_copy.default and isinstance(args[0], torch.Tensor) and args[0].device.type == "cpu" and args[0].dtype == torch.int64 \
                    and kw.get("dtype") == torch.float32 and kw.get("device") in (None, torch.device("cpu")) and set(kw) <= {"dtype", "device", "layout", "memory_format"}:
                assert sys.byteorder == "little"       # the low 32 bits of each int64 come first
                w = args[0].contiguous().reshape(-1).view(torch.int32).reshape(-1, 2); lo = w[:, 0].contiguous(); hi = w[:, 1].contiguous()
                o = torch.empty(lo.shape, dtype=torch.int32); moves("i64").g_i64(P(lo), P(hi), P(o), L(lo.numel()))
                DONE["_to_copy", "int64 to fp32"] += 1; return o.view(torch.float32).reshape(args[0].shape)
            if f is A.argmax.default and isinstance(args[0], torch.Tensor) and args[0].device.type == "cpu" and args[0].dtype == torch.float32:
                x = args[0]; dim = args[1] if len(args) > 1 else kw.get("dim"); keep = args[2] if len(args) > 2 else kw.get("keepdim", False)
                if x.numel() > 0 and (dim is None or dim in (-1, x.dim() - 1)) and x.dim() >= 1:
                    row = x.reshape(-1) if dim is None else x; K = row.shape[-1]
                    if 0 < K < 2 ** 32:
                        xs = row.contiguous().view(torch.int32).reshape(-1, K); o = torch.empty(xs.shape[0], dtype=torch.int64)
                        moves("argmax").g_argmax(P(xs), P(o), L(xs.shape[0]), L(K))
                        o = o.reshape(()) if dim is None else o.reshape(x.shape[:-1])
                        if keep and dim is not None: o = o.unsqueeze(-1)
                        elif keep: o = o.reshape([1] * x.dim())
                        DONE["argmax", "fp32"] += 1; return o
            if f is A.mean.dim and isinstance(args[0], torch.Tensor) and args[0].device.type == "cpu" and args[0].dtype == torch.float32 and kw.get("dtype") is None \
                    and args[0].dim() > 0 and args[0].shape[-1] > 0 and list(args[1]) in ([-1], [args[0].dim() - 1]):
                x = args[0].contiguous(); K = x.shape[-1]; rows = x.numel() // K; o = torch.empty(rows, dtype=torch.int32); xb = x.view(torch.int32)
                moves("mean").g_mean(P(xb), P(o), L(rows), L(K)); keep = (args[2] if len(args) > 2 else kw.get("keepdim", False))
                DONE["mean", "fp32"] += 1; return o.view(torch.float32).reshape(x.shape[:-1] + ((1,) if keep else ()))
            if f is A.rsqrt.default and args[0].device.type == "cpu" and args[0].dtype == torch.float32:
                x = args[0].contiguous(); o = torch.empty(x.shape, dtype=torch.int32); xb = x.view(torch.int32)
                moves("rsqrt").g_rsqrt(P(xb), P(o), L(x.numel())); DONE["rsqrt", "fp32"] += 1; return o.view(torch.float32)
            if f is A.silu.default and isinstance(args[0], torch.Tensor) and args[0].device.type == "cpu" and args[0].dtype == torch.bfloat16 and not kw:
                x = args[0].contiguous().view(torch.int16); o = torch.empty_like(x); moves("silu").g_silu(P(x), P(o), L(x.numel()))   # silu16.c from One/G/SiluProg.lean
                if bool((o == 0x7fc1).any()): raise RuntimeError("silu16.c gave its flag 0x7fc1 (proved never to happen)")
                DONE["silu", "bf16"] += 1; return o.view(torch.bfloat16)
            if f in (A.sin.default, A.cos.default) and isinstance(args[0], torch.Tensor) and args[0].device.type == "cpu" and args[0].dtype == torch.float32 and not kw:
                k = "sin" if f is A.sin.default else "cos"   # sin32.c / cos32.c from One/G/TrigProg.lean
                x = args[0].contiguous().view(torch.int32); o = torch.empty_like(x); getattr(moves(k), "g_" + k)(P(x), P(o), L(x.numel()))
                if bool((o == 0x7fc00001).any()): raise RuntimeError(f"{k}32.c gave its flag 0x7fc00001 (not decided; none on all 2^32 inputs)")
                DONE[k, "fp32"] += 1; return o.view(torch.float32)
            if f is A.pow.Tensor_Scalar and isinstance(args[0], torch.Tensor) and args[0].device.type == "cpu" and args[0].dtype in FLOAT and args[1] == 2:
                x = args[0].contiguous(); r = run("g_mul", torch.float32, bits32(x), bits32(x))     # x * x, one product rounded once (same.square)
                if x.dtype == torch.bfloat16: r = run("g_one", torch.bfloat16, r.view(torch.int32))
                DONE["pow 2", str(x.dtype)] += 1; return r.reshape(x.shape)
            if f is A.scaled_dot_product_attention.default and all(isinstance(v, torch.Tensor) and v.device.type == "cpu" and v.dtype == torch.bfloat16 for v in args[:3]):
                return gen_attention(*args, **kw)
            if f is A.bmm.default and all(v.device.type == "cpu" and v.dtype == torch.float32 for v in args[:2]):
                x, y = args[:2]; B, M, K = x.shape; N = y.shape[2]; o = torch.empty(B, M, N, dtype=torch.int32)
                for i in range(B):
                    xi, yi = bits32(x[i]), bits32(y[i].t()); lib("f32").g_dot(P(xi), P(yi), P(o[i]), L(M), L(N), L(K))   # held while the C runs
                DONE["bmm", "fp32"] += 1; return o.view(torch.float32)
        except Exception as e:
            print(f"GEN32 FELL BACK {f}: {e!r}", file=sys.stderr); raise
        if f not in (A.view.default, A._unsafe_view.default, A.slice.Tensor, A.transpose.int, A.cat.default, A.unsqueeze.default, A.expand.default, A.clone.default, A.t.default):
            LEFT[f.__name__, ",".join(str(v.dtype).replace("torch.", "") for v in args if isinstance(v, torch.Tensor))] += 1
        return f(*args, **kw)
EMU_ALL = os.environ.get("GEN32_GPU_EMU_ALL") == "1"     # test without a card: CPU tensors too go to gen_gpu.py, its .cu files emulated by g++
def _gpu():               # the printed GPU files are there (DIR/gpu, or CSPEC_GENERATED32GPU): tensors on a GPU go to gen_gpu.py
    d = os.environ.get("CSPEC_GENERATED32GPU") or os.path.join(os.path.abspath(os.environ["CSPEC_GENERATED32"]), "gpu")
    return os.path.isdir(d)
MODE = None
def start():
    global MODE
    if MODE is None and os.environ.get("CSPEC_GENERATED32"): MODE = Gen(); MODE.__enter__()
def report():
    print("GENERATED32 DONE " + " | ".join(f"{k[0]} {k[1]}: {v}" for k, v in sorted(DONE.items())), file=sys.stderr)
    print("GENERATED32 LEFT " + " | ".join(f"{k[0]} {k[1]}: {v}" for k, v in sorted(LEFT.items())), file=sys.stderr, flush=True)

# softmax (same.softmax16, fp32 rows to bf16) from printed code only: argmax32.c, answer32_f32.c, exp32.c, and soft_thi.c,
# soft_tlo.c, soft_w.c printed from One/G/SoftProg.lean, with the loops of gen_moves.c. A flag from exp32.c (0x7fc00001, not
# decided) or from soft_w.c (0xffff, e or t outside its range) stops with an error; there is no other way taken in silence.
SOFT = {"sub": "answer32_f32.c", "exp": "exp32.c", "softthi": "soft_thi.c", "softtlo": "soft_tlo.c", "softw": "soft_w.c"}
def smoves(kind):
    if kind not in _mv:
        d = os.path.abspath(os.environ["CSPEC_GENERATED32"]); a = os.path.join(d, SOFT[kind])
        so = os.path.join(os.environ.get("CSPEC_DIR") or tempfile.mkdtemp(prefix="gen32_"), f"libgenmv_{kind}.so")
        subprocess.run(["gcc", "-std=gnu11", "-O2", *([] if sys.platform == "darwin" else ["-fopenmp"]), "-shared", "-fPIC", f'-DANSWER="{a}"', f"-DKIND_{kind.upper()}",
                        "-o", so, os.path.join(HERE, "gen_moves.c")], check=True)
        _mv[kind] = ctypes.CDLL(so)
        print(f"GENERATED32 {os.path.basename(a)} sha256 {hashlib.sha256(open(a, 'rb').read()).hexdigest()} | glue gen_moves.c sha256 {hashlib.sha256(open(os.path.join(HERE, 'gen_moves.c'), 'rb').read()).hexdigest()}", file=sys.stderr, flush=True)
    return _mv[kind]
_soft_orig = None
def gen_softmax16(s):      # last dimension, fp32 in, bf16 out, as same.softmax16
    if (s.device.type != "cpu" or EMU_ALL) and _gpu():
        import gen_gpu; DONE["softmax", "fp32 to bf16 gpu"] += 1; return gen_gpu.softmax16(s)
    if s.device.type != "cpu":
        LEFT["softmax", "not on the CPU"] += 1; return _soft_orig(s)
    K = s.shape[-1]
    if s.dtype != torch.float32 or not 0 < K <= 2 ** 20: raise NotImplementedError(f"generated softmax: fp32 rows of 1 to 2^20 numbers, not {s.dtype} {K}")
    xs = s.contiguous().view(torch.int32).reshape(-1, K); rows = xs.shape[0]
    idx = torch.empty(rows, dtype=torch.int64); moves("argmax").g_argmax(P(xs), P(idx), L(rows), L(K))
    d = torch.empty_like(xs); smoves("sub").g_sub(P(xs), P(idx), P(d), L(rows), L(K))
    e = torch.empty_like(xs); smoves("exp").g_exp(P(d), P(e), L(rows * K))
    if bool((e == 0x7fc00001).any()): raise RuntimeError("generated softmax: exp32.c gave its flag 0x7fc00001 (not decided)")
    thi = torch.empty(rows, dtype=torch.int32); tlo = torch.empty(rows, dtype=torch.int32)
    smoves("softthi").g_softt(P(e), P(thi), L(rows), L(K)); smoves("softtlo").g_softt(P(e), P(tlo), L(rows), L(K))
    m = xs.gather(1, idx.view(rows, 1)).reshape(rows).contiguous()
    w = torch.empty(xs.shape, dtype=torch.int16); smoves("softw").g_softw(P(e), P(thi), P(tlo), P(m), P(w), L(rows), L(K))
    if bool((w == -1).any()): raise RuntimeError("generated softmax: soft_w.c gave its flag 0xffff (e or t outside the range)")
    DONE["softmax", "fp32 to bf16"] += 1
    return w.view(torch.bfloat16).reshape(s.shape)
def _patch_same():         # same.attention calls softmax16 by its name in the module: from here on it is gen_softmax16
    global _soft_orig
    m = sys.modules.get("same")
    if m is not None and _soft_orig is None: _soft_orig = m.softmax16; m.softmax16 = gen_softmax16

# attention (same.attention, versions 1 and 2) with every rounding by printed code: q.k by answer.c (version 1, bf16) or by
# answer32_f32.c on the widened numbers (version 2, the exact sum rounded once to fp32), widening by b16to32.c, the scale by the
# printed fp32 mul (the Python number made fp32 by PyTorch, as PyTorch does), a float mask by the printed fp32 add, softmax by
# gen_softmax16, x V by answer.c. What stays PyTorch: copies, repeat_interleave, the causal mask (a choice of -inf, no rounding).
def _widen(x):
    x = x.contiguous().view(torch.int16); o = torch.empty(x.shape, dtype=torch.int32); moves("widen").g_widen(P(x), P(o), L(x.numel())); return o.view(torch.float32)
def gen_attention(q, k, v, attn_mask=None, dropout_p=0.0, is_causal=False, *, scale=None, enable_gqa=False):
    import math, same
    if dropout_p: raise NotImplementedError("generated attention: no dropout")
    if enable_gqa and k.shape[-3] != q.shape[-3]: n = q.shape[-3] // k.shape[-3]; assert n * k.shape[-3] == q.shape[-3]; k, v = k.repeat_interleave(n, -3), v.repeat_interleave(n, -3)
    Lq, D = q.shape[-2:]; Lk = k.shape[-2]; B = q.shape[:-2]; scale = 1 / math.sqrt(D) if scale is None else scale
    q, k, v = [t.contiguous().reshape(-1, *t.shape[-2:]) for t in (q, k, v)]
    if same.ATTENTION == "1": s = _widen(same.many(q, k))
    elif same.ATTENTION == "2":
        H = q.shape[0]; o = torch.empty(H, Lq, Lk, dtype=torch.int32)
        for i in range(H):
            xi, yi = bits32(_widen(q[i])), bits32(_widen(k[i])); lib("f32").g_dot(P(xi), P(yi), P(o[i]), L(Lq), L(Lk), L(D))
        s = o.view(torch.float32)
    else: raise NotImplementedError("generated attention: versions 1 and 2")
    a, b = torch.broadcast_tensors(s, tens(scale, torch.float32)); s = run("g_mul", torch.float32, bits32(a), bits32(b)).reshape(s.shape)
    m = None
    if is_causal: m = torch.ones(Lq, Lk, dtype=torch.bool).tril()
    elif attn_mask is not None: m = attn_mask.expand(*B, Lq, Lk).reshape(-1, Lq, Lk)
    if m is not None:
        if m.dtype == torch.bool: s = s.masked_fill(~m, -math.inf)
        else:
            mf = m if m.dtype == torch.float32 else _widen(m) if m.dtype == torch.bfloat16 else None
            if mf is None: raise NotImplementedError(f"generated attention: mask of {m.dtype}")
            a, b = torch.broadcast_tensors(s, mf); s = run("g_add", torch.float32, bits32(a), bits32(b)).reshape(s.shape)
    w = gen_softmax16(s.contiguous())
    o = same.many(w, v.transpose(1, 2).contiguous()).view(*B, Lq, v.shape[-1])
    DONE["attention", "v" + same.ATTENTION] += 1
    return o
