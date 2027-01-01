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
        d = os.path.abspath(os.environ["CSPEC_GENERATED32"]); a = os.path.join(d, {"neg": "neg16.c", "widen": "b16to32.c", "argmax": "argmax32.c"}[kind])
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
        try:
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
MODE = None
def start():
    global MODE
    if MODE is None and os.environ.get("CSPEC_GENERATED32"): MODE = Gen(); MODE.__enter__()
def report():
    print("GENERATED32 DONE " + " | ".join(f"{k[0]} {k[1]}: {v}" for k, v in sorted(DONE.items())), file=sys.stderr)
    print("GENERATED32 LEFT " + " | ".join(f"{k[0]} {k[1]}: {v}" for k, v in sorted(LEFT.items())), file=sys.stderr, flush=True)
