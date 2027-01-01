"""The unchanged model on the CPU with every floating-point operation done in 32-bit whole numbers (whole.py), compared with the record, operation by operation.
Operations that only move numbers work on the whole-number view of the bits, so they cannot change one. An operation that is in neither list stops the run.
usage: int_model.py MODEL_FOLDER RECORD.json 1|2 [SPOIL]     1|2: attention version; SPOIL: the last bit of one number of the SPOIL-th reciprocal root is changed, and this must be found
WRITE=1 in the environment: the unchanged generate() then writes on, up to 32 words; the scores of every step and the words are compared with the record too"""
import collections, hashlib, json, math, os, sys, threading, time, traceback
sys.path.append(os.environ["JAXSITE"]); os.environ.setdefault("JAX_PLATFORMS", "cpu"); K = int(os.environ.get("TEXT", 0))
import jax, jax.numpy as jnp, numpy as np, torch, whole, cspec
from transformers import AutoModelForCausalLM, AutoTokenizer
from torch.utils._python_dispatch import TorchDispatchMode
_, name, record, att = sys.argv[:4]; SPOIL = int(sys.argv[4]) if len(sys.argv) > 4 else -1; T0 = time.time(); lib = cspec.install(); same = sys.modules["same"]
R = json.load(open(record)); want = [tuple(o) for o in R["ops"] if o[0] == "model made" or o[0].startswith(f"prompt {K}:")]
BF, FP = torch.bfloat16, torch.float32; IV = {BF: torch.int16, FP: torch.int32}; COUNT = collections.Counter(); NUMBERS = collections.Counter()
def J(t):      # torch -> bits as int32 (bf16: 0..65535)
    a = t.detach().contiguous().view(IV[t.dtype]).numpy(); return jnp.asarray(a.astype(np.int32) & 65535 if t.dtype == BF else a)
def T(a, shape, dt): a = np.asarray(a).astype(np.uint32); a = a.astype(np.uint16).view(np.int16) if dt == BF else a.view(np.int32); return torch.from_numpy(np.ascontiguousarray(a).copy()).view(dt).reshape(shape)
num = lambda v: jnp.int32(np.float32(v).view(np.int32)); w32 = lambda t: whole.to32(J(t)) if t.dtype == BF else J(t)      # bf16 -> fp32: only a shift
def operand(t): return num(float(t)) if not isinstance(t, torch.Tensor) or (t.dim() == 0 and t.dtype == torch.float64) else w32(t)
# One size for many lengths: every kernel call is filled up to a power of two and the result cut back, so the chip translates few programs. Filled with 0, in softmax with -infinity (masked). PADDING=0: off; PADDING=bad: masked with 0 instead, must be noticed.
PADDING = os.environ.get("PADDING", "1"); SKIP = set(os.environ.get("INT_SKIP", "").split(",")) - {""}; CPU0 = jax.local_devices(backend="cpu")[0]; COMP = [0.0, 0]; TIMES = {}; NOW = [None, 0.0]; LIMIT = float(os.environ.get("INT_LIMIT", 300))
def heard(e, s, **k):
    if "/compile/" in e: COMP[0] += s; COMP[1] += "backend_compile" in e
jax.monitoring.register_event_duration_secs_listener(heard)
size = lambda n, least: n if PADDING == "0" else max(least, 1 << (int(n) - 1).bit_length())
rows = lambda n: 1 if n == 1 else size(n, 64)      # one row stays one row: a new word costs one row, not 64
def fill(a, to, v=0): a = np.asarray(a); b = np.full(to, v, np.int32); b[tuple(slice(0, n) for n in a.shape)] = a; return b
def kernel(name, f, *a):      # on the chip; an operation that took too long there is done by the same whole numbers on the CPU, and this is counted
    c, t = list(COMP), time.time(); NOW[:] = [name, t]
    with jax.default_device(CPU0 if name in SKIP else jax.devices()[0]): r = np.asarray(f(*[jnp.asarray(x) for x in a]))
    NOW[0] = None; d = TIMES.setdefault(name, [0, 0, 0.0, 0.0]); d[0] += 1; d[1] += COMP[1] - c[1]; d[2] += COMP[0] - c[0]; d[3] += time.time() - t - (COMP[0] - c[0]); return r
def watch():      # one operation longer than the limit: say which, and stop (translation cannot be interrupted from inside)
    while True:
        time.sleep(2); n, t = NOW
        if n and time.time() - t > LIMIT: print(f"TOO LONG {n}", flush=True); os._exit(9)
threading.Thread(target=watch, daemon=True).start()
FLAT = lambda name, f: lambda *a: kernel(name, f, *[fill(np.ravel(x), size(np.size(x), 4096)) for x in a])[:np.size(a[0])]
mul32, add32, to16, rsqrt32, cos32, sin32 = [FLAT(n, getattr(whole, n)) for n in ("mul32", "add32", "to16", "rsqrt32", "cos32", "sin32")]
def dot(x, w, *k): M, K_, N = *x.shape, len(w); m, q, n = rows(M), size(K_, 64), size(N, 64); return kernel("dot", lambda a, b: whole.dot(a, b, *k), fill(x, (m, q)), fill(w, (n, q)))[:M, :N]
def softmax(s): M, n = s.shape; return kernel("softmax", whole.softmax, fill(np.concatenate([s, np.full((M, size(n, 64) - n), 0 if PADDING == "bad" else -8388608, np.int32)], 1), (rows(M), size(n, 64)), -8388608))[:M, :n]
def mean32(x): M, n = x.shape; return kernel("mean32", whole.mean32, fill(x, (rows(M), n)))[:M]
def two(f, a, b):
    ts = [t for t in (a, b) if isinstance(t, torch.Tensor) and t.dtype in IV]; dt = FP if any(t.dtype == FP for t in ts if t.dim()) else BF; x, y = np.broadcast_arrays(np.asarray(operand(a)), np.asarray(operand(b))); s = x.shape; r = f(x.reshape(-1), y.reshape(-1)); return T(to16(r) if dt == BF else r, s, dt)
def two_bits(f, a, b): a, b = np.broadcast_arrays(np.asarray(a), np.asarray(b)); return f(a.reshape(-1), b.reshape(-1)).reshape(a.shape)
def linear(x, w):      # rows of the weight in parts, so that the digits fit into memory
    X = J(x.reshape(-1, x.shape[-1])); return T(np.concatenate([np.asarray(dot(X, J(w[i:i + 16384]))) for i in range(0, len(w), 16384)], 1), (*x.shape[:-1], len(w)), BF)
def attention(q, k, v, attn_mask=None, dropout_p=0.0, is_causal=False, *, scale=None, enable_gqa=False):
    assert not dropout_p and q.dtype == BF
    if enable_gqa and k.shape[-3] != q.shape[-3]: n = q.shape[-3] // k.shape[-3]; k, v = [t.view(torch.int16).repeat_interleave(n, -3).view(BF) for t in (k, v)]
    Lq, D = q.shape[-2:]; Lk = k.shape[-2]; B = q.shape[:-2]; scale = 1 / math.sqrt(D) if scale is None else scale; q, k, v = [J(t).reshape(-1, *t.shape[-2:]) for t in (q, k, v)]; o = []
    for h in range(len(q)):
        s = dot(q[h], k[h], 16, 16, 32) if att == "2" else np.asarray(whole.to32(jnp.asarray(dot(q[h], k[h])))); s = two_bits(mul32, s, num(scale))
        if is_causal: s = np.where(np.tril(np.ones((Lq, Lk), bool)), s, -8388608).astype(np.int32)
        elif attn_mask is not None:
            m = attn_mask.expand(*B, Lq, Lk).reshape(-1, Lq, Lk)[h]; s = np.where(m.numpy(), s, -8388608).astype(np.int32) if m.dtype == torch.bool else two_bits(add32, s, w32(m))
        o.append(dot(softmax(s), v[h].T))
    return T(np.stack(o), (*B, Lq, v.shape[-1]), BF)
silu = jnp.asarray(np.frombuffer(open(os.path.dirname(os.path.abspath(same.__file__)) + "/tables/silu.bf16", "rb").read(), np.uint16).astype(np.int32))
one = lambda f: lambda x: T(f(J(x).reshape(-1)), x.shape, x.dtype)
def neg(x): i = IV[x.dtype]; return (x.view(i) ^ torch.iinfo(i).min).view(x.dtype)
def mean(x, dim, keepdim=False, dtype=None): assert x.dtype == FP and [d % x.dim() for d in dim] == [x.dim() - 1]; return T(mean32(np.asarray(J(x.contiguous())).reshape(-1, x.shape[-1])), x.shape[:-1] + ((1,) if keepdim else ()), FP)
def square(x, y): assert y == 2; return two(mul32, x, x)
def bmm(a, b): assert a.shape[-1] == 1 and a.dtype == b.dtype == FP; return two(mul32, a, b)      # one product per output, no sum
def small(n): n = np.asarray(n); assert (0 <= n).all() and (n < 1 << 24).all(); m = jnp.asarray(n.astype(np.int32)); z = jax.lax.clz(jnp.maximum(m, 1)) - 8; return jnp.where(m == 0, 0, ((150 - z) << 23) | ((m << z) & 0x7fffff))      # exact
def argmax(x, dim=None, keepdim=False):      # the order of floating-point numbers read off their bits; the first of equal ones
    b = x.view(IV[x.dtype]).to(torch.int64); m = torch.iinfo(IV[x.dtype]).max; assert dim in (-1, x.dim() - 1) and not (((b & m) > (0x7f800000 if x.dtype == FP else 0x7f80)).any()); k = torch.where(b < 0, -(b & m), b); return (k == k.amax(-1, keepdim=True)).to(torch.int8).argmax(-1, keepdim=keepdim)
def to(x, **k):
    d = k.get("dtype") or x.dtype
    if x.dtype == d: return x.view(IV[d]).clone().view(d)
    if x.dtype == BF and d == FP: return T(whole.to32(J(x)), x.shape, FP)
    if x.dtype == FP and d == BF: return T(to16(np.asarray(J(x))), x.shape, BF)
    if not x.is_floating_point() and d == FP: return T(small(x.numpy()), x.shape, FP)
    raise RuntimeError(f"GATE: conversion {x.dtype} to {d}")
OPS = {"mul.Tensor": lambda a, b: two(mul32, a, b), "add.Tensor": lambda a, b: two(add32, a, b), "linear.default": lambda x, w, b=None: linear(x, w), "scaled_dot_product_attention.default": attention, "pow.Tensor_Scalar": square, "mean.dim": mean,
       "rsqrt.default": one(rsqrt32), "cos.default": one(cos32), "sin.default": one(sin32), "silu.default": one(lambda x: silu[x]), "bmm.default": bmm, "neg.default": neg, "_to_copy.default": to, "argmax.default": argmax}
from moves import MOVES      # names, reasons and test: moves.py, test_allowed.py
def swap(x, f): return f(x) if isinstance(x, torch.Tensor) and x.is_floating_point() else [swap(y, f) for y in x] if isinstance(x, (list, tuple)) else x
def floats(x): return [x] if isinstance(x, torch.Tensor) and x.is_floating_point() else [z for y in x for z in floats(y)] if isinstance(x, (list, tuple)) else []
HASHING = [False]      # the recorder reads the bits for its hash: this is no part of the model
class Ints(TorchDispatchMode):
    def __torch_dispatch__(s, f, types, args=(), kw=None):
        if HASHING[0]:      # only what is needed to read the bits; any other operation stops here too
            n = str(f)[5:]; F = floats(args); r = lambda: f(*args, **(kw or {}))
            if n == "view.dtype" and args[1] == torch.uint8: return r()
            if not F or n in MOVES and all(t.dtype == F[0].dtype for t in F) and (kw or {}).get("dtype") in (None, F[0].dtype):
                q = r(); assert not floats([q]) or F and q.dtype == F[0].dtype, f"GATE: {n} makes other numbers"; return q
            raise RuntimeError(f"GATE: not a reading of bits, while hashing: {n}")
        kw = kw or {}; n = str(f)[5:]; F = floats(args) + floats(list(kw.values())); to_float = n == "_to_copy.default" and kw.get("dtype") in IV
        if not F and not to_float: r = f(*args, **kw); assert not floats([r]) or n.startswith("empty"), f"makes floating-point numbers: {n}"; return r
        COUNT[n] += 1; NUMBERS[n] += 0
        if n in OPS:
            try: r = OPS[n](*args, **kw)
            except TypeError as e: traceback.print_exc(); raise RuntimeError(f"in {n}: {e}")      # transformers catches a TypeError and calls the model again
            if n == "rsqrt.default" and COUNT[n] == SPOIL: r = r.contiguous(); r.view(torch.int32).reshape(-1)[-1] ^= 1
            NUMBERS[n] += r.numel(); return r
        if n in MOVES: d = {t.dtype for t in F}; assert len(d) == 1 and d <= set(IV), (n, d); d = d.pop(); return f(*swap(args, lambda t: t.view(IV[d])), **kw).view(d)
        raise RuntimeError(f"GATE: neither whole numbers nor a move: {n} {[str(t.dtype) for t in F]}")
class Stop(Exception): pass
H = lambda t: hashlib.sha256(t.detach().contiguous().reshape(-1).view(torch.uint8).numpy().tobytes()).hexdigest()[:16]
tok = AutoTokenizer.from_pretrained(name); model = AutoModelForCausalLM.from_pretrained(name, dtype=BF).eval(); where = ["outside"]; ops = []
for n, m in model.named_modules():
    if n.count(".") == 2 or n in ("model.embed_tokens", "model.norm", "model.rotary_emb", "lm_head"): m.register_forward_pre_hook(lambda m, i, n=n: where.append(n)); m.register_forward_hook(lambda m, i, o: where.pop() and None)
class Rec(TorchDispatchMode):
    def __torch_dispatch__(s, f, types, args=(), kw=None):
        r = f(*args, **(kw or {})); n = str(f)[5:]; q = r[0] if isinstance(r, (tuple, list)) and len(r) else r
        if isinstance(q, torch.Tensor) and q.is_floating_point() and not any(w in n for w in ("empty", "_to_copy")):
            HASHING[0] = True; h = H(q); HASHING[0] = False; ops.append((f"prompt {K}: {where[-1]}", n, h)); i = len(ops) - 1
            if i >= len(want) or ops[i] != want[i]: raise Stop(i)
            if i % 200 == 0: print(f"  {i} operations the same, {time.time() - T0:.0f} s", flush=True)
        return r
def gate():      # each of these must be stopped, inside and outside the reading of bits
    a = torch.tensor([1.5, 2.5]); b = a.bfloat16(); tries = {"a - b": lambda: a - a, "a / b": lambda: a / a, "a < b": lambda: a < a, "sum": lambda: a.sum(), "matmul": lambda: a[None] @ a[:, None], "fp32 to fp64": lambda: a.double(), "exp": lambda: a.exp(), "maximum": lambda: torch.maximum(a, a), "in place": lambda: a.add_(a)}
    inside = dict(tries, **{"a + b": lambda: a + a, "a * b": lambda: a * a, "fp32 to bf16": lambda: a.bfloat16(), "bf16 to fp32": lambda: b.float()}); stopped = 0
    for h, T in ((False, tries), (True, inside)):
        for k, g in T.items():
            HASHING[0] = h
            try:
                with Ints(): g()
                print(f"GATE let through ({'while hashing' if h else 'in the model'}): {k}")
            except RuntimeError as e: assert "GATE" in str(e), e; stopped += 1
            finally: HASHING[0] = False
    with Ints(): s = a + a
    assert COUNT.pop("add.Tensor") == 1 and s.tolist() == [3.0, 5.0]; COUNT.clear(); NUMBERS.clear(); print(f"GATE stopped {stopped} / expected {len(tries) + len(inside)}; an addition in the model goes to the whole-number addition"); assert stopped == len(tries) + len(inside)
gate()
ops.append(("model made", "inv_freq", H(model.model.rotary_emb.inv_freq))); assert ops[0] == want[0], "inv_freq"
import ast; b = open(os.path.join(os.path.dirname(os.path.abspath(same.__file__)), "bits.py")).read(); P = ast.literal_eval(b[b.index("\nP = [") + 5:b.index("]", b.index("\nP = [")) + 1]); assert len(P) == 8
before = (json.dumps(cspec.C), json.dumps({str(k): v for k, v in same.DONE.items()})); first = None
x = tok.apply_chat_template([{"role": "user", "content": P[K]}], add_generation_prompt=True, enable_thinking=False, return_tensors="pt", return_dict=True)["input_ids"]
with torch.no_grad():
    try:
        with Ints(), Rec(): z = model(x).logits
        print("next word:", repr(tok.decode(int(z[0, -1].float().argmax()))))
    except Stop as e: first = int(e.args[0])
WRITE = os.environ.get("WRITE") == "1"; written = True
if WRITE and first is None:
    at = sum(len(q) for q in R["texts"][:K]); wt = R["texts"][K]; ws = R["steps"][at:at + len(wt)]; steps = []; t1 = time.time()
    def step(m, i, o):
        HASHING[0] = True; steps.append(H(o)); HASHING[0] = False
        print(f"  step {len(steps)}: {'the same scores' if len(steps) <= len(ws) and steps[-1] == ws[len(steps) - 1] else 'OTHER SCORES'}, {time.time() - t1:.0f} s", flush=True)
    h = model.lm_head.register_forward_hook(step)
    with torch.no_grad(), Ints(): g = model.generate(x, attention_mask=torch.ones_like(x), max_new_tokens=32, do_sample=False)
    h.remove(); own = g[0, x.shape[1]:].tolist(); same_all = lambda s, w: len(s) == len(ws) > 0 and s == ws and w == wt; written = same_all(steps, own)
    assert not same_all(steps[:-1] + ["0" * 16], own) and not same_all(steps, own[:-1] + [-1]) and not same_all([], []), "the comparison does not notice a change"
    print(f"WRITTEN {len(own)} words, {time.time() - t1:.0f} s: {tok.decode(own)!r}"); print(f"INT_WRITE {jax.devices()[0].device_kind}{' EXCEPT ' + ','.join(sorted(SKIP)) if SKIP else ''} | {os.path.basename(record)} | text {K} | attention {att}: {'SAME' if written else 'DIFFERENT'} | steps with the same scores {sum(a == b for a, b in zip(steps, ws))} of {len(ws)} | words the same {sum(a == b for a, b in zip(own, wt))} of {len(wt)}")
after = (json.dumps(cspec.C), json.dumps({str(k): v for k, v in same.DONE.items()})); good = len(ops) - (first is not None); clean = before == after
print("TIME | kernel | calls | programs translated | translating s | computing s | where")
for n, (c, p, a, b) in sorted(TIMES.items(), key=lambda v: -v[1][2] - v[1][3]): print(f"TIME | {n} | {c} | {p} | {a:.1f} | {b:.1f} | {'CPU, too long on the chip' if n in SKIP else jax.devices()[0].device_kind}")
print(f"TIME | all | {sum(v[0] for v in TIMES.values())} | {sum(v[1] for v in TIMES.values())} | {sum(v[2] for v in TIMES.values()):.1f} | {sum(v[3] for v in TIMES.values()):.1f} | padding {PADDING}")
print("whole-number operations:", ", ".join(f"{n} {COUNT[n]} ({NUMBERS[n]:,} numbers)" for n in OPS if COUNT[n])); print("moves, on whole-number views:", ", ".join(f"{n} {COUNT[n]}" for n in sorted(MOVES) if COUNT[n])); print("our C kernels used during the pass:", "none" if clean else "SOME")
print(f"INT_MODEL {jax.devices()[0].device_kind}{' EXCEPT ' + ','.join(sorted(SKIP)) if SKIP else ''} | {os.path.basename(record)} | text {K} | attention {att}: " + (f"SAME {good:,} of {len(want):,}" if first is None and good == len(want) == 1848 and clean else f"DIFFERENT, first at operation {first} {ops[-1][:2]}, {good:,} of {len(want):,} the same") + f" | {time.time() - T0:.0f} s")
sys.exit((first is None) if SPOIL >= 0 else not (written and first is None and good == len(want) == 1848 and clean))
