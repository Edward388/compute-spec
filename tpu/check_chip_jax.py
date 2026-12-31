"""Which arithmetic does this chip do exactly? First look at a TPU (also runs on a CPU or GPU through JAX). No model, no key, no upload.
Every question has an answer worked out beforehand in whole numbers or fractions in Python (machine_bits.txt, and the integer questions below); no tolerance.
A line can end as: all right / some wrong (first example shown) / not possible (the message). Nothing here is a pass or a fail of the chip: it tells which operations we may build on.
usage: python check_chip_jax.py [machine_bits.txt]      writes chip_answers.json"""
import json, os, random, sys, time
os.environ.setdefault("JAX_ENABLE_X64", "1")
import numpy as np, jax, jax.numpy as jnp
from jax import lax
F = sys.argv[1] if len(sys.argv) > 1 and os.path.exists(sys.argv[1]) else os.path.join(os.path.dirname(os.path.abspath(__file__)), "machine_bits.txt")
M32, M64 = (1 << 32) - 1, (1 << 64) - 1; REC = []; T0 = time.time(); dev = jax.devices()[0]
s32 = lambda x: (x & M32) - (1 << 32) if x >> 31 & 1 else x & M32
from importlib import metadata
ver = lambda p: next((metadata.version(q) for q in [p] if any(d.metadata["Name"] and d.metadata["Name"].lower().replace("_", "-") == p for d in metadata.distributions())), "not there")
print("SOFTWARE", " | ".join(f"{p} {ver(p)}" for p in ("jax", "jaxlib", "libtpu", "torch", "torch-tpu", "torch-xla", "transformers", "numpy")), "| python", sys.version.split()[0])
print(f"CHIP {dev.platform} | {dev.device_kind} | jax {jax.__version__} | devices {jax.device_count()}", flush=True)
SPOILT = [0, 0]      # for every line one answer is changed afterwards: noticed, tried
def judge(item, op, qs, got, want, fault=None):
    """got, want: lists of whole numbers or 'nan'"""
    n = len(want); assert n == len(got) == len(qs) and n > 0; bad = [i for i in range(n) if got[i] != want[i]]; asf = sum(fault is not None and got[i] == fault[i] for i in bad); k = next((i for i in range(n) if got[i] == want[i]), None)
    if k is not None: g2 = list(got); g2[k] = "nan" if want[k] != "nan" else 0; SPOILT[1] += 1; SPOILT[0] += sum(g2[i] != want[i] for i in range(n)) == len(bad) + 1
    h = lambda v: v if isinstance(v, str) else f"{v:x}"
    note = "" if not bad else f" | first: {' '.join(f'{x:x}' for x in qs[bad[0]])} gives {h(got[bad[0]])}, right is {h(want[bad[0]])}" + (f" | {asf} of {len(bad)} are the typical fault" if fault else "")
    print(f"{'right' if not bad else 'WRONG':5} {n - len(bad)} of {n} | {item} | {op}{note}", flush=True); REC.append(dict(item=item, op=op, right=n - len(bad), of=n, typical_fault=asf, answers=[h(g) for g in got], questions=[[f"{x:x}" for x in q] for q in qs]))
def attempt(item, op, n, f):
    try: f()
    except Exception as e: print(f"NOT POSSIBLE {n} questions | {item} | {op} | {type(e).__name__}: {str(e).strip().splitlines()[0][:160]}", flush=True); REC.append(dict(item=item, op=op, right=None, of=n, error=str(e)[:600]))
run = lambda f, *a: np.asarray(jax.block_until_ready(jax.jit(f)(*[jax.device_put(x) for x in a])))      # inputs are arguments, so nothing is worked out by the compiler beforehand
# ---- 1 whole numbers, 32 bits
R = random.Random(20261230); E = [0, 1, 2, 3, 0x7fffffff, 0x80000000, 0x80000001, 0xffffffff, 0xfffffffe, 0xffff, 0x10000, 0x55555555, 0xaaaaaaaa]
P = [(a, b) for a in E for b in E] + [(R.getrandbits(32), R.getrandbits(32)) for _ in range(855)]; A, B = (np.array([p[k] for p in P], dtype=np.uint32) for k in (0, 1)); AI, BI = A.view(np.int32), B.view(np.int32); S = [(a, k) for a in E + [R.getrandbits(32) for _ in range(19)] for k in range(32)]
SA, SK = np.array([p[0] for p in S], dtype=np.uint32), np.array([p[1] for p in S], dtype=np.uint32)
u = lambda v: [int(x) & M32 for x in np.asarray(v).astype(np.int64)]
def ints(op, f, g, qs, args): attempt("whole numbers, 32 bits", op, len(qs), lambda: judge("whole numbers, 32 bits", op, qs, u(run(f, *args)), [g(*q) & M32 for q in qs]))
ints("add, wraps around", lax.add, lambda a, b: a + b, P, (AI, BI)); ints("subtract, wraps around", lax.sub, lambda a, b: a - b, P, (AI, BI)); ints("multiply, lower 32 bits, signed", lax.mul, lambda a, b: a * b, P, (AI, BI)); ints("multiply, lower 32 bits, unsigned", lax.mul, lambda a, b: a * b, P, (A, B))
ints("and", lax.bitwise_and, lambda a, b: a & b, P, (A, B)); ints("or", lax.bitwise_or, lambda a, b: a | b, P, (A, B)); ints("xor", lax.bitwise_xor, lambda a, b: a ^ b, P, (A, B)); ints("not", lambda a, b: lax.bitwise_not(a), lambda a, b: ~a, P, (A, B))
ints("shift left, 0 to 31", lax.shift_left, lambda a, k: a << k, S, (SA, SK)); ints("shift right, logical, 0 to 31", lax.shift_right_logical, lambda a, k: a >> k, S, (SA, SK)); ints("shift right, arithmetic, 0 to 31", lax.shift_right_arithmetic, lambda a, k: s32(a) >> k, S, (SA.view(np.int32), SK.view(np.int32)))
W = [(a, k) for a in E for k in (32, 33, 40, 63, 64)]; WA, WK = np.array([p[0] for p in W], dtype=np.uint32), np.array([p[1] for p in W], dtype=np.uint32)
ints("shift left by 32 or more gives 0", lax.shift_left, lambda a, k: 0, W, (WA, WK)); ints("shift right, logical, by 32 or more gives 0", lax.shift_right_logical, lambda a, k: 0, W, (WA, WK)); ints("shift right, arithmetic, by 32 or more gives the sign", lax.shift_right_arithmetic, lambda a, k: s32(a) >> 31, W, (WA.view(np.int32), WK.view(np.int32)))
ints("less than, signed", lambda a, b: (a < b).astype(jnp.int32), lambda a, b: int(s32(a) < s32(b)), P, (AI, BI)); ints("less than, unsigned", lambda a, b: (a < b).astype(jnp.int32), lambda a, b: int(a < b), P, (A, B)); ints("leading zeros", lambda a, b: lax.clz(a), lambda a, b: 32 - a.bit_length(), P, (A, B)); ints("number of ones", lambda a, b: lax.population_count(a), lambda a, b: bin(a).count("1"), P, (A, B))
ints("upper half of 32 x 32 out of 16-bit parts", lambda a, b: (lambda al, ah, bl, bh: (lambda m, c1: (ah * bh + (m >> 16) + (((al * bh + (m & 0xffff))) >> 16)))(ah * bl + ((al * bl) >> 16), 0))(a & 0xffff, a >> 16, b & 0xffff, b >> 16), lambda a, b: a * b >> 32, P, (A, B))
# ---- 2 sums and matrix products of whole numbers
X8 = np.array([[R.randrange(-128, 128) for _ in range(512)] for _ in range(24)], dtype=np.int8); Y8 = np.array([[R.randrange(-128, 128) for _ in range(16)] for _ in range(512)], dtype=np.int8); X8[0] = -128; Y8[:, 0] = -128
X32 = np.array([[R.getrandbits(32) for _ in range(300)] for _ in range(24)], dtype=np.uint32).view(np.int32); Y32 = np.array([[R.getrandbits(32) for _ in range(8)] for _ in range(300)], dtype=np.uint32).view(np.int32)
def product(name, f, X, Y):
    want = [sum(int(a) * int(b) for a, b in zip(X[i], Y[:, j])) & M32 for i in range(X.shape[0]) for j in range(Y.shape[1])]; qs = [(i, j) for i in range(X.shape[0]) for j in range(Y.shape[1])]
    attempt("sums and matrix products", name, len(qs), lambda: judge("sums and matrix products", name, qs, [int(v) & M32 for v in run(f, X, Y).reshape(-1).astype(np.int64)], want))
product("int8 x int8 into int32, length 512 (dot_general)", lambda a, b: lax.dot_general(a, b, (((1,), (0,)), ((), ())), preferred_element_type=jnp.int32), X8, Y8); product("int32 x int32, wraps around, length 300", lambda a, b: lax.dot_general(a, b, (((1,), (0,)), ((), ()))), X32, Y32)
attempt("sums and matrix products", "sum of 300 int32, wraps around", 24, lambda: judge("sums and matrix products", "sum of 300 int32, wraps around", [(i,) for i in range(24)], [int(v) & M32 for v in run(lambda a: lax.reduce(a, np.int32(0), lax.add, (1,)), X32)], [sum(int(x) for x in r) & M32 for r in X32]))
# ---- 3 the 1,678 questions of the GPU check
Q = [l.split("|") for l in open(F).read().split("\n") if l]; assert len(Q) == 1678, len(Q)
G = {}
for it, op, abc, right, wrong in Q: G.setdefault((it, op), []).append(([int(x, 16) for x in abc.split()], right if right == "nan" else int(right, 16), wrong if wrong == "nan" else int(wrong, 16)))
OP = dict(mul=lax.mul, add=lax.add, div=lax.div, sqrt=lambda a: lax.sqrt(a), muladd=lambda a, b, c: a * b + c, mulsub=lambda a, b, c: a * b - c, eq=lambda a, b: (a == b).astype(jnp.int32), lt=lambda a, b: (a < b).astype(jnp.int32)); NARG = dict(sqrt=1, muladd=3, mulsub=3)
def bits(v, w):
    v = np.asarray(v)
    if v.dtype.kind == "f": n = np.isnan(v); b = v.view(np.uint32 if v.dtype == np.float32 else np.uint64); return ["nan" if n[i] else int(b[i]) for i in range(len(b))]
    return [int(x) & (M64 if v.dtype.itemsize == 8 else M32) for x in v]
for (it, op), L in G.items():
    qs, want, fault = zip(*L); col = lambda k, w: np.array([q[k] for q in qs], dtype=np.uint64) if w == 64 else np.array([q[k] for q in qs], dtype=np.uint32)
    def f(it=it, op=op, qs=qs, want=want, fault=fault, col=col):
        if op in ("ffma", "dfma"): raise NotImplementedError("JAX has no operation that promises a joined a * b + c")
        if op[0] in "fd" and op[1:] in OP: w = 32 if op[0] == "f" else 64; g = run(OP[op[1:]], *[col(k, w).view(np.float32 if w == 32 else np.float64) for k in range(NARG.get(op[1:], 2))])
        elif op == "d2f": g = run(lambda a: a.astype(jnp.float32), col(0, 64).view(np.float64))
        elif op == "i2d": g = run(lambda a: a.astype(jnp.float64), col(0, 64).view(np.int64))
        elif op == "u2d": g = run(lambda a: a.astype(jnp.float64), col(0, 64))
        elif op == "mullo": g = run(lax.mul, col(0, 64), col(1, 64))
        elif op == "mulhi":
            def hi(a, b): m = jnp.uint64(M32); al, ah, bl, bh = a & m, a >> 32, b & m, b >> 32; k = ah * bl + (al * bl >> 32); return ah * bh + (k >> 32) + ((al * bh + (k & m)) >> 32)
            g = run(hi, col(0, 64), col(1, 64))
        elif op == "shl": g = run(lax.shift_left, col(0, 64), col(1, 64))
        elif op == "shr": g = run(lax.shift_right_logical, col(0, 64), col(1, 64))
        elif op == "sar": g = run(lax.shift_right_arithmetic, col(0, 64).view(np.int64), col(1, 64).view(np.int64))
        elif op == "clz": g = run(lax.clz, col(0, 64))
        else: raise NotImplementedError(op)
        judge(it, op, qs, bits(g, 0), list(want), fault)
    attempt(it, op, len(qs), f)
# ---- 4 bf16: inputs and the plain product of the matrix unit (for information: not one of our rules)
BF = [i for i in range(65536) if (i >> 7 & 255) != 255]
attempt("bf16 to fp32, every finite number", "convert", len(BF), lambda: judge("bf16 to fp32, every finite number", "convert", [(i,) for i in BF], bits(run(lambda a: lax.bitcast_convert_type(a, jnp.bfloat16).astype(jnp.float32), np.array(BF, dtype=np.uint16)), 32), [i << 16 for i in BF], [i << 16 if i >> 7 & 255 else (i & 0x8000) << 16 for i in BF]))
# ---- the comparison itself: one changed answer must be noticed
n = len(REC); judge("SELF-TEST, one answer changed on purpose", "add", [(1, 1), (2, 2)], [2, 5], [2, 4]); ok = REC.pop()["right"] == 1 and SPOILT[0] == SPOILT[1] > 40; print(f"SPOILT ON PURPOSE one answer in each line: noticed {SPOILT[0]} of {SPOILT[1]}")
total = sum(r["of"] for r in REC); right = sum(r["right"] or 0 for r in REC); none = sum(r["of"] for r in REC if r["right"] is None)
json.dump(dict(platform=dev.platform, kind=dev.device_kind, jax=jax.__version__, lines=REC), open("chip_answers.json", "w")); g = [r for r in REC if (r["item"], r["op"]) in G]; assert sum(r["of"] for r in g) == 1678
print(f"OF THE 1,678: right {sum(r['right'] or 0 for r in g)}, wrong {sum(r['of'] - r['right'] for r in g if r['right'] is not None)}, not possible {sum(r['of'] for r in g if r['right'] is None)}")
print(f"DONE {dev.platform} {dev.device_kind} | questions {total}: right {right}, wrong {total - right - none}, not possible {none} | self-test {'right' if ok else 'BROKEN'} | {time.time() - T0:.0f} s")
sys.exit(0 if ok else 1)
