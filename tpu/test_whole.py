"""whole.py (whole numbers, JAX) against the C code of today (libsame.so from same_cpu.cpp, libunit.so from unit_cpu.cpp). Counts what was compared; a spoilt kernel must be noticed.
usage: test_whole.py FOLDER_WITH_BOTH_LIBRARIES"""
import ctypes, sys, time, numpy as np, jax, jax.numpy as jnp, whole
D = sys.argv[1]; S = ctypes.CDLL(D + "/libsame.so"); V = ctypes.CDLL(D + "/libunit.so"); P = lambda a: a.ctypes.data_as(ctypes.c_void_p); L = ctypes.c_long; r = np.random.default_rng(20261230); bad = total = expected = 0
print("CHIP", jax.devices()[0], "| jax", jax.__version__, flush=True); assert all(int(whole.div7(np.int32(p))) == p // 7 for p in range(256))
def line(name, got, want, n):
    global bad, total, expected
    got = np.asarray(got).astype(np.uint32).ravel(); want = np.asarray(want).astype(np.uint32).ravel(); assert got.size == want.size; d = int((got != want).sum()); bad += d; total += got.size; expected += n
    i = int(np.argmax(got != want)); print(f"{'same' if d == 0 and got.size == n else 'DIFFERENT':9} | {name} | compared {got.size:,} / expected {n:,} | different {d:,}" + (f" | first at {i}: {got[i]:x}, C says {want[i]:x}" if d else ""), flush=True)
def c_mean(x): o = np.zeros(len(x), np.float32); y = np.ascontiguousarray(x); S.s_mean(P(y), P(o), x.shape[1], L(len(x))); return o.view(np.uint32)
def c_dot(x, w, kind):
    M, N, K = len(x), len(w), x.shape[1]; x, w = np.ascontiguousarray(x), np.ascontiguousarray(w)
    if kind == "bb16": o = np.zeros((M, N), np.uint16); V.exact_matmul(P(x), P(w), P(o), L(M), L(N), L(K)); return o
    at = np.arange(M * N, dtype=np.int64); o = np.zeros(M * N, np.int32); {"bb32": S.s_bb32, "fb16": S.s_fb16}[kind](P(x), P(w), P(at), P(o), L(N), K, L(M * N)); return o.view(np.uint32)
F = lambda u: u.astype(np.uint32).view(np.float32)
def fp(kind, shape):
    if kind == "normal": return r.standard_normal(shape).astype(np.float32)
    if kind == "wide": return F((r.integers(0, 2, shape) << 31) | (r.integers(0, 255, shape) << 23) | r.integers(0, 1 << 23, shape))
    if kind == "tiny": return F((r.integers(0, 2, shape) << 31) | r.integers(0, 1 << 24, shape))
    if kind == "huge": return F((r.integers(0, 2, shape) << 31) | (r.integers(250, 255, shape) << 23) | r.integers(0, 1 << 23, shape))
    if kind == "cancel": a = fp("wide", shape); h = shape[1] // 2; a[:, h:2 * h] = -a[:, :h]; a[:, 0] = fp("tiny", shape)[:, 0]; return r.permuted(a, axis=1)
    if kind == "half": a = np.zeros(shape, np.float32); a[:, 0] = F((r.integers(100, 150, shape[0]) << 23) | r.integers(0, 1 << 23, shape[0])); a[:, 1 % shape[1]] = a[:, 0] * np.float32(2.0 ** -24); a[:, 2 % shape[1]] = a[:, 0] * np.float32(2.0 ** -53) * r.integers(-1, 2, shape[0]).astype(np.float32); return a * r.choice(np.float32([-1, 1]), (shape[0], 1))
    if kind == "special": a = fp("normal", shape); m = r.random(shape) < 1.5 / shape[1]; a[m] = r.choice(np.float32([np.inf, -np.inf, np.nan, 0, -0.0]), m.sum(), p=[.4, .4, .1, .05, .05]); return a
    if kind == "zero": return r.choice(np.float32([0, -0.0]), shape)
KINDS = ("normal", "wide", "tiny", "huge", "cancel", "half", "special", "zero"); t0 = time.time()
for n in (1, 2, 3, 7, 64, 255, 256, 257, 1024, 2048):
    for k in KINDS: x = fp(k, (400, n)); line(f"mean of {n}, {k}", whole.mean32(jnp.asarray(x.view(np.int32))), c_mean(x), 400)
b16 = lambda a: (a.view(np.uint32) >> 16).astype(np.uint16)
def operands(k, M, N, K, xf):
    x, w = fp(k, (M, K)), fp(k, (N, K))
    if k == "cancel": h = K // 2; x[:, h:2 * h] = x[:, :h]; w[:, h:2 * h] = -w[:, :h]; w[:, -1] = fp("tiny", (N, 1))[:, 0]
    return (x if xf else b16(x)), b16(w)
for kind, wx, out in (("bb16", 16, 16), ("bb32", 16, 32), ("fb16", 32, 16)):
    for K in (1, 2, 9, 128, 1024):
        for k in KINDS:
            x, w = operands(k, 24, 20, K, wx == 32); j = jnp.asarray(x.view(np.int32) if wx == 32 else x.astype(np.int32)); line(f"product {kind}, length {K}, {k}", whole.dot(j, jnp.asarray(w.astype(np.int32)), wx, 16, out), c_dot(x, w, kind), 480)
a = np.arange(65536, dtype=np.uint16)[:, None]
for v in (0x3f80, 0x3fc0, 0x0001, 0x7f7f, 0x8043, 0x7f80, 0x7fc1): w = np.array([[v]], np.uint16); line(f"every bf16 value times {v:04x}", whole.dot(jnp.asarray(a.astype(np.int32)), jnp.asarray(w.astype(np.int32))), c_dot(a, w, "bb16"), 65536)
print(f"WHOLE {jax.devices()[0].platform}: compared {total:,} / expected {expected:,} | different {bad:,} | {time.time() - t0:.0f} s", flush=True)
# spoilt on purpose: rounding always down; one digit product lost; the remainder of the division forgotten
keep, d8, dv = whole.keep, whole.dot8, whole.divide; x = fp("normal", (400, 64)); y, w = operands("normal", 24, 20, 128, False); hit = 0
def differs(what, f, want):
    global hit
    for g in (whole.gather, whole.end_of_mean, whole.add_pair, whole.finish): g.clear_cache()
    d = int((np.asarray(f()).astype(np.uint32).ravel() != want.astype(np.uint32).ravel()).sum()); hit += d > 0; print(f"SPOILT {what}: {d} different, {'noticed' if d else 'NOT NOTICED'}", flush=True)
mean = lambda: whole.mean32(jnp.asarray(x.view(np.int32))); prod = lambda: whole.dot(jnp.asarray(y.astype(np.int32)), jnp.asarray(w.astype(np.int32)))
def down(D, Q, low): s = jnp.clip(jnp.maximum(whole.top(D) + 1 - Q, low)[None] - whole.at(D), 0, 7); return whole.sl(whole.sr(D, s), s)
whole.keep = down; differs("rounding always down, mean", mean, c_mean(x)); differs("rounding always down, product", prod, c_dot(y, w, "bb16")); whole.keep = keep
whole.dot8 = lambda a, b: d8(a.at[0, 0].set(0), b); differs("one entry of a digit plane lost", prod, c_dot(y, w, "bb16")); whole.dot8 = d8
x = np.zeros((400, 3), np.float32); x[:, 0] = F(r.integers(0x3f800000, 0x40000000, 400)); whole.divide = lambda D, n: dv(D, n + 1); differs("division by n + 1", mean, c_mean(x)); whole.divide = dv
for g in (whole.gather, whole.end_of_mean, whole.add_pair, whole.finish): g.clear_cache()
ok = bad == 0 and total == expected and hit == 4; print("WHOLE", jax.devices()[0].platform, "ALL SAME" if ok else "NOT ALL SAME", f"| spoilt kernels noticed {hit} of 4"); sys.exit(not ok)
