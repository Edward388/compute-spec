"""The functions of whole.py (whole numbers) against the C code of today and, for + and *, against the fp32 of the CPU. usage: test_funs.py FOLDER_WITH_libsame.so"""
import ctypes, sys, time, numpy as np, jax, jax.numpy as jnp, whole
S = ctypes.CDLL(sys.argv[1] + "/libsame.so"); P = lambda a: a.ctypes.data_as(ctypes.c_void_p); L = ctypes.c_long; r = np.random.default_rng(31); bad = total = expected = 0; N = 1 << 17; t0 = time.time(); np.seterr(all="ignore")
canon = lambda u: np.where((u & 0x7fffffff) > 0x7f800000, np.uint32(0x7fc00000), u).astype(np.uint32); J = lambda x: jnp.asarray(np.ascontiguousarray(x).view(np.int32)); print("CHIP", jax.devices()[0], flush=True)
assert (np.asarray(whole.div7big(jnp.arange(13000, dtype=jnp.int32))) == np.arange(13000) // 7).all()
def line(name, got, want, n):
    global bad, total, expected
    got = np.asarray(got).astype(np.uint32).ravel(); want = np.asarray(want).astype(np.uint32).ravel(); d = int((got != want).sum()) if got.size == want.size else -1; bad += d != 0; total += got.size; expected += n; i = int(np.argmax(got != want)) if d > 0 else 0
    print(f"{'same' if d == 0 and got.size == n else 'DIFFERENT':9} | {name} | compared {got.size:,} / expected {n:,} | different {d:,}" + (f" | first at {i}: {got[i]:x}, right {want[i]:x}" if d else "") + f" | {time.time() - t0:.0f} s", flush=True); return i
def fun(f, x): o = np.zeros(x.size, np.float32); S.s_fun(f, P(x), P(o), L(x.size)); return o.view(np.uint32)
F = lambda u: np.asarray(u).astype(np.uint32).view(np.float32); every = lambda: F(r.integers(0, 1 << 32, N)); near = lambda lo, hi: F(r.integers(np.float32(lo).view(np.uint32), np.float32(hi).view(np.uint32), N) | (r.integers(0, 2, N) << 31))
edge = F([(s << 31) | v for s in (0, 1) for v in (0, 1, 2, 0x7fffff, 0x800000, 0x800001, 0x3f800000, 0x3f7fffff, 0x3f800001, 0x7f7fffff, 0x7f800000, 0x7fc00000, 0x7f800001, 0x42b17217, 0x42b17218, 0x42ce8ec0, 0x42cff1b5, 0x42cff1b4, 0x42cff1b6, 0x3f490fdb, 0x3fc90fdb, 0x40490fdb, 0x2f7e2a, 0x39800000, 0x397fffff, 0x33000000, 0x32ffffff, 0x4096cbe4, 0x59aaaaaa, 0x5f18b878, 0x6115cb11, 0x465998, 0x46199998, 0x3f3adc51, 0x3fa7832a, 0x4116cbe4)])
edge = np.concatenate([edge, np.zeros(N - edge.size, np.float32)])
for f, name, g, sets in ((2, "exp", whole.exp32, [("range of softmax", -np.abs(near(1e-9, 120))), ("around 0", near(1e-12, 1e-2)), ("large", near(80, 130))]), (0, "cos", whole.cos32, [("up to 40000", near(1e-7, 40000)), ("huge", near(1e5, 3e38))]), (1, "sin", whole.sin32, [("up to 40000", near(1e-7, 40000)), ("huge", near(1e5, 3e38))]), (3, "rsqrt", whole.rsqrt32, [("positive", np.abs(near(1e-45, 3e38))), ("powers of 4", F((r.integers(1, 255, N) << 23) | r.integers(0, 3, N)))])):
    for what, x in [("any fp32 number", every()), ("special numbers", edge), *sets]: line(f"{name}, {what}", g(J(x)), fun(f, x), N)
for what, a, b in [("any", every(), every()), ("close in size", near(1, 4), near(1, 4)), ("special", np.resize(edge[:72], N), np.repeat(edge[:72], 1821)[:N]), ("tiny", F(r.integers(0, 1 << 25, N)), near(1e-3, 4)), ("one place apart", (x := near(1, 2)), -F(x.view(np.uint32) + 1)), ("24 places apart", (x := near(1, 2)), F((r.integers(100, 107, N) << 23) | (r.integers(0, 2, N) << 22) | (r.integers(0, 2, N) << 31)))]:
    line(f"a * b, {what}", whole.mul32(J(a), J(b)), canon((a * b).view(np.uint32)), N); line(f"a + b, {what}", whole.add32(J(a), J(b)), canon((a + b).view(np.uint32)), N)
def soft(x): o = np.zeros(x.shape, np.uint16); S.s_soft(P(x), P(o), x.shape[1], L(len(x))); return o
def mask(x): x[r.random(x.shape) < .3] = -np.inf; return x
G = lambda m, n, k: (r.standard_normal((m, n)) * k).astype(np.float32)
for what, x in [("normal", G(300, 64, 3)), ("wide", G(300, 64, 60)), ("masked", mask(G(300, 64, 8))), ("all equal", np.ones((8, 64), np.float32)), ("all masked", np.full((4, 64), -np.inf, np.float32)), ("NaN and infinity", F(np.where(r.random((64, 64)) < .02, r.choice([0x7fc00000, 0x7f800000, 0xff800000], (64, 64)), G(64, 64, 2).view(np.uint32)))), ("length 1", G(50, 1, 5)), ("length 256", mask(G(100, 256, 12)))]:
    x = np.ascontiguousarray(x); line(f"softmax, {what}", whole.softmax(J(x)), soft(x), x.size)
good = bad == 0 and total == expected; x = -np.abs(near(1e-3, 20)); e0 = whole._E; whole._E = e0[:6]; whole.exp32.clear_cache(); d = int((np.asarray(whole.exp32(J(x))).astype(np.uint32) != fun(2, x)).sum()); whole._E = e0; whole.exp32.clear_cache()
k0 = whole.keep; whole.keep = lambda D, Q, low: k0(D, Q + (Q == 53), low) if Q != 24 else k0(D.at[0].set(0), 23, low); whole.mul32.clear_cache(); a, b = near(1, 2), near(1, 2); d2 = int((np.asarray(whole.mul32(J(a), J(b))).astype(np.uint32) != (a * b).view(np.uint32)).sum()); whole.keep = k0; whole.mul32.clear_cache()
print(f"SPOILT exp with too few terms: {d} different, {'noticed' if d else 'NOT NOTICED'} | product rounded to 23 bits: {d2} different, {'noticed' if d2 else 'NOT NOTICED'}")
print(f"FUNS {jax.devices()[0].platform} {'ALL SAME' if good and d and d2 else 'NOT ALL SAME'} | compared {total:,} / expected {expected:,} | lines with a difference {bad} | {time.time() - t0:.0f} s"); sys.exit(not (good and d and d2))
