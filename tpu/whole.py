"""Mean and matrix product in 32-bit whole numbers only (JAX), the same answers as stage3/sameops.h (mean_row) and stage3/att.h (dot_to).
No floating-point operation is used anywhere: numbers come in and go out as bits. No 64-bit type, no shift by 32 or more, no division.
A wide number is a list of digits to the base 2^7 (lowest first), a sign, and a unit that the caller knows. Few steps, so that they can move into a small language later:
  digits   a stored number -> signed base-2^7 digits at fixed places          dots    products of digit planes, int8 x int8 summed in int32
  settle   carries -> digits 0..127 and a sign                                keep    round once in place, half to even, at most Q bits, not below place `low`
  divide   by a small whole number, what is left over goes into the last bit  pack    wide number -> stored bits"""
import functools, jax, numpy as np, jax.numpy as jnp
from jax import lax
I, U = jnp.int32, jnp.uint32; B = 7; MASK = 127
sl = lambda x, s: lax.shift_left(x, jnp.broadcast_to(jnp.asarray(s, x.dtype), x.shape)); sr = lambda x, s: lax.shift_right_logical(x, jnp.broadcast_to(jnp.asarray(s, x.dtype), x.shape)); sa = lambda x, s: lax.shift_right_arithmetic(x, jnp.broadcast_to(jnp.asarray(s, x.dtype), x.shape))
FORM = {16: (7, 2), 32: (23, 5)}      # stored width: fraction bits; digits that one significand can touch

def fields(a, width):
    """bits (int32) -> sign 0/1, significand, exponent field with subnormals at 1, special 0 / 1 infinity / 2 NaN"""
    f = FORM[width][0]; a = a.astype(I); e = sr(a, f) & 255; fr = a & ((1 << f) - 1); s = sr(a, width - 1) & 1
    return s, jnp.where(e > 0, fr | (1 << f), fr), jnp.maximum(e, 1), jnp.where(e == 255, jnp.where(fr > 0, 2, 1), 0)

def div7(p): return sr(p * 9363, 16)      # p // 7 for 0 <= p < 256: checked for every p in the test

def places(a, width):
    """-> k, d[i]: the value is the sum of d[i] * 2^(7 (k + i)) in units of the lowest subnormal place; |d| <= 127; specials count as 0"""
    s, m, e, x = fields(a, width); m = jnp.where(x > 0, 0, m); p = e - 1; k = div7(p); v = sl(m, p - 7 * k); g = 1 - 2 * s
    return k, [g * (sr(v, 7 * i) & MASK) for i in range(FORM[width][1])]

def carry(L):
    def f(c, x): c = c + x; return sa(c, B), c & MASK
    return lax.scan(f, jnp.zeros_like(L[0]), L)

def at(D): return 7 * jnp.arange(D.shape[0], dtype=I).reshape((-1,) + (1,) * (D.ndim - 1))      # the place of the lowest bit of every digit

def settle(L):
    """digits with any int32 content (first axis: place) -> sign and digits 0..127; the list must be long enough"""
    c, D = carry(L); neg = (c < 0).astype(I); D = jnp.where(neg > 0, D ^ MASK, D); return neg, carry(D.at[0].add(neg))[1]

def top(D): return jnp.where(D > 0, at(D) + 31 - lax.clz(D), -1).max(0)      # place of the highest one, -1 for zero

def keep(D, Q, low):
    """rounded once, half to even, to Q bits, but never below the place `low`; the last digit must be free for the carry"""
    p = jnp.maximum(top(D) + 1 - Q, low)[None]; s = jnp.clip(p - at(D), 0, 7); t = p - 1 - at(D); here = (t >= 0) & (t < 7); tt = jnp.clip(t, 0, 6); o = p - at(D); first = (o >= 0) & (o < 7); oo = jnp.clip(o, 0, 6)
    half = jnp.where(here, sr(D, tt) & 1, 0).max(0); rest = jnp.where(t >= 7, D, jnp.where(here, D & (sl(jnp.ones_like(D), tt) - 1), 0)).max(0); odd = jnp.where(first, sr(D, oo) & 1, 0).max(0)
    up = half & ((rest > 0).astype(I) | odd); return carry(sl(sr(D, s), s) + jnp.where(first, sl(jnp.broadcast_to(up, D.shape), oo), 0))[1]

def pack(neg, some, D, f, low):
    """a number already rounded to f+1 bits -> stored bits; too large: infinity. some: it was not zero before rounding, so the sign stays"""
    p = jnp.maximum(top(D) - f, low); s = at(D) - p[None]; q = (jnp.where((s >= 0) & (s <= f), sl(D, jnp.clip(s, 0, f)), 0) + jnp.where((s < 0) & (s > -7), sr(D, jnp.clip(-s, 0, 6)), 0)).sum(0, dtype=I)
    e = p - low + sr(q, f); r = jnp.where(e >= 255, 255 << f, sl(jnp.minimum(e, 255), f) | (q & ((1 << f) - 1)))
    return jnp.where(some > 0, r | sl(neg, f + 8), 0)

def divide(D, n):
    """D / n, n a whole number from 1 to 2^23: long division bit by bit with compare and subtract; a remainder sets the last bit"""
    def bit(c, i): r, q, d = c; r = 2 * r + (sr(d, i) & 1); g = r >= n; return (jnp.where(g, r - n, r), 2 * q + g.astype(I), d), None
    def digit(r, d): (r, q, _), _ = lax.scan(bit, (r, jnp.zeros_like(d), d), jnp.arange(6, -1, -1, dtype=I)); return r, q
    r, Q = lax.scan(digit, jnp.zeros_like(D[0]), D, reverse=True); return Q.at[0].set(Q[0] | (r > 0).astype(I))

CM, EM = 42, 12      # mean: 254 + 23 places and room; digits below the unit, so that the quotient has more than 54 bits
@jax.jit
def gather(a):
    """exact sum over the last axis as unsettled digits, and what infinities and NaN say"""
    k, d = places(a, 32); L = lax.map(lambda c: sum(jnp.where(k + i == c, x, 0).sum(1, dtype=I) for i, x in enumerate(d)), jnp.arange(CM, dtype=I)); x = fields(a, 32)[3]; s = a < 0
    return L, (x == 2).any(1), ((x == 1) & ~s).any(1), ((x == 1) & s).any(1)
@jax.jit
def end_of_mean(L, nan, pi, ni, n):
    neg, D = settle(L); some = (top(D) >= 0).astype(I); D = keep(D, 53, 0); D = keep(divide(jnp.concatenate([jnp.zeros((EM,) + neg.shape, I), D]), n), 53, 0)
    out = pack(neg, some, keep(D, 24, 7 * EM), 23, 7 * EM); return jnp.where(nan | (pi & ni), 0x7fc00000, jnp.where(pi, 0x7f800000, jnp.where(ni, -8388608, out)))
def mean32(a):
    """a: bits of fp32, (rows, n) -> bits of the mean: exact sum, rounded to 53 bits, divided by n and rounded to 53 bits, rounded to fp32"""
    assert 1 <= a.shape[1] <= 1 << 23; return end_of_mean(*gather(a), jnp.int32(a.shape[1]))

@functools.partial(jax.jit, static_argnums=(1,))
def plane(a, width, c): k, d = places(a, width); return sum(jnp.where(k + i == c, x, 0) for i, x in enumerate(d)).astype(jnp.int8)      # one digit at a time: one program for each shape, however many digits are used
@functools.partial(jax.jit, static_argnums=(1,))
def used(a, width): k, d = places(a, width); return lax.map(lambda c: sum(((k + i == c) & (x != 0)).any().astype(I) for i, x in enumerate(d)) > 0, jnp.arange(37 + len(d), dtype=I))
dot8 = lambda x, w: lax.dot_general(x, w, (((1,), (1,)), ((), ())), preferred_element_type=I)

CD = 88      # product: places 0 to 2 * 41 and room for the carry
@jax.jit
def add_pair(L, x, w, c): v = dot8(x, w); return L.at[c].add(v & 16383).at[c + 2].add(sa(v, 14))      # v in two parts, so that the sum over all pairs stays inside int32
@functools.partial(jax.jit, static_argnums=(1, 2))
def finish(L, f, low): neg, D = settle(L); return pack(neg, (top(D) >= 0).astype(I), keep(D, f + 1, low), f, low)

@functools.partial(jax.jit, static_argnums=(3, 4, 5))
def special(x, w, out, wx, ww, f):
    sx, mx, _, cx = fields(x, wx); sw, mw, _, cw = fields(w, ww); i8 = lambda t: t.astype(jnp.int8); gx, gw = 1 - 2 * sx, 1 - 2 * sw
    ix, iw = cx == 1, cw == 1; zx, zw = (mx == 0) & (cx == 0), (mw == 0) & (cw == 0); nx, nw = ~zx & (cx < 2), ~zw & (cw < 2); fx = nx & (cx == 0)
    bad = (cx == 2).any(1)[:, None] | (cw == 2).any(1)[None] | (dot8(i8(ix), i8(zw)) > 0) | (dot8(i8(zx), i8(iw)) > 0)
    A = dot8(i8(ix), i8(nw)) + dot8(i8(fx), i8(iw)); T = dot8(i8(gx * ix), i8(gw * nw)) + dot8(i8(gx * fx), i8(gw * iw)); pos, neg = A + T > 0, A - T > 0; inf = 255 << f
    return jnp.where(bad | (pos & neg), inf | 1 << (f - 1), jnp.where(pos, inf, jnp.where(neg, (-(1 << 31) if f == 23 else 1 << 15) | inf, out)))

def dot(x, w, wx=16, ww=16, out=16):
    """x: bits (M, K), w: bits (N, K) -> bits (M, N) of every sum of products, exact, rounded once. K up to 2^31 / 127^2 = 133,152"""
    assert x.shape[1] == w.shape[1] <= 133152; ka, kb = (tuple(int(c) for c in np.nonzero(np.asarray(used(a, t)))[0]) or (0,) for a, t in ((x, wx), (w, ww)))
    f = FORM[out][0]; unit = {16: 133, 32: 149}; X, W = [plane(x, wx, jnp.int32(c)) for c in ka], [plane(w, ww, jnp.int32(c)) for c in kb]; L = jnp.zeros((CD, x.shape[0], w.shape[0]), I)
    for i, a in enumerate(ka):
        for j, b in enumerate(kb): L = add_pair(L, X[i], W[j], jnp.int32(a + b))
    r = finish(L, f, unit[wx] + unit[ww] - unit[out])
    return special(x, w, r, wx, ww, f)

# ---- one number at a time: product, sum, conversions, the four functions, softmax. All in whole numbers, all by the same steps. ----
def digits(v, n):      # v: Python integer -> n constant digits
    return [(v >> (7 * i)) & MASK for i in range(n)]
def col(c, like): return jnp.asarray(c, I).reshape((-1,) + (1,) * like.ndim)
def spread(m, n): return jnp.stack([sr(m, 7 * i) & MASK if 7 * i < 32 else jnp.zeros_like(m) for i in range(n)])
def times(A, C):
    """digits times digits, all places kept, settled. One of them has at most 40 digits: 40 * 127^2 fits"""
    n, m = A.shape[0], C.shape[0]; s = jnp.broadcast_shapes(A.shape[1:], C.shape[1:]); L = jnp.zeros((n + m,) + s, I)
    for i in range(min(n, m)): L = L.at[i:i + max(n, m)].add((A[i] * C) if n <= m else (C[i] * A))
    return carry(L)[1]
def window(D, p, n):
    """n digits of D beginning at the bit place p (one place for each number, 0 <= p); beyond the end: 0"""
    D = jnp.concatenate([D, jnp.zeros((1,) + D.shape[1:], I)]); last = D.shape[0] - 1; k = div7big(p); r = p - 7 * k; g = lambda j: jnp.take_along_axis(D, jnp.minimum(k + j, last)[None], 0)[0]
    return jnp.stack([(sr(g(j), r) | sl(g(j + 1), 7 - r)) & MASK for j in range(n)])
def div7big(p): return sr(p * 9363, 16)      # right below 13,000, checked in the test; used below 1,000

def expo(a): return fields(a, 32)
@jax.jit
def mul32(a, b):
    """fp32 times fp32, rounded once"""
    sa_, ma, ea, xa = expo(a); sb, mb, eb, xb = expo(b); s = sa_ ^ sb; D = times(spread(ma, 4), spread(mb, 4)); D = jnp.concatenate([D, jnp.zeros((1,) + D.shape[1:], I)])      # unit 2^(ea + eb - 300)
    low = 151 - ea - eb; r = pack(s, jnp.ones_like(s), keep(D, 24, low), 23, low); z = (ma == 0) & (xa == 0) | (mb == 0) & (xb == 0); inf = (xa == 1) | (xb == 1)
    return jnp.where((xa == 2) | (xb == 2) | (inf & z), 0x7fc00000, jnp.where(inf, sl(s, 31) | 0x7f800000, jnp.where(z, sl(s, 31), r)))
@jax.jit
def add32(a, b):
    """fp32 plus fp32, rounded once"""
    s = a.shape; v = jnp.stack([a.reshape(-1), b.reshape(-1)], 1); L, nan, pi, ni = gather(v); neg, D = settle(L); some = (top(D) >= 0).astype(I); out = pack(neg, some, keep(D, 24, 0), 23, 0)
    both = (a.reshape(-1) == -(1 << 31)) & (b.reshape(-1) == -(1 << 31)); out = jnp.where(both, -(1 << 31), out)      # -0 + -0 = -0
    return jnp.where(nan | (pi & ni), 0x7fc00000, jnp.where(pi, 0x7f800000, jnp.where(ni, -8388608, out))).reshape(s)
@jax.jit
def to16(a):
    """fp32 -> bf16, half to even"""
    u = a.astype(U); m = u & 0x7fffffff; return jnp.where(m > 0x7f800000, 0x7fc0, sr(u + 0x7fff + (sr(u, 16) & 1), 16)).astype(I)
@jax.jit
def to32(a): return sl(a & 65535, 16)

# constants to FR = 105 bits after the point (15 digits), worked out with Python integers
FD = 15; FR = 7 * FD
def _series():
    P = 300; one = 1 << P
    def ln2(): return sum(one // (k << k) for k in range(1, P + 1))
    def arctan(n):
        t = one // n; s = t; k = 3; sg = -1
        while t: t //= n * n; s += sg * (t // k); k += 2; sg = -sg
        return s
    l2 = ln2(); pi = 4 * (4 * arctan(5) - arctan(239)); down = lambda v, b: (v + (1 << (P - b - 1))) >> (P - b); E, S, C = [], [], []; t = one
    for k in range(1, 34): E.append(down(t, FR)); t = t * l2 // one // k
    t = one; h = pi // 2; f = [one]
    for k in range(1, 40): f.append(f[-1] * h // one // k)
    return E, [down(v, FR) for v in f[1::2]], [down(v, FR) for v in f[0::2]], (one * one // l2) >> (P - 160), None
_E, _S, _C, _IL2, _ = _series()
def _two_over_pi(bits):      # pi with enough places: Machin again, longer
    P = bits + 40; one = 1 << P
    def arctan(n):
        t = one // n; s = t; k = 3; sg = -1
        while t: t //= n * n; s += sg * (t // k); k += 2; sg = -sg
        return s
    return (2 * one * one // (4 * (4 * arctan(5) - arctan(239)))) >> 40
def horner(u, coef, minus):
    """sum of coef[k] (+-u)^k; u and the result: FD digits after the point and one before"""
    def f(acc, c): v = times(u, acc)[FD:2 * FD + 1]; c = c.reshape((-1,) + (1,) * (u.ndim - 1)); L = c - v if minus else c + v; return carry(jnp.broadcast_to(L, u.shape))[1], None
    cs = jnp.asarray([digits(c, FD + 1) for c in coef[::-1]], I); return lax.scan(f, jnp.zeros_like(u), cs)[0]
def rounded(D, unit, neg):
    """digits D in units 2^unit -> fp32"""
    low = -149 - unit; D = jnp.concatenate([D, jnp.zeros((1,) + D.shape[1:], I)]); return pack(neg, jnp.ones_like(neg), keep(D, 24, low), 23, low)

EI = 23      # digits of 1/ln 2 = 161 bits after the point
@jax.jit
def exp32(a):
    s, m, e, x = expo(a); big = e >= 127 + 8; small = e < 127 - 30; ee = jnp.clip(e, 97, 134); m = jnp.where(big | small, 0, m)
    P = times(spread(m, 4), jnp.broadcast_to(col(digits(_IL2, EI), m), (EI,) + m.shape))      # |x| / ln 2 in units 2^(ee - 150 - 160)
    w = window(P, 310 - ee - FR, FD + 2); f = jnp.where(s > 0, w ^ MASK, w); f = carry(f.at[0].add(s))[1]      # two's complement for x < 0, floor; 14 bits before the point
    n = f[FD] | sl(f[FD + 1], 7); n = jnp.where(n >= 8192, n - 16384, n); u = f.at[FD:].set(0)[:FD + 1]; r = rounded(horner(u, _E, False), n - FR, jnp.zeros_like(s))
    one = 0x3f800000; r = jnp.where(big, jnp.where(s > 0, 0, 0x7f800000), jnp.where(small, one, r)); return jnp.where(x == 2, 0x7fc00000, jnp.where(x == 1, jnp.where(s > 0, 0, 0x7f800000), r))
PD = 44; _P2 = _two_over_pi(7 * PD)
def circle(a, shift):
    s, m, e, x = expo(a); tiny = e < 127 - 12; ee = jnp.maximum(e, 100); P = times(spread(m, 4), jnp.broadcast_to(col(digits(_P2, PD), m), (PD,) + m.shape))      # units 2^(ee - 150 - 308)
    w = window(P, 458 - ee - FR, FD + 1); q = w[FD] & 3; u = w.at[FD].set(0); v = times(u, u)[FD:2 * FD + 1]
    c = horner(v, _C, True); t = times(u, horner(v, _S, True))[FD:2 * FD + 1]; k = (q + shift) & 3; D = jnp.where((k & 1) == 0, t, c); neg = sr(k, 1); return s, tiny, x, D, neg
@jax.jit
def sin32(a): s, tiny, x, D, neg = circle(a, 0); return jnp.where(x > 0, 0x7fc00000, jnp.where(tiny, a, rounded(D, -FR, neg ^ s)))      # |x| < 2^-12: x (1 - x^2 / 6 ...) rounds to x
@jax.jit
def cos32(a): s, tiny, x, D, neg = circle(a, 1); return jnp.where(x > 0, 0x7fc00000, jnp.where(e_small(a), 0x3f800000, rounded(D, -FR, neg)))
def e_small(a): return (sr(a, 23) & 255) < 127 - 27
@jax.jit
def rsqrt32(a):
    """1 / sqrt: the largest y with y^2 m <= 2^76, bit by bit; then one rounding"""
    s, m, e, x = expo(a); z = lax.clz(jnp.maximum(m, 1)) - 8; m = sl(m, z); e = e - z; o = (e - 150) & 1; M = sl(m, o); h = sa(e - 150 - o, 1)      # x = M 2^(2h), 2^23 <= M < 2^25; 1/sqrt x = 2^-h / sqrt M
    Md = spread(M, 4); lim = col([0] * 10 + [1 << 6] + [0], M)      # 2^76 = digit 10, bit 6
    def bit(y, i):
        t = y | sl(jnp.ones_like(y), i); d = times(times(spread(t, 4), spread(t, 4)), Md)[:12]      # t^2 M <= 2^76 ?  borrow of lim - t^2 M
        L = jnp.broadcast_to(lim, d.shape) - d; c = carry(L)[0]; over = c < 0; return jnp.where(over, y, t), None
    y, _ = lax.scan(bit, jnp.zeros_like(M), jnp.arange(26, -1, -1, dtype=I)); d = times(times(spread(y, 4), spread(y, 4)), Md)[:12]; rest = (d != lim).any(0).astype(I)
    D = spread(sl(y, 2) | rest, 5); r = rounded(D, -h - 40, jnp.zeros_like(s)); zero = (m == 0) & (x == 0)      # y in units 2^(-h - 38); two free bits below, the last one says "not exact"
    return jnp.where((x == 2) | ((s > 0) & ~zero), 0x7fc00000, jnp.where(x == 1, 0, jnp.where(zero, sl(s, 31) | 0x7f800000, r)))

@jax.jit
def softmax(a):
    """a: fp32 bits (rows, n) -> bf16 bits. The rule of softmax_row in sameops.h: e_i = exp(s_i - max), rounded to fp32; t = exact sum, to 53 bits; e_i / t to 53 bits; to bf16"""
    key = jnp.where(a < 0, ~(a & 0x7fffffff), a); mk = key.max(1, keepdims=True); mx = jnp.where(mk < 0, (~mk) | -(1 << 31), mk); x = fields(a, 32)[3]; nan = (x == 2).any(1); xm = fields(mx, 32)[3][:, 0]
    e = exp32(add32(a, jnp.broadcast_to(mx ^ -(1 << 31), a.shape))); L = gather(e)[0]; _, D = settle(L); D = keep(D, 53, 0); h = top(D); p = jnp.maximum(h - 52, 0); T = window(D, p, 8)      # t = T 2^p in units 2^-149, 2^52 <= T unless t is tiny (never: one e_i is 1)
    w27 = lambda d: (d[0] | sl(d[1], 7) | sl(d[2], 14) | sl(d[3] & 63, 21), sr(d[3], 6) | sl(d[4], 1) | sl(d[5], 8) | sl(d[6], 15) | sl(d[7] & 31, 22)); tl, th = (v[:, None] for v in w27(T)); _, m, ex, _ = fields(e, 32); M27 = (1 << 27) - 1
    def bit(c, i):      # long division of m 2^k by T; the remainder in two parts of 27 bits
        rl, rh, q0 = c; b = jnp.where(i < 24, sr(m, jnp.maximum(23 - i, 0)) & 1, 0); rl = 2 * rl + b; rh = 2 * rh + sr(rl, 27); rl = rl & M27; dl = rl - tl; dh = rh - th + sa(dl, 27); dl = dl & M27; g = dh >= 0
        return (jnp.where(g, dl, rl), jnp.where(g, dh, rh), q0), g.astype(I)
    (rl, rh, _), Q = lax.scan(bit, (jnp.zeros_like(m), jnp.zeros_like(m), m), jnp.arange(112, dtype=I)); Q = Q[::-1].reshape((16, 7) + m.shape); q = sum(Q[:, i] * (1 << i) for i in range(7)); q = q.at[0].set(q[0] | ((rl | rh) > 0).astype(I))      # q = m 2^88 / T
    q = jnp.concatenate([q, jnp.zeros((1,) + m.shape, I)]); unit = ex - 150 - 88 - (p[:, None] - 149); q = keep(q, 53, 0); low = -133 - unit; r = pack(jnp.zeros_like(m), jnp.ones_like(m), keep(q, 8, low), 7, low)
    r = jnp.where(m == 0, 0, r); bad = nan | ((xm == 1) & (mx[:, 0] > 0)); return jnp.where(bad[:, None], 0x7fc0, jnp.where(((xm == 1) & (mx[:, 0] < 0))[:, None], 0, r))
