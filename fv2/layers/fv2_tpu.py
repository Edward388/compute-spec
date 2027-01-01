"""fv2's linear layer (stage3/fv2.py) in 32-bit whole numbers only, for a TPU: no floating-point operation, no 64-bit type, every shift by 0..31.
Numbers come in as bf16 bits (uint16 held in int32) and go out as bf16 bits. The weights are prepared once on the host (fv2.wscale: q_w int8, s_w = ms * 2^k, bad rows).
Steps: xscale (the row's power of two, as fv2_xscale.h) -> split into two int8 pieces -> two int8 x int8 products summed in int32 on the matrix unit ->
join 256 Sh + Sl and multiply by ms in four 16-bit limbs -> round once to bf16 (as fv2_round in fv2_join.h). Bad rows or columns: 0x7FC0."""
import jax, jax.numpy as jnp
from jax import lax
I = jnp.int32
def _c(x, s): return jnp.broadcast_arrays(jnp.asarray(x, I), jnp.asarray(s, I))
def shl(x, s): return lax.shift_left(*_c(x, s))
def shr(x, s): return lax.shift_right_logical(*_c(x, s))
def sar(x, s): return lax.shift_right_arithmetic(*_c(x, s))
def blen(x): return 32 - lax.clz(x)                      # bit length of x >= 0 (0 for 0)
M16 = 0xFFFF

def xscale(xb):
    """xb (M, K) int32 holding bf16 bits -> e (M,), hi, lo (M, K) int8, bad (M,) bool: as fv2.xscale and fv2.split"""
    a = xb & 0x7FFF; mb = jnp.max(a, axis=-1); bad = mb >= 0x7F80
    def mant(b): E = shr(b, 7) & 255; return jnp.where(E > 0, 128 + (b & 127), b & 127)
    def ex(b): E = shr(b, 7) & 255; return jnp.where(E > 0, E - 134, -133)
    mm = mant(mb); L = blen(mm); e = ex(mb) + L - 15
    e = jnp.where(shl(mm, jnp.clip(15 - L, 0, 15)) > 32639, e + 1, e)
    e = jnp.where((mb == 0) | bad, 0, e)
    m = mant(xb); s = ex(xb) - e[:, None]; r = -s
    up = shl(m, jnp.clip(s, 0, 15)); rr = jnp.clip(r, 1, 8)
    q0 = shr(m, rr); rem = m & (shl(1, rr) - 1); half = shl(1, rr - 1)
    down = q0 + ((rem > half) | ((rem == half) & ((q0 & 1) == 1))).astype(I)
    q = jnp.where(m == 0, 0, jnp.where(s >= 0, up, jnp.where(r > 8, 0, down)))
    q = jnp.where((shr(xb, 15) & 1) == 1, -q, q); q = jnp.where(bad[:, None], 0, q)
    lo = ((q + 128) & 255) - 128; hi = sar(q - lo, 8)
    return e, hi.astype(jnp.int8), lo.astype(jnp.int8), bad

def products(hi, lo, qw):
    """two int8 products, int32 sums asked of the matrix unit: (M, K) x (N, K) -> (M, N) each"""
    d = lambda a: lax.dot_general(a, qw, (((1,), (1,)), ((), ())), preferred_element_type=I)
    return d(hi), d(lo)

def round_join(Sh, Sl, ms, E, spoil=None):
    """bf16 bits of (256 Sh + Sl) * ms * 2^E, rounded once (nearest, ties to even; subnormals on 2^-133; infinity beyond), as fv2_round. ms < 2^9, |Sh|, |Sl| < 2^31"""
    h0 = Sh & M16; h1 = sar(Sh, 16); l0 = Sl & M16; l1 = sar(Sl, 16)
    c0 = l0 + shl(h0 & 255, 8); c1 = l1 + shr(h0, 8) + shl(h1 & 255, 8); c2 = sar(h1, 8)      # T = c2 2^32 + c1 2^16 + c0
    c1 = c1 + sar(c0, 16); c0 = c0 & M16; c2 = c2 + sar(c1, 16); c1 = c1 & M16
    neg = c2 < 0
    n0 = 0x10000 - c0; n1 = (M16 - c1) + sar(n0, 16); n0 = n0 & M16; n2 = -c2 - 1 + sar(n1, 16); n1 = n1 & M16
    a0 = jnp.where(neg, n0, c0); a1 = jnp.where(neg, n1, c1); a2 = jnp.where(neg, n2, c2)     # |T| in limbs, a2 < 2^9
    p0 = a0 * ms; p1 = a1 * ms + sar(p0, 16); p0 = p0 & M16; p2 = a2 * ms + sar(p1, 16); p1 = p1 & M16; p3 = sar(p2, 16); p2 = p2 & M16
    P = (p0, p1, p2, p3)
    n = jnp.where(p3 > 0, 48 + blen(p3), jnp.where(p2 > 0, 32 + blen(p2), jnp.where(p1 > 0, 16 + blen(p1), blen(p0))))
    zero = n == 0
    t = E + n - 1; L = jnp.maximum(t - 7, -133); sh = L - E
    exact = shl(p0, jnp.clip(-sh, 0, 8))                                                    # sh <= 0: then |P| < 2^8
    def limb(i): return jnp.select([i == 0, i == 1, i == 2, i == 3], list(P), 0)
    s1 = jnp.clip(sh, 1, 64); i = shr(s1, 4); off = s1 & 15
    q = (shr(limb(i), off) | shl(limb(i + 1), 16 - off)) & 0x1FF                             # a >> sh (< 2^9)
    g = s1 - 1; gi = shr(g, 4); go = g & 15; guard = (shr(limb(gi), go) & 1) == 1
    below = jnp.zeros_like(p0, dtype=bool)
    for j in range(4): below = below | ((j < gi) & (P[j] != 0))
    below = below | ((limb(gi) & (shl(1, go) - 1)) != 0)
    if spoil == "no sticky": below = jnp.zeros_like(below)
    up = guard & (below | ((q & 1) == 1))
    m = jnp.where(sh <= 0, exact, jnp.where(sh >= 65, 0, q + up.astype(I)))
    big = m >= 256; m = jnp.where(big, shr(m, 1), m); L = jnp.where(big, L + 1, L)
    ex = L + 134
    bits = jnp.where(m < 128, m, jnp.where(ex >= 255, 0x7F80, shl(ex, 7) | (m - 128)))
    bits = jnp.where(m == 0, 0, bits) | shl(neg.astype(I), 15)
    return jnp.where(zero, 0, bits)

def linear(xb, qw, ms, k, bw, spoil=None):
    """fv2.linear: xb (M, K) bf16 bits in int32; qw (N, K) int8; ms, k (N,) int32; bw (N,) bool -> (M, N) bf16 bits in int32"""
    e, hi, lo, bx = xscale(xb)
    if spoil == "e off by one": e = e + 1; hi, lo = hi, lo
    Sh, Sl = products(hi, lo, qw)
    o = round_join(Sh, Sl, ms[None, :], e[:, None] + k[None, :], spoil if spoil == "no sticky" else None)
    return jnp.where(bx[:, None] | bw[None, :], 0x7FC0, o)
