"""Inputs for which the sum of a joined kernel is wrong by nearly as much as its bound allows, and how many of them a kernel with a smaller bound answers wrongly. No card, no result of a card: reads only its own numbers. usage: worst_joined.py > worst_joined.txt
x = 1 everywhere, so the products are the numbers of the row. Thread 0 adds 1, 2^-8 (together the middle between two bf16 numbers) and a step D u away from the middle; then every addition, in its own loop and in the halvings, loses half of the last place, u. All lost parts together are more than D u: the exact sum lies on the other side of the middle.
u = 2^-24: against the first stage in fp32; u = 2^-53: against the stage in fp64. The kernel is followed number by number: 8 numbers of a thread at once, products and sizes in fp32, sums in fp32 or fp64, the tree, both bounds. A place that no stage decides goes to the exact routine: right.
Lines: ROW set K T answer index:bits ... | EXPECT way stage factor set number-wrong"""
import math, struct, sys
import numpy as np
from fractions import Fraction as F
f32 = np.float32; FACTORS = ("1.0", "0.98", "0.9", "0.5", "0.1", "1e-30")
SHAPES = [(32, 1024), (32, 2048), (64, 1024), (64, 4096), (128, 2048), (256, 4096), (32, 8192), (32, 29984), (64, 59968), (128, 119936)]
def b16(v):      # exact, once, to the even one: a fraction to the bits of a bf16 number (all our numbers are normal)
    a = abs(v); e = math.frexp(float(a))[1] - 1
    while F(2) ** e > a: e -= 1
    while F(2) ** (e + 1) <= a: e += 1
    n = round(a / F(2) ** (e - 7))
    if n == 256: n, e = 128, e + 1
    assert -126 <= e <= 127; return (v < 0) << 15 | (e + 127) << 7 | n - 128
def val(b): return (-1 if b >> 15 else 1) * F(128 + (b & 127), 128) * F(2) ** ((b >> 7 & 255) - 127)
def mine(K, T, t): G = K // 8; return [8 * g + i for g in range(t, G, T) for i in range(8)] + list(range(8 * G + t, K, T))
def row(K, T, k, side, sign, scale):
    own = mine(K, T, 0); lg = int(math.log2(T)); E = len(own) - 3 + lg; D = 4 * ((E - 1) // 4); u = F(1, 2 ** k)
    while D >> 2 > 255 and (D >> 2) % 2 ** ((D >> 2).bit_length() - 8): D -= 4
    v = {own[0]: F(1), own[1]: F(1, 256), own[2]: -side * D * u}; v.update({i: side * u for i in own[3:]}); v.update({mine(K, T, 1 << d)[0]: side * u for d in range(lg)})
    r = {i: b16(q * sign * F(2) ** scale) for i, q in v.items()}; assert all(val(b) == v[i] * sign * F(2) ** scale for i, b in r.items())
    z = sum(val(b) for b in r.values()); assert (z - sign * F(257, 256) * F(2) ** scale) * sign * side > 0; return r, b16(z)
def tree(a, T):
    a = list(a); d = T // 2
    while d:
        for t in range(d): a[t] = a[t] + a[t + d]
        d //= 2
    return a[0]
def follow(r, K, T, way, f1, f2):
    hops = K // T + 9 + int(math.log2(T)); size = lambda z, n: float(z) * (1 + 2.0 ** -12) + n * 2.0 ** -90; two = lambda s, e: (b16(F(s - e)), b16(F(s + e))); near = []
    P, Q = [[f32(r and float(val(r[i]))) for i in mine(K, T, t) if i in r] for t in range(T)], []
    def add(L, zero):
        for p in L: zero = zero + type(zero)(p)
        return zero
    Z = [add([abs(p) for p in L], f32(0)) for L in P]
    if way == 3:
        s, z = tree([add(L, f32(0)) for L in P], T), tree(Z, T); e = f1 * 1.01 * float(hops + 4) * 2.0 ** -24 * size(z, K); a, b = two(float(s), e)
        if a == b: return a
    s, a = tree([add(L, 0.0) for L in P], T), tree([size(z, 9 + K // T) for z in Z], T); e = f2 * (1.01 * float(hops + 4) * 2.0 ** -53 * a); a, b = two(s, e)
    return a if a == b else None
if __name__ == "__main__":
    np.seterr(all="raise"); R = {k: [(K, T, *row(K, T, k, side, sign, scale)) for T, K in SHAPES for side in (1, -1) for sign in (1, -1) for scale in (0, -40)] for k in (24, 53)}
    for k, L in R.items():
        for K, T, r, a in L: print("ROW", k, K, T, a, *(f"{i}:{b}" for i, b in sorted(r.items())))
    for way, stage in ((2, 64), (3, 32), (3, 64)):
        for f in FACTORS:
            for k, L in R.items(): w = [follow(r, K, T, way, float(f) if stage == 32 else 1.0, float(f) if stage == 64 else 1.0) not in (None, a) for K, T, r, a in L]; print("EXPECT", way, stage, f, k, sum(w))
