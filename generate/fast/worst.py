"""Inputs for which the fp64 sum of the fast kernel is wrong by nearly as much as its bound allows, with right answers from exact fractions (cases.py).
Thread 0 adds 1, 2^-8 (together the middle between two bf16 numbers) and a small step D away from the middle; then every addition, in its own loop and in the
eight halvings, loses exactly half of the last place. The lost parts together are more than D: the exact sum lies on the other side of the middle.
usage: worst.py > file      prints to stderr how near each case comes to the bound"""
import sys
from fractions import Fraction as F
from cases import answer, val
def fl(v):                                                 # a power of two or a small whole number times one, as bf16
    s = 0x8000 if v < 0 else 0; v = abs(v); e = 0
    while v >= 2: v /= 2; e += 1
    while v < 1: v *= 2; e -= 1
    f = (v - 1) * 128; assert f.denominator == 1 and -126 <= e <= 127; return s | (e + 127) << 7 | int(f)
u = F(1, 2 ** 53)
def case(T, side, sign, scale):
    K = 256 * T - 100; E = T - 3 + 8; D = 4 * ((E - 1) // 4); ab = None
    while ab is None:
        ab = next(((a, D // 4 // a) for a in range(1, 256) if D // 4 % a == 0 and D // 4 // a < 256), None)
        if ab is None: D -= 4
    x, y = [0] * K, [0x3f80] * K; put = lambda k, a, b: (x.__setitem__(k, fl(sign * a * F(2) ** scale)), y.__setitem__(k, fl(b)))
    put(0, F(1), F(1)); put(256, F(1, 256), F(1)); put(512, -side * F(ab[0]) * F(1, 2 ** 26), F(ab[1]) * F(1, 2 ** 25))      # D u = ab 4 2^-53 = ab 2^-51
    for j in range(3, T): put(256 * j, side * u * 2 ** 20, F(1, 2 ** 20))
    for d in (128, 64, 32, 16, 8, 4, 2, 1): put(d, side * u * 2 ** 20, F(1, 2 ** 20))
    s = 0.0; a = 0.0
    for k in range(0, K, 256): p = float(val(x[k]) * val(y[k])); s += p; a += abs(p)
    for d in (128, 64, 32, 16, 8, 4, 2, 1): p = float(val(x[d]) * val(y[d])); s += p; a += abs(p)
    z = sum((val(p) * val(q) for p, q in zip(x, y) if p), F(0)); err = abs(F(s) - z); mid = F(257, 256) * F(2) ** scale * sign
    bound = 1.01 * ((K + 255) // 256 + 12) * 2.0 ** -53 * a
    assert (F(s) - mid) * (z - mid) < 0 and err < F(bound), (T, side, sign)
    print(f"T {T} K {K} side {side} sign {sign} scale {scale}: error {float(err / F(bound)):.4f} of the bound; noticed if 1.01 becomes less than {float(1.01 * float(abs(F(s) - mid)) / bound):.4f}", file=sys.stderr)
    print(K, *(v for p in zip(x, y) for v in p), answer(x, y))
if __name__ == "__main__":
    for T in (4, 5, 8, 12, 16, 33, 64, 200, 1000):
        for side in (1, -1):
            for sign in (1, -1): case(T, side, sign, 0 if T % 2 else 40 if T == 8 else -60)
    for side in (1, -1):
        for sign in (1, -1): case(4096, side, sign, 0)
