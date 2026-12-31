"""Writes machine_bits.txt: questions for a new GPU, the right bits, and the bits a typical fault would give.
All answers come from whole numbers and fractions in Python, never from the arithmetic of a processor. usage: machine_bits.py > machine_bits.txt
Line: item | operation | a b c (bits, hex) | right | wrong.   "nan": any NaN is right, because makers may choose its bits."""
import random
from fractions import Fraction as F
from math import isqrt
R = random.Random(20261230); FMT = {32: (24, -149, 128), 64: (53, -1074, 1024)}; OUT = []
def two(e): return F(2) ** e
def val(b, w):
    p, lo, hi = FMT[w]; s = -1 if b >> (w - 1) else 1; e = b >> (p - 1) & ((1 << (w - p)) - 1); m = b & ((1 << (p - 1)) - 1); assert e < (1 << (w - p)) - 1
    return s * (m if e == 0 else m + (1 << (p - 1))) * two(lo + max(e, 1) - 1)
def place(x, w):
    p, lo, _ = FMT[w]; x = abs(x); e = x.numerator.bit_length() - x.denominator.bit_length()
    while two(e) > x: e -= 1
    while two(e + 1) <= x: e += 1
    return max(e - p + 1, lo)
def enc(k, q, s, w):
    p, lo, hi = FMT[w]
    if k == 1 << p: k >>= 1; q += 1
    sign = (1 << (w - 1)) if s else 0
    if k == 0: return sign
    if k * two(q) >= two(hi): return sign | ((1 << (w - p)) - 1) << (p - 1)
    return sign | (k if k < 1 << (p - 1) else (q - lo + 1 << (p - 1)) + k - (1 << (p - 1)))
def rnd(x, w, how="even", neg=False):
    x = F(x)
    if x == 0: return enc(0, 0, neg, w)
    s, x = x < 0, abs(x); q = place(x, w); y = x / two(q); k = y.numerator // y.denominator; r = y - k
    up = {"even": r > F(1, 2) or (r == F(1, 2) and k & 1), "down": False, "up": r > 0, "tie wrong": r > F(1, 2) or (r == F(1, 2) and not k & 1)}[how]
    return enc(k + up, q, s, w)
def tie(x, w): y = abs(x) / two(place(x, w)); return y - y.numerator // y.denominator
def put(item, op, a, b, c, right, wrong):
    assert right != wrong, (item, op, a, b, c); OUT.append(f"{item}|{op}|{a:x} {b:x} {c:x}|{right if right == 'nan' else f'{right:x}'}|{wrong if wrong == 'nan' else f'{wrong:x}'}")
def rand(w, lo, hi):      # a random number with exponent from lo to hi
    p = FMT[w][0]; return R.choice((-1, 1)) * F(R.randrange(1 << (p - 1), 1 << p)) * two(R.randint(lo, hi) - p + 1)
for w in (32, 64):
    p, lo, hi = FMT[w]; n = f", fp{w}"; tiny = two(lo); normal = two(lo + p - 1); E = lambda x: rnd(x, w); f = "f" if w == 32 else "d"
    neg0 = 1 << (w - 1)
    # 1 subnormal numbers
    it = "subnormal numbers" + n
    for a, b in [(normal, F(1, 2)), (normal, -F(1, 2)), (tiny, F(1)), (tiny * 3, F(5)), (normal - tiny, F(1)), (tiny, two(p + 20))]: put(it, f + "mul", E(a), E(b), 0, E(a * b), neg0 if a * b < 0 else 0)
    for a, b in [(normal * F(3, 2), -normal), (-normal * F(3, 2), normal), (tiny, tiny), (-tiny, -tiny), (normal - tiny, -tiny)]: put(it, f + "add", E(a), E(b), 0, E(a + b), neg0 if a + b < 0 else 0)
    for a, b in [(normal, F(2)), (tiny * 5, F(1, 7) * 0 + 1), (normal * 3, F(8))]: put(it, f + "div", E(a), E(b), 0, E(a / b), 0)
    for _ in range(40):
        h = (lo + p - 1) // 2; a, b = rand(w, h - 8, h), rand(w, h - 8, h - 1); r = E(a * b)
        if r not in (0, neg0) and abs(a * b) < normal * F(9, 10): put(it, f + "mul", E(a), E(b), 0, r, neg0 if a * b < 0 else 0)
    # 2 a * b + c written apart, and fma
    m = 0
    while m < 40:
        a, b = rand(w, -5, 5), rand(w, -5, 5); q = val(E(a * b), w); c = -q if m % 2 else rand(w, -8, 8); apart, once = E(q + c), E(a * b + c)
        if q + c == 0: apart = 0      # x - x is +0
        if apart == once: continue
        put("a * b + c is not joined" + n, f + "muladd", E(a), E(b), E(c), apart, once); put("a * b - c is not joined" + n, f + "mulsub", E(a), E(b), E(-c), apart, once); put("fma rounds once" + n, f + "fma", E(a), E(b), E(c), once, apart); m += 1
    # 3 ties: to the even neighbour, so sometimes down and sometimes up; and just beside a tie
    it = "ties of sums" + n; u = two(1 - p)
    for s in (1, -1):
        for k in (0, 1, 2, 3, (1 << (p - 1)) - 1, (1 << (p - 1)) - 2, *[R.randrange(1 << (p - 1)) for _ in range(6)]):
            a = 1 + k * u
            for d in (F(1, 2), F(1, 2) - two(-p), F(1, 2) + two(-p + 1)): put(it, f + "add", E(s * a), E(s * d * u), 0, E(s * (a + d * u)), rnd(s * (a + d * u), w, "tie wrong" if d == F(1, 2) else "up" if d < F(1, 2) else "down"))
    it = "ties of products" + n; got = {}
    while len(got) < 4 or min(got.values()) < 6:
        j = p // 2 + 1; a, b = R.randrange(1 << (j - 1), 1 << j) | 1, R.randrange(1 << (p - j), 1 << (p + 1 - j)) | 1
        if (a * b).bit_length() != p + 1: continue
        s = R.choice((1, -1)); up = a * b >> 1 & 1; assert tie(F(a * b), w) == F(1, 2)
        if got.get((s, up), 0) < 6: got[s, up] = got.get((s, up), 0) + 1; put(it, f + "mul", E(F(s * a)), E(F(b)), 0, E(F(s * a * b)), rnd(F(s * a * b), w, "tie wrong"))
    # 4 quotients and square roots: the ones closest to a tie out of many
    c = []
    for _ in range(20000): a, b = rand(w, 0, 0), rand(w, 0, 0); c.append((abs(tie(a / b, w) - F(1, 2)), a, b))
    for d, a, b in sorted(c)[:40]: put("quotients" + n, f + "div", E(a), E(b), 0, E(a / b), rnd(a / b, w, "down" if tie(a / b, w) > F(1, 2) else "up"))
    c = []
    for _ in range(20000):
        a = abs(rand(w, 0, 1)); g = 200; x = F(isqrt(int(a * two(2 * g))), 1) / two(g)      # sqrt, cut off far below the last place
        if x * x == a: continue
        x += two(-g - 1); c.append((abs(tie(x, w) - F(1, 2)), a, x))
    for d, a, x in sorted(c)[:40]: put("square roots" + n, f + "sqrt", E(a), 0, 0, E(x), rnd(x, w, "down" if tie(x, w) > F(1, 2) else "up"))
    for k in (4, 9, 1 << 20, F(1, 4)): put("square roots" + n, f + "sqrt", E(F(k)), 0, 0, E(F(isqrt(int(k * 4)), 2)), E(F(isqrt(int(k * 4)), 2)) - 1)
    # 6 infinity, NaN, -0
    it = "infinity, NaN, -0" + n; inf = enc(1 << (p - 1), hi, False, w); ninf = inf | neg0; big = inf - 1; nan = inf | 1 << (p - 2); one = E(F(1)); half = E(two(hi - p - 1))
    for op, a, b, right, wrong in [("mul", big, E(F(2)), inf, big), ("mul", big | neg0, E(F(2)), ninf, big | neg0), ("add", big, half, inf, big), ("add", big, half - 1, big, inf), ("add", inf, ninf, "nan", 0), ("mul", 0, inf, "nan", 0), ("div", 0, 0, "nan", 0),
        ("add", nan, one, "nan", one), ("mul", nan, 0, "nan", 0), ("add", inf, one | neg0, inf, big), ("div", one, 0, inf, 0), ("div", one, neg0, ninf, inf), ("div", one, inf, 0, neg0), ("add", neg0, neg0, neg0, 0), ("add", neg0, 0, 0, neg0), ("add", one, one | neg0, 0, neg0),
        ("mul", neg0, one, neg0, 0), ("mul", 0, one | neg0, neg0, 0), ("sqrt", neg0, 0, neg0, 0), ("sqrt", one | neg0, 0, "nan", 0), ("sqrt", inf, 0, inf, big), ("eq", nan, nan, 0, 1), ("lt", nan, one, 0, 1), ("eq", neg0, 0, 1, 0), ("lt", neg0, 0, 0, 1), ("lt", ninf, big | neg0, 1, 0)]: put(it, f + op, a, b, 0, right, wrong)
# 3b fp64 to fp32
D = lambda x: rnd(x, 64); it = "fp64 to fp32"; e64 = two(-52)
for s in (1, -1):
    for k in (0, 1, 2, 3, (1 << 23) - 1, (1 << 23) - 2, *[R.randrange(1 << 23) for _ in range(6)]):
        x = 1 + k * two(-23) + two(-24)
        for y in (x, x - e64, x + e64): put(it, "d2f", D(s * y), 0, 0, rnd(s * y, 32), rnd(s * y, 32, "tie wrong" if y == x else "up" if y < x else "down"))
    top = two(128) - two(103)
    for y, wrong in ((top, "down"), (top - two(75), "up"), (two(-150), "up"), (two(-150) * (1 + e64), "down"), (3 * two(-150), "down"), (5 * two(-150), "up"), (two(-126) - two(-150), "down")): put(it, "d2f", D(s * y), 0, 0, rnd(s * y, 32, neg=s < 0), rnd(s * y, 32, wrong))
I, NI, NA = 0x7ff << 52, 0xfff << 52, 0x7ff8 << 48
for a, r, z in ((I, 0x7f800000, 0x7f7fffff), (NI, 0xff800000, 0xff7fffff), (NA, "nan", 0), (1 << 63, 1 << 31, 0)): put(it, "d2f", a, 0, 0, r, z)
# 5 whole numbers
M = (1 << 64) - 1; sg = lambda x: x - (1 << 64) if x >> 63 else x; H = [M, 1 << 63, 1 << 32, (1 << 32) - 1, 3, (1 << 63) - 1, *[R.getrandbits(64) for _ in range(14)]]
cut = lambda a, b: ((a >> 32) * (b >> 32) + ((a >> 32) * (b & 0xffffffff) >> 32) + ((a & 0xffffffff) * (b >> 32) >> 32)) & M      # forgets what is carried from the lower half
for a in H:
    for b in H[:12]:
        r = a * b >> 64; put("whole numbers: upper half of 64 x 64 bits", "mulhi", a, b, 0, r, cut(a, b) if cut(a, b) != r else r ^ 1)
    b = H[-1]; put("whole numbers: lower half of 64 x 64 bits", "mullo", a, b, 0, a * b & M, (a * b & 0xffffffff) if a * b & M != a * b & 0xffffffff else a * b & M ^ 1)
    for k in (0, 1, 31, 32, 33, 63):
        for op, r, z in (("shl", a << k & M, (a & 0xffffffff) << (k & 31) & 0xffffffff), ("shr", a >> k, (a & 0xffffffff) >> (k & 31)), ("sar", (sg(a) >> k) & M, a >> k)): put("whole numbers: shifts", op, a, k, 0, r, z if z != r else r ^ 1)
for k in range(64):
    for a in {1 << k, (1 << k + 1) - 1, 1 << k | R.getrandbits(k) if k else 1}: put("whole numbers: place of the first 1", "clz", a, 0, 0, 63 - k, 64 - k)
for a in ((1 << 53) + 1, (1 << 53) + 3, M, (1 << 63) + (1 << 10), (1 << 63) + 3 * (1 << 10), *[R.getrandbits(64) | 1 << 63 for _ in range(6)]):
    r = D(F(a)); put("whole numbers to fp64", "u2d", a, 0, 0, r, D(F(a)) ^ 1); s = sg(a); put("whole numbers to fp64", "i2d", a, 0, 0, D(F(s)), D(F(s)) ^ 1)
print("\n".join(OUT))
