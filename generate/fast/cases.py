"""Inputs with their right answers, from exact fractions; nothing of our kernels is used. usage: cases.py N SEED > file
One case a line: K, then x_k y_k for each k, then the 16 bits of the answer."""
import sys, random
from fractions import Fraction as F
def val(a):
    e, f = a >> 7 & 255, a & 127; m = F(f) * F(2) ** -133 if e == 0 else F(128 + f) * F(2) ** (e - 134)
    return -m if a >> 15 else m
POS = [val(i) for i in range(32640)]                       # every size that is not infinite, in order
def round_(z):                                             # nearest by search in the list of all numbers, not by cutting bits
    s = 0x8000 if z < 0 else 0; z = abs(z)
    if z >= F(2) ** 128 - F(2) ** 119: return s | 0x7f80
    lo, hi = 0, 32639
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if POS[mid] <= z: lo = mid
        else: hi = mid - 1
    if lo == 32639: return s | lo
    a, b = z - POS[lo], POS[lo + 1] - z
    return s | (lo if a < b or (a == b and lo % 2 == 0) else lo + 1)
def answer(xs, ys):
    nan = pi = ni = False; z = F(0)
    for a, b in zip(xs, ys):
        ia, ib = a >> 7 & 255 == 255, b >> 7 & 255 == 255
        if ia or ib:
            if (ia and a & 127) or (ib and b & 127) or a & 0x7fff == 0 or b & 0x7fff == 0: nan = True
            elif (a ^ b) >> 15: ni = True
            else: pi = True
        else: z += val(a) * val(b)
    if nan or (pi and ni): return 0x7fc0
    if pi: return 0x7f80
    if ni: return 0xff80
    return round_(z)
def pick(R, kind):
    s = R.getrandbits(1) << 15
    if kind == 'any': return R.getrandbits(16)
    if kind == 'mid': return s | R.randint(120, 134) << 7 | R.getrandbits(7)
    if kind == 'sub': return s | R.choice([0, 0, 1, 2, R.randint(0, 60)]) << 7 | R.getrandbits(7)
    if kind == 'big': return s | R.randint(180, 254) << 7 | R.getrandbits(7)
    if kind == 'edge': return s | R.choice([0, 1, 127, 128, 129, 255, 0x3f80, 0x3f81, 0x7f7f, 0x7f7e, 0x7f00, 0x4000, 0x3f00])
    if kind == 'spec': return s | R.choice([0x7f80, 0x7fc0, 0x7f81, 0, 0x3f80, 0x4123, 1])
def case(R):
    kind = R.choice(['any', 'mid', 'mid', 'sub', 'big', 'edge', 'spec', 'zero', 'tie', 'tie', 'cancel', 'tiny', 'over'])
    K = R.choice([1, 1, 2, 3, 4, 8, 17, 40])
    if kind == 'zero': return [R.choice([0, 0x8000]) for _ in range(K)], [R.choice([0, 0x8000, 0x3f80, 0xbf80, 1]) for _ in range(K)]
    if kind == 'tie':                                      # a number, half of its last place, and perhaps the smallest step beside it
        a = R.getrandbits(1) << 15 | R.randint(10, 250) << 7 | R.getrandbits(7); h = (a >> 7 & 255) - 8
        xs, ys = [a, (a & 0x8000 if R.random() < .8 else R.getrandbits(1) << 15) | max(h, 1) << 7], [0x3f80, 0x3f80]
        if R.random() < .5: xs.append(R.getrandbits(1) << 15 | 1); ys.append(R.choice([1, 0x3f80, 0x0080]))
        p = list(range(len(xs))); R.shuffle(p); return [xs[i] for i in p], [ys[i] for i in p]
    if kind == 'tiny': return [R.getrandbits(1) << 15 | R.choice([R.randint(1, 300), R.randint(1, 60) << 7]) for _ in range(K)], [R.getrandbits(1) << 15 | R.choice([0x3f00, 0x3e80, 0x3f40, R.randint(0, 0x3f80)]) for _ in range(K)]
    if kind == 'over': return [R.choice([0x7f7f, 0x7f7e, 0x7f00, 0xff7f]), 0x7f7f, R.getrandbits(1) << 15 | 1], [0x3f80, R.choice([0x3b80, 0x3b7f, 0xbb80, 0x3b81]), R.choice([0, 1])]
    if kind == 'cancel':
        xs, ys = [pick(R, 'mid') for _ in range(K)], [pick(R, 'mid') for _ in range(K)]; n = R.randint(0, 3)
        q = xs + [x ^ 0x8000 for x in xs] + [pick(R, 'sub') for _ in range(n)], ys + ys + [pick(R, 'mid') for _ in range(n)]
        p = list(range(len(q[0]))); R.shuffle(p); return [q[0][i] for i in p], [q[1][i] for i in p]
    return [pick(R, kind) for _ in range(K)], [pick(R, kind) for _ in range(K)]
if __name__ == '__main__':
    R = random.Random(int(sys.argv[2]))
    for _ in range(int(sys.argv[1])):
        x, y = case(R); print(len(x), *(v for p in zip(x, y) for v in p), answer(x, y))
