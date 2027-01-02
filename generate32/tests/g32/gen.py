"""Cases and exact answers for the printed fp32 C functions.
Writes CASES.bin: for each case  kind K x[K] y[K] want_f32 want_b16  (all uint32, little endian).
kind: 0 general, 1 K=1 (a product), 2 K=2 with y = 1 (a sum), 3 K=1 with y = 1 (a conversion).
The answers are computed here with Python integers, independently of the C: the exact sum of the products in units 2^-298,
rounded once, half to even; -0 when every product is a zero of negative sign."""
import random, struct, sys

def dec(a):
    e = (a >> 23) & 255; f = a & 0x7fffff; s = a >> 31
    if e == 255: return ('nan' if f else 'inf', s, 0)
    size = f if e == 0 else (f | 0x800000) << (e - 1)
    return ('fin', s, -size if s else size)

def rnd(T, f, E):
    """T in units 2^-298 to a format with f fraction bits whose smallest number is 2^E units; sign bit at f+8"""
    S = f + 8; inf = 255 << f
    n = abs(T)
    q = max(E, n.bit_length() - (f + 1))
    m, rest = divmod(n, 1 << q)
    half = 1 << q >> 1
    if rest > half or (rest == half and m & 1): m += 1
    bits = (q - E) * (1 << f) + m
    if bits >= inf: bits = inf
    return bits | ((1 << S) if T < 0 else 0)

def answer(xs, ys, f, E):
    S = f + 8; inf = 255 << f; nanv = inf | (1 << (f - 1)); minf = inf | (1 << S)
    nan = p = m = False; T = 0; allneg0 = len(xs) > 0
    for a, b in zip(xs, ys):
        ka, sa, ua = dec(a); kb, sb, ub = dec(b)
        sg = sa ^ sb
        if ka == 'fin' and kb == 'fin':
            T += ua * ub
            if not (ua == 0 or ub == 0) or sg == 0: allneg0 = False
            continue
        allneg0 = False
        if ka == 'nan' or kb == 'nan' or (ka == 'inf' and kb == 'fin' and ub == 0) or (kb == 'inf' and ka == 'fin' and ua == 0): nan = True
        if sg: m = True
        else: p = True
    if nan or (p and m): return nanv
    if p: return inf
    if m: return minf
    if T == 0: return (1 << S) if allneg0 else 0
    return rnd(T, f, E)

R = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
def mk(s, e, f): return (s << 31) | (e << 23) | f
def pick():
    c = R.random()
    if c < 0.30: return R.getrandbits(32)
    if c < 0.45: return mk(R.getrandbits(1), R.choice([0, 0, 1, 2, 3]), R.getrandbits(23))          # subnormal, tiny
    if c < 0.55: return mk(R.getrandbits(1), R.choice([0, 255]), 0)                               # zeros, infinities
    if c < 0.60: return mk(R.getrandbits(1), 255, R.getrandbits(23) | 1)                          # NaN
    if c < 0.70: return mk(R.getrandbits(1), R.randint(200, 254), R.getrandbits(23))             # large: overflow
    if c < 0.80: return mk(R.getrandbits(1), R.randint(120, 134), R.getrandbits(23) & ~0xffff)   # few bits: ties
    return mk(R.getrandbits(1), R.randint(100, 154), R.getrandbits(23))
ONE = 0x3f800000
EDGE = [0x7f7fffff, 0x7f7ffffe, 0x7f7f8000, 0x7f7f7fff, 0x7f7f0000, 0x7f800000, 0x00800000, 0x007fffff, 0x00000001, 0x00008000, 0x00018000,
        0x3f800000, 0x3f800001, 0x3f808000, 0x3f818000, 0x34000000, 0x33800000, 0x7fc00000, 0x7f800001, 0x00000000]
def edge(): return R.choice(EDGE) ^ (R.getrandbits(1) << 31)

cases = []
def add(kind, xs, ys): cases.append((kind, xs, ys))
N = int(sys.argv[1])
for i in range(N):
    c = R.random()
    if c < 0.25: add(1, [pick()], [pick()])
    elif c < 0.45: add(2, [pick(), pick()], [ONE, ONE])
    elif c < 0.55: add(3, [pick()], [ONE])
    elif c < 0.62:                                         # a tie: x + half of its last place
        e = R.randint(2, 250); x = mk(R.getrandbits(1), e, R.getrandbits(23)); h = mk(R.getrandbits(1), e - 24 if e > 24 else 0, 0 if e > 24 else 1 << (e - 2) if e > 1 else 0)
        add(0, [x, h], [ONE, ONE])
    elif c < 0.70:                                         # cancellation
        x = pick(); y = pick(); k = R.randint(1, 6); xs = [x, x ^ (1 << 31)] + [pick() for _ in range(k)]; ys = [y, y] + [pick() for _ in range(k)]
        add(0, xs, ys)
    elif c < 0.72:                                         # all zeros
        k = R.randint(1, 5); add(0, [mk(R.getrandbits(1), 0, 0) for _ in range(k)], [mk(R.getrandbits(1), 0, R.choice([0, 0, 5])) for _ in range(k)])
    elif c < 0.80:                                         # the largest and smallest numbers, near overflow and underflow
        k = R.choice([1, 1, 2, 3]); kind = 3 if k == 1 and R.random() < 0.3 else 0
        add(kind, [edge() for _ in range(k)], [ONE if kind == 3 else R.choice([ONE, ONE, edge(), pick()]) for _ in range(k)])
    elif c < 0.98:
        k = R.randint(0, 16); add(0, [pick() for _ in range(k)], [pick() for _ in range(k)])
    else:
        k = R.randint(100, 3000); add(0, [pick() for _ in range(k)], [pick() for _ in range(k)])
with open(sys.argv[3] if len(sys.argv) > 3 else 'CASES.bin', 'wb') as fo:
    for kind, xs, ys in cases:
        fo.write(struct.pack('<II', kind, len(xs)))
        fo.write(struct.pack('<%dI' % len(xs), *xs)); fo.write(struct.pack('<%dI' % len(ys), *ys))
        fo.write(struct.pack('<II', answer(xs, ys, 23, 149), answer(xs, ys, 7, 165)))
print('cases', len(cases), 'products', sum(len(c[1]) for c in cases), 'kinds', [sum(1 for c in cases if c[0] == k) for k in range(4)])
