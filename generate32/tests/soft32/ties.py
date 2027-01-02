"""Rows whose softmax hits the ties: w_0 = e_0 / t on, just above and just below a bf16 midpoint, just above an fp64 midpoint
(where a dropped sticky bit of the quotient shows), t one fp64 step away from a bf16 change, and the exact sum of the e on,
just above and just below an fp64 midpoint, with both parities of the lower neighbour. Every row has its largest score 0, so
e_i = exp(s_i) and e = 1 for the largest. usage: ties.py SEED OUT.pt  (builds the rows and saves them; run.py compares)"""
import ctypes, math, os, random, struct, sys
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
ref = ctypes.CDLL(os.path.join(HERE, "libref2.so")); ref.ref_exp.restype = ctypes.c_float; ref.ref_exp.argtypes = [ctypes.c_float]

def fbits(x): return struct.unpack("<I", struct.pack("<f", x))[0]
def ffrom(b): return struct.unpack("<f", struct.pack("<I", b))[0]
def dbits(x): return struct.unpack("<Q", struct.pack("<d", x))[0]
def dfrom(b): return struct.unpack("<d", struct.pack("<Q", b))[0]
def ex(s): return ref.ref_exp(ctypes.c_float(s))            # s a float that is an fp32 number
def negf(mag): return ffrom(mag | 0x80000000)               # -float with magnitude bits mag

def largest_le(r):
    """the largest fp32 s <= 0 with exp(s) <= r (r > 0 a Fraction): exp is nondecreasing"""
    if r >= 1: return 0.0
    lo, hi = 0, fbits(110.0)                                  # exp(-110) = 0 < r ; find smallest mag with exp(-mag) <= r
    while lo < hi:
        mid = (lo + hi) // 2
        if F(ex(negf(mid))) <= r: hi = mid
        else: lo = mid + 1
    return negf(lo)

def ulp64(t): return dfrom(dbits(t) + 1) - t

def bf16_of(x):
    """x a Fraction > 0, normal bf16 range: nearest bf16, half to even, as its 16 bits"""
    k = math.floor(math.log2(x));
    while F(2) ** k > x: k -= 1
    while F(2) ** (k + 1) <= x: k += 1
    q = x * F(2) ** (7 - k); n = q.numerator // q.denominator; r = q - n
    if r > F(1, 2) or (r == F(1, 2) and n % 2 == 1): n += 1
    if n == 256: n = 128; k += 1
    return ((k + 127) << 7) | (n - 128)

def w_true(e0, t): return bf16_of(F(float(F(e0) / F(t))))   # float(Fraction) is rounded once, half to even

def w_prog(e0, t, sticky=True):
    """soft_w.c as printed (sticky=True) or with the remainder left out of the sticky bit (s4)"""
    E = fbits(e0); A = (E & 0x7fffff) | (0x800000 if E >> 23 else 0); sE = (E >> 23) - 1 if E >> 23 else 0
    tt = dbits(t); T = (tt & (2**52 - 1)) | 2**52; c = (tt >> 52) - 1
    if A == 0: return 0
    lg = A.bit_length() - 1; X = A << (52 - lg); Q, R = divmod(X << 60, T)
    h = Q >> 60; p = 7 + h
    up = ((Q >> (p - 1)) & 1) and (((Q >> p) & 1) or (Q & ((1 << (p - 1)) - 1)) != 0 or (sticky and R != 0))
    mB = ((h + sE + lg + 1894 - c) << 52) + (Q >> p) + int(bool(up))
    qb = (mB & (2**52 - 1)) | 2**52; kb = (mB >> 52) - 1; p2 = 941 - kb if kb < 896 else 45
    up2 = ((qb >> (p2 - 1)) & 1) and (((qb >> p2) & 1) or (qb & ((1 << (p2 - 1)) - 1)) != 0)
    return min(((p2 + kb - 941) << 7) + (qb >> p2) + int(bool(up2)), 32640)

def realize(e0s, t, lim=12):
    """scores with largest 0: the given exp outputs (their scores), one 0, as many 0 as needed, then greedy smaller ones, so that
    the exact sum rounds to t (the rest left is below a quarter step of t and not a tie). None if that fails."""
    s = [x for x, _ in e0s] + [0.0]; S = sum((F(e) for _, e in e0s), F(1))
    rest = F(t) - S
    if rest < 0: return None
    while rest >= 1 and len(s) < 2048: s.append(0.0); rest -= 1
    u = F(min(ulp64(t), t - dfrom(dbits(t) - 1)))
    for _ in range(lim):
        if rest < u / 4: break
        x = largest_le(rest); e = F(ex(x))
        if e == 0: break
        s.append(x); rest -= e
    S = sum((F(ex(x)) for x in s), F(0))
    return s if float(S) == t and len(s) <= 2048 else None

def main():
    seed = int(sys.argv[1]); out = sys.argv[2]; rnd = random.Random(seed)
    rows, kinds = [], []
    def add(s, kind): rows.append(s); kinds.append(kind)
    # 1. w_0 just above an fp64 midpoint whose lower neighbour is a bf16 midpoint M (lower bf16 neighbour even): s4 differs
    n4 = 0; tries = 0
    while n4 < 60 and tries < 400000:
        tries += 1
        s0 = -rnd.uniform(0.02, 2.5); s0 = ffrom(fbits(s0) & 0xffffffff); e0 = ex(s0)
        k = rnd.randint(-6, -1); j = 2 * rnd.randint(0, 63)
        M = F(256 + 2 * j + 1, 256) * F(2) ** k
        if not (F(e0) / 64 < M < F(e0) / (1 + F(e0))): continue
        u = F(2) ** (k - 52); qs = M + u / 2 + u / 1024
        tc = float(F(e0) / qs)
        for d in range(-3, 4):
            t = dfrom(dbits(tc) + d)
            if w_prog(e0, t) != w_prog(e0, t, sticky=False):
                s = realize([(s0, F(e0))], t)
                if s: add(s, "quotient just above an fp64 midpoint (s4 differs)"); n4 += 1
                break
    print(f"s4 rows {n4} after {tries} tries", file=sys.stderr)
    # 2. w_0 on, just above and just below a bf16 midpoint; t one fp64 step from a bf16 change (s5 differs)
    n5 = {"on": 0, "above": 0, "below": 0}; tries = 0
    while min(n5.values()) < 40 and tries < 400000:
        tries += 1
        s0 = -rnd.uniform(0.02, 2.5); e0 = ex(s0)
        k = rnd.randint(-6, -1); j = rnd.randint(0, 127)
        M = F(256 + 2 * j + 1, 256) * F(2) ** k
        if not (F(e0) / 64 < M < F(e0) / (1 + F(e0))): continue
        tM = F(e0) / M; tc = float(tM)
        for d in range(-2, 3):
            t = dfrom(dbits(tc) + d); q = F(e0) / F(t)
            where = "on" if q == M else "above" if q > M else "below"
            if abs(q - M) > M * F(2) ** -50 or n5[where] >= 40: continue
            if where != "on" and w_true(e0, t) == w_true(e0, dfrom(dbits(t) + 1)) and w_true(e0, t) == w_true(e0, dfrom(dbits(t) - 1)): continue
            s = realize([(s0, F(e0))], t)
            if s: add(s, f"quotient {where} a bf16 midpoint"); n5[where] += 1
    # exact quotients on a midpoint: t with few bits, e_0 = M t an exp output
    on = 0; tries = 0
    while on < 40 and tries < 200000:
        tries += 1
        t = float(rnd.choice([3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 24, 40])) * rnd.choice([1, 0.5, 0.25, 1.5])
        if t < 1.5: continue
        k = rnd.randint(-7, -1); j = rnd.randint(0, 127); M = F(256 + 2 * j + 1, 256) * F(2) ** k
        e0 = M * F(t)
        if not (0 < e0 < 1): continue
        if F(struct.unpack("<f", struct.pack("<f", float(e0)))[0]) != e0: continue
        g = largest_le(e0)                                           # the scores around log(e_0)
        hit = None
        for dm in range(-40, 41):
            x = negf(fbits(-g) + dm) if g < 0 else None
            if x is not None and F(ex(x)) == e0: hit = x; break
        if hit is None: continue
        if float(F(1) + e0) > t: continue
        s = realize([(hit, e0)], t)
        if s: add(s, "quotient exactly on a bf16 midpoint"); on += 1
    print(f"s5/bf16 rows {n5} exact-on {on}", file=sys.stderr)
    # 3. the exact sum on, just above and just below an fp64 midpoint, both parities: S = 1 + e_b + e_a
    ea = {}
    base = fbits(27.0)
    for dm in range(0, 380000, 3):
        x = negf(base + dm); e = F(ex(x))
        if F(2) ** -40 <= e < F(2) ** -39: ea.setdefault(((e % F(2) ** -52) / F(2) ** -63), x)
    half = 2 ** 10                                                    # 2^-53 in units 2^-63
    wanted = {"on": half, "just above": half + 1, "just below": half - 1, "2 above": half + 2, "2 below": half - 2}
    eb = []
    for dm in range(0, 400000, 97):
        x = negf(fbits(19.4) + dm); e = F(ex(x))
        if F(2) ** -29 <= e < F(2) ** -28: eb.append((x, e))
    par = {0: [b for b in eb if (b[1] / F(2) ** -52) % 2 == 0][:6], 1: [b for b in eb if (b[1] / F(2) ** -52) % 2 == 1][:6]}
    nsum = 0
    for name, r in wanted.items():
        if r not in ea: print(f"sum rows: residue {name} not found", file=sys.stderr); continue
        xa = ea[r]
        for p in (0, 1):
            for xb, e in par[p]:
                s = [0.0, xb, xa]; add(s, f"sum {name} an fp64 midpoint, lower neighbour parity {p}"); nsum += 1
                s2 = [xa, xb, -0.0]; add(s2, f"sum {name} an fp64 midpoint, lower neighbour parity {p}, largest -0, other order"); nsum += 1
    print(f"sum rows {nsum}", file=sys.stderr)
    import torch
    torch.save({"rows": rows, "kinds": kinds}, out)
    print(f"rows {len(rows)} saved to {out}", file=sys.stderr)

if __name__ == "__main__": main()
