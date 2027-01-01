"""Tests of fv2 (stage3/fv2.py) against exact fractions; the two-int8-product way against the one-sum way; spoilt versions. usage: test_fv2.py"""
import random, sys, torch
from fractions import Fraction as Fr
import fv2
import fv1
# from test_fv1 (copied: importing it would run its tests and end the process)
def ref_round(v):      # an exact fraction to bf16, ties to even, with subnormals; by search on the grid
    if v == 0: return 0.0
    s = -1 if v < 0 else 1; a = abs(v); e = a.numerator.bit_length() - a.denominator.bit_length()
    while Fr(2) ** e > a: e -= 1
    while Fr(2) ** (e + 1) <= a: e += 1
    L = max(e - 7, -133); u = Fr(2) ** L; q = a / u; f = q.numerator // q.denominator; r = q - f
    f = f + (1 if r > Fr(1, 2) or (r == Fr(1, 2) and f % 2 == 1) else 0); x = f * u
    if x > Fr(fv1.BF16_MAX): return s * float("inf")
    return s * float(x) if x else (-0.0 if s < 0 else 0.0)
def same(a, b): a = a.double(); b = b.double(); return ((a == b) & (torch.signbit(a) == torch.signbit(b)) | (torch.isnan(a) & torch.isnan(b))).all().item()
def rnd(*s, lo=-20, hi=20): return (torch.randn(*s, dtype=torch.float64) * torch.exp2(torch.randint(lo, hi, s).double())).bfloat16()
bad = 0; n = 0
def say(what, ok, more=""): global bad; bad += not ok; print(f"FV2 {what}: {more} | {'PASS' if ok else 'FAIL'}", flush=True)
BF = sorted({float(torch.tensor([i], dtype=torch.int16).view(torch.bfloat16)) for i in range(0, 0x7f80)})      # every finite bf16 number >= 0
import bisect
def ref_sw(m):
    if m == 0: return Fr(1)
    x = Fr(m) / 127; i = bisect.bisect_left(BF, float(x))
    while Fr(BF[i]) < x: i += 1
    while i > 0 and Fr(BF[i - 1]) >= x: i -= 1
    return Fr(BF[i])
def rne(y): f = y.numerator // y.denominator; r = y - f; return f + (1 if r > Fr(1, 2) or (r == Fr(1, 2) and f % 2 == 1) else 0)
def ref(X, W):
    out = []
    for x in X.double().tolist():
        mx = max(abs(Fr(v)) for v in x); e = 0
        if mx:
            while fv2.QX * Fr(2) ** e < mx: e += 1
            while fv2.QX * Fr(2) ** (e - 1) >= mx: e -= 1
        qx = [rne(Fr(v) / Fr(2) ** e) for v in x]; row = []
        for w in W.double().tolist():
            sw = ref_sw(max(abs(Fr(v)) for v in w)); qw = [rne(Fr(v) / sw) for v in w]
            S = sum(a * b for a, b in zip(qx, qw)); row.append(ref_round(S * Fr(2) ** e * sw) if S else 0.0)
        out.append(row)
    return torch.tensor(out, dtype=torch.float64)
def check(what, X, W, f=fv2.linear, show=True):
    global n; g = f(X, W); r = ref(X, W); ok = same(g, r); n += r.numel()
    if show: say(what, ok, f"outputs {r.numel()}, different {int((g.double() != r).sum())}")
    return ok
for K in (1, 3, 17, 200): check(f"random, K = {K}", rnd(4, K), rnd(5, K))
check("rows of very different size", rnd(5, 40, lo=-120, hi=120), rnd(4, 40, lo=-120, hi=120))
check("small numbers, subnormal results", rnd(3, 8, lo=-133, hi=-100), rnd(3, 8, lo=-40, hi=-20))
X = torch.tensor([[0.0, -0.0, 0.0], [1.0, 2.0, 3.0]], dtype=torch.float64).bfloat16(); W = torch.tensor([[0.0, 0.0, 0.0], [127.0, 1.0, -0.5], [3.0, 3.0, 3.0]], dtype=torch.float64).bfloat16()
check("rows all zero, ties", X, W)
s, q, _ = fv2.wscale(torch.tensor([[127.0, 63.5, 0.5, -1.5]], dtype=torch.float64).bfloat16())
say("scale 1 exactly: 127 -> 127, 63.5 -> 64, 0.5 -> 0, -1.5 -> -2", s.item() == 1.0 and q.tolist() == [[127.0, 64.0, 0.0, -2.0]], f"s {s.tolist()} q {q.tolist()}")
s, q, _ = fv2.wscale(torch.tensor([[3.0, 1.0]], dtype=torch.float64).bfloat16()); say("scale rounded up: 3/127 -> the next bf16 up, q(3) <= 127", s.double().item() >= 3 / 127 and abs(q[0, 0].item()) <= 127, f"s {s.item()} q {q.tolist()}")
for i in range(30): check("", rnd(3, 50, lo=-60, hi=60), rnd(4, 50, lo=-60, hi=60), show=False) or say(f"random {i}", False)
say("30 more random cases", True)
a = rnd(64, 2048); b = rnd(96, 2048); say("two int8 products give the same bits as the one sum", same(fv2.linear(a, b), fv2.linear_two(a, b)), f"outputs {64 * 96}")
hi, lo = fv2.split(torch.tensor([32639.0, -32639.0, 255.0, -129.0, 128.0])); say("hi, lo in int8 and 256 hi + lo = q", bool((256 * hi + lo == torch.tensor([32639.0, -32639.0, 255.0, -129.0, 128.0])).all() and hi.abs().max() <= 127 and lo.abs().max() <= 128), f"{hi.tolist()} {lo.tolist()}")
def nearest_scale(x, w):                                   # spoilt: the weight scale rounded to nearest, not up
    old = fv2.sw_of; fv2.sw_of = lambda m: torch.where(m > 0, (m / 127).to(torch.bfloat16), torch.ones_like(m, dtype=torch.bfloat16))
    try: return fv2.linear(x, w)
    except AssertionError: return None
    finally: fv2.sw_of = old
def input_8bit(x, w):                                      # spoilt: the input cut to 8 bits
    old = fv2.QX; fv2.QX = 127
    try: return fv2.linear(x, w)
    finally: fv2.QX = old
Xs = torch.tensor([[1.0, 2.0 ** -6, 3.0], [1.0, 0.0, 0.0]], dtype=torch.float64).bfloat16(); Ws = torch.tensor([[1.0, 1.0, 1.0], [5.0, 1.0, 1.0]], dtype=torch.float64).bfloat16()
g = nearest_scale(Xs, Ws); say("spoilt: weight scale rounded to nearest", g is None or not same(g, ref(Xs, Ws)), "stopped by the range check" if g is None else "different")
say("spoilt: input cut to 8 bits", not same(input_8bit(Xs, Ws), ref(Xs, Ws)))
allb = torch.arange(1, 0x7F80, dtype=torch.int32).to(torch.int16).view(torch.bfloat16).double()      # every positive finite bf16 value, subnormals too
say("weight scale from whole numbers = the smallest bf16 >= m / 127, all " + str(len(allb)) + " positive bf16 values", bool((fv2.sw_of(allb).double() == fv2.up_bf16(allb / 127).double()).all()))
say("the spoilt scale is really smaller here", fv2.up_bf16(torch.tensor([5 / 127], dtype=torch.float64)).item() > torch.tensor([5 / 127], dtype=torch.float64).bfloat16().item())
print(f"FV2 outputs compared with exact fractions {n} | {'ALL PASS' if not bad else 'FAIL'}"); sys.exit(bool(bad))
