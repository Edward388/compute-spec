"""Sums at and next to the middle between two results, on every way our software rounds. Expected values from Python fractions.
usage: test_ties.py cpu|cuda right|down|up      down, up: the folder holds code broken on purpose (break_ties.py); then every way must be caught"""
import collections, math, sys, torch, cspec, same
from fractions import Fraction as Q
dev = torch.device(sys.argv[1]); want = sys.argv[2]; I, L = same.I, same.L; ok = True; assert cspec.ANY and not cspec.FAST
FMT = {24: (-149, 104), 8: (-133, 120), 53: (-1074, 0)}      # bits: smallest step 2^., exponent of the last place of the largest number
def rnd(q, p):
    lo = FMT[p][0]; a = abs(q)
    if a == 0: return Q(0)
    e = a.numerator.bit_length() - a.denominator.bit_length(); e = e if Q(2) ** e <= a else e - 1; e = max(e + 1 - p, lo); v = Q(round(a / Q(2) ** e)) * Q(2) ** e; v = math.inf if p < 53 and v >= Q(2) ** 128 else v; return -v if q < 0 else v
def rows(p):      # M: the lower neighbour in last places; then half a place, then a hair up or down; both signs
    M = [0, 1, 2, 3, 2 ** (p - 1) - 2, 2 ** (p - 1) - 1, 2 ** (p - 1), 2 ** (p - 1) + 1, 2 ** (p - 1) + 2, 2 ** (p - 1) + 3, 2 ** p * 3 // 4, 2 ** p * 3 // 4 + 1, 2 ** p - 4, 2 ** p - 3, 2 ** p - 2, 2 ** p - 1]
    return [(s, m, d) for s in (1, -1) for m in M for d in (0, 2.0 ** -12, -2.0 ** -12, 2.0 ** -60, -2.0 ** -60)]
def kinds(R, E, p):      # what this set really holds
    c = collections.Counter()
    for s, m, d in R:
        for e in E:
            q = s * (Q(m) + Q(1, 2) + Q(d)) * Q(2) ** e; r = rnd(q, p); g = "+" if s > 0 else "-"; e0 = max(math.floor(math.log2(abs(q))) + 1 - p, FMT[p][0]); u = abs(q) / Q(2) ** e0
            if u % 1 == Q(1, 2): c[("middle, down to even " if math.floor(u) % 2 == 0 else "middle, up to even ") + g] += 1
            elif abs(u % 1 - Q(1, 2)) < Q(1, 1000): c[("just above the middle " if u % 1 > Q(1, 2) else "just below the middle ") + g] += 1
            if abs(r) == math.inf: c["to infinity " + g] += 1
            elif abs(r) > abs(q) and math.log2(abs(r)) % 1 == 0 and m > 3: c["up to a power of two " + g] += 1
            elif e == FMT[p][1] and m == 2 ** p - 1: c["just stays finite " + g] += 1
            if abs(r) != math.inf and abs(r) < Q(2) ** (FMT[p][0] + p - 1): c["subnormal result " + g] += 1
    return c
def way(how):      # after one product: did all outputs go the way that is being tested? The new kernel counts in the kernel itself
    global ok; same.settle(); new, old = same.WAYS["one kernel"], same.WAYS["long way"]; same.WAYS.clear(); good = (new, old) == ((n, 0) if how == "one kernel" and dev.type != "cpu" else (0, n)); ok &= good; print(f"TIES {dev} {want} {how}: computed by the new kernel {new}, the old way {old}, expected {n} {'PASS' if good else 'FAIL'}")
def check(name, got, exp, bits):      # got: tensor of numbers as fp64
    global ok; bad = sum(g != e for g, e in zip(got.flatten().tolist(), exp)); n = got.numel(); good = n == len(exp) and (bad == 0 if want == "right" else bad > 0); ok &= good
    print(f"TIES {dev} {want} {name}: compared {n} / expected {len(exp)} / different {bad} {'PASS' if good else 'FAIL'}" + (" (caught)" if want != "right" and bad else ""))
def terms(R, p): return [[s * v for v in ([m >> 16 << 16, (m >> 8 & 255) << 8, m & 255, .5, d] if p == 24 else [m, .5, d, 0, 0])] for s, m, d in R]
def u32(o): return o.cpu().view(torch.float32).double()
def b16(o): o = o.cpu(); return torch.where(o >= 32768, o - 65536, o).to(torch.int16).view(torch.bfloat16).double()
same.COUNT_ONE = True; same.settle(); same.WAYS.clear()
for p in (24, 8):
    R = rows(p); sc = -20 if p == 24 else 0; E = [FMT[p][0], FMT[p][0] + 1, -40, 0, 31, FMT[p][1] - 1, FMT[p][1]]; M, N, K = len(R), len(E), 5
    x = torch.tensor(terms(R, p), dtype=torch.float64) * 2.0 ** sc; w = torch.tensor([[2.0 ** (e - sc)] * K for e in E], dtype=torch.float64); X, W, F = x.bfloat16().to(dev), w.bfloat16().to(dev), x.float().to(dev); assert (X.double().cpu() == x).all() and (F.double().cpu() == x).all() and (W.double().cpu() == w).all()
    exp = [float(rnd(s * (Q(m) + Q(1, 2) + Q(d)) * Q(2) ** e, p)) for s, m, d in R for e in E]; c = kinds(R, E, p); need = [k + " " + g for g in "+-" for k in ("middle, down to even", "middle, up to even", "just above the middle", "just below the middle", "to infinity", "up to a power of two", "just stays finite", "subnormal result")]; ok &= all(c[k] for k in need)
    if want == "right": print(f"TIES to {p} bits, in the set:", ", ".join(f"{k} {c[k]}" for k in need), "PASS" if all(c[k] for k in need) else "FAIL")
    at = torch.arange(M * N, device=dev); z = lambda: torch.empty(M * N, dtype=torch.int32, device=dev); n = M * N
    if p == 24:
        for m, how in ((0, "long way"), (1 << 30, "one kernel")): same.ONE_M = m; check(f"bf16 . bf16 to fp32, fp64 first, {how}", same.other(X[None], W[None], "s_bb32", True).double().cpu(), exp, p); way(how)
        o = z(); same.run("s_bb32", (X, W, at, o, L(N), I(K)), n, dev); check("bf16 . bf16 to fp32, exact", u32(o), exp, p)
        o, q = z(), z(); same.run("s_unit32", (X, W, o, q, L(N), I(K)), n, dev); check("bf16 . bf16 to fp32, the unit with an fp32 output", u32(o), exp, p)
    else:
        for m, how in ((0, "long way"), (1 << 30, "one kernel")): same.ONE_M = m; check(f"bf16 . bf16 to bf16, fp64 first, {how}", same.fast(X[None], W[None]).double().cpu(), exp, p); way(how)
        check("bf16 . bf16 to bf16, exact", cspec.exact_all(X, W).cpu().view(torch.bfloat16).double(), exp, p)
        b = cspec.C["first"]; check("bf16 . bf16 to bf16, the unit", cspec.matmul(X, W, False).double().cpu(), exp, p); print("TIES settled by the unit in its first pass:", cspec.C["first"] - b, "of", n)
        check("fp32 . bf16 to bf16, fp64 first", same.other(F[None], W[None], "s_fb16", False).double().cpu(), exp, p); o = z(); same.run("s_fb16", (F, W, at, o, L(N), I(K)), n, dev); check("fp32 . bf16 to bf16, exact", b16(o), exp, p)
        r = [r for r in R if abs(r[2]) != 2.0 ** -60]; d = torch.tensor([s * (m + .5 + t) * 2.0 ** e for s, m, t in r for e in E], dtype=torch.float64, device=dev); o = torch.empty(len(d), dtype=torch.int16, device=dev); same.run("s_d2b", (d, o), len(d), dev); check("fp64 to bf16 (weights of the softmax)", o.cpu().view(torch.bfloat16).double(), [float(rnd(s * (Q(m) + Q(1, 2) + Q(t)) * Q(2) ** e, 8)) for s, m, t in r for e in E], p)
if dev.type == "cpu":      # the exact sum of fp32 numbers, rounded to fp64 (mean, softmax)
    R = [r for r in rows(53)]; T = torch.tensor([[float(s * v) for v in ((m >> 40) << 40, (m >> 20 & 0xfffff) << 20, m & 0xfffff, .5, d)] for s, m, d in R], dtype=torch.float64).float().contiguous(); o = torch.empty(len(R), dtype=torch.float64); same.cpu().s_xsum(same.P(T), same.P(o), I(5), L(len(R))); check("sum of fp32 numbers to fp64", o, [float(rnd(s * (Q(m) + Q(1, 2) + Q(d)), 53)) for s, m, d in R], 53)
print("TIES", dev, want, "ALL PASS" if ok else "FAILED"); sys.exit(not ok)
