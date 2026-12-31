"""Attacks on the bounds of joined.py: the first stage in fp32 (WIDE 3), or fp64 with products and sizes in fp32 (WIDE 2), and on what comes after it. Every kernel that adds up products gets inputs made to break the bound; the answers have to equal the exact sum rounded once.
Two references: the exact routine in whole numbers (cspec.exact_all, dot_to), and for a part of the places Python's fractions, which share no code with it.
Then the same with spoilt kernels: the bound of the fp32 stage times 0.5, 0.1, 0.01, 0, and without the room for products too small for fp32. A bound that is gone and "no room" have to be noticed; the others are reported as they come out."""
import ctypes, fractions, random, sys, torch, cspec, same, joined
F = fractions.Fraction; dev = torch.device("cuda", 0); lib = cspec.install(); I = same.I; N = 4096; bad = 0; g = torch.Generator().manual_seed(7); R = random.Random(7)
W3 = joined.WIDE == 3; TAG = "fp32" if W3 else "fp64"; assert joined.COUNT1 == 1, "JOINED_COUNT=1 is needed: the places that fp32 leaves have to be counted"
def b16(t): return t.to(torch.bfloat16)
def rnd(n, K, lo, hi): return (1 + torch.randint(0, 128, (n, K), generator=g).double() / 128) * 2.0 ** torch.randint(lo, hi + 1, (n, K), generator=g).double() * (1 - 2 * torch.randint(0, 2, (n, K), generator=g).double())
def shuffle(x, w): p = torch.argsort(torch.rand(x.shape, generator=g), 1); return x.gather(1, p), w.gather(1, p)
def cases(K):
    """name -> x, w, each N x K in fp64, every number a bf16 number. Each row has its own x: the kernels get one x for all rows, so x is made the same for all by moving its size into w where that is possible; see one()"""
    C = {}
    C["products around the smallest of fp32"] = rnd(1, K, -76, -70).expand(N, K), rnd(N, K, -80, -56)
    C["all products too small for fp32"] = rnd(1, K, -76, -75).expand(N, K), rnd(N, K, -78, -75)
    C["products too large for fp32"] = rnd(1, K, 60, 66).expand(N, K), rnd(N, K, 55, 68)
    x, w = rnd(1, K, 60, 63).expand(N, K).clone(), rnd(N, K, 30, 66); h = K // 2; x[:, h:2 * h] = x[:, :h]; w[:, h:2 * h] = -w[:, :h]; w[:, 0] = rnd(N, 1, -70, -60)[:, 0]; C["too large, but they cancel"] = x, w
    x, w = rnd(1, K, -3, 3).expand(N, K).clone(), rnd(N, K, -3, 3); x[:, h:2 * h] = x[:, :h]; w[:, h:2 * h] = -w[:, :h]; w[:, 0] = rnd(N, 1, -20, -3)[:, 0]; C["large ones cancel, a small one stays"] = x, w
    # in the very middle between two bf16 numbers, and a little beside it: 1 + m / 128 + 1 / 256 + tiny, with noise that cancels
    x = torch.ones(1, K).double().expand(N, K).clone(); w = torch.zeros(N, K).double(); q = (K - 4) // 2; v = rnd(N, q, -2, 6); w[:, 4:4 + q] = v; w[:, 4 + q:4 + 2 * q] = -v; m = torch.randint(0, 128, (N,), generator=g).double(); w[:, 0] = 1 + m / 128; w[:, 1] = 2.0 ** -8; i = torch.arange(N); w[:, 2] = torch.where(i % 3 == 0, 0.0, torch.where(i % 3 == 1, 1.0, -1.0).double() * 2.0 ** -(9 + i % 60).double()); p = torch.argsort(torch.rand(N, K, generator=g), 1); C["the middle, and beside it by 2^-9 to 2^-68"] = x, w.gather(1, p)
    # beside the middle by about as much as fp32 loses: here a bound that is too small answers wrongly
    w = torch.zeros(N, K).double(); v = (1 + torch.randint(0, 128, (N, q), generator=g).double() / 128) * 2.0 ** torch.randint(-14, 3, (N, q), generator=g).double(); w[:, 4:4 + q] = v; w[:, 4 + q:4 + 2 * q] = -v; w[:, 0] = 1 + m / 128; w[:, 1] = 2.0 ** -8; w[:, 2] = torch.where(i % 2 == 0, 1.0, -1.0).double() * 2.0 ** -(17 + i % 9).double(); C["beside the middle by what fp32 loses"] = x, w.gather(1, p)
    # the same for fp64: beside the middle by 2^-44 to 2^-55, with noise up to 2^6 that cancels
    w = w.clone(); w[:, 2] = torch.where(i % 2 == 0, 1.0, -1.0).double() * 2.0 ** -(44 + i % 12).double(); C["beside the middle by what fp64 loses"] = x, w.gather(1, p)
    C["ordinary"] = rnd(1, K, -6, 2).expand(N, K), rnd(N, K, -9, -1)
    x, w = rnd(1, K, -3, 3).expand(N, K).clone(), rnd(N, K, -3, 3); z = torch.randint(0, K, (N,), generator=g); w[i, z] = torch.tensor([0.0, -0.0, float("inf"), float("-inf"), float("nan")]).double()[i % 5]; w[i % 7 == 0] = 0.0; w[i % 7 == 1] = -0.0; C["zeros, -0, infinite, NaN"] = x, w
    for n, (x, w) in C.items(): assert torch.equal(torch.nan_to_num(b16(w).double(), 7), torch.nan_to_num(w, 7)) and torch.equal(b16(x).double(), x), n
    return C
def bits(t): t = torch.where(t != t, float("nan"), t.float()).float(); b = t.view(torch.int32); return torch.where(t != t, 0x7fc00000, torch.where(t == 0, 0, b))      # one NaN, one zero: as everywhere in the comparisons with the unit
def exact16(x, w): return cspec.exact_all(x, w).to(torch.int16).view(torch.bfloat16).view(-1)
def exact32(x, w): return same.again("s_bb32", x[None], w[None], torch.arange(len(w), device=dev), True).view(torch.float32)
def by_fractions(x, w, q):
    """x . w exactly, rounded once to q bits (8: bf16, 24: fp32), to the even one in the middle"""
    s = sum((F(a) * F(b) for a, b in zip(x, w)), F(0))
    if not s: return 0.0
    a = abs(s); e = a.numerator.bit_length() - a.denominator.bit_length()
    if F(2) ** e > a: e -= 1
    e = max(e, -126); u = F(2) ** (e - q + 1); n = round(a / u); r = n * u
    if r >= F(2) ** 128: return float("inf") * (1 if s > 0 else -1)
    return float(r) * (1 if s > 0 else -1)
def go(k, x, w, K):
    c = torch.zeros(2, dtype=torch.int32, device=dev); n = len(w); o = torch.full((n,), 7.0, dtype=torch.bfloat16, device=dev)
    if k == "lin": joined.run_rows("j_lin", (x, w, o, I(K), c), n, joined.threads("lin", K))
    if k == "three": joined.run_rows("j_three", (x, w[:1000].contiguous(), w[1000:2000].contiguous(), w[2000:].contiguous(), o, I(1000), I(1000), I(K), c), n, joined.threads("three", K))
    if k == "addlin": joined.run_rows("j_addlin", (x, w, torch.zeros_like(o), o, I(K), c), n, joined.threads("addlin", K))
    if k == "values": joined.run("j_values", (x, w, torch.tensor([K - 1], device=dev), o, I(1), I(n), I(K), c), n, joined.threads("values", K))
    if k == "gate": one = torch.arange(65536, device=dev).to(torch.int16); joined.run_rows("j_gate", (x, w, w.flip(0).contiguous(), one, o, I(K), c), n, joined.threads("gate", K))
    if k in ("scores", "scores bf16"): o = torch.full((n,), 7.0, device=dev); joined.run("j_scores", (x, w, torch.tensor([n - 1], device=dev), torch.ones(n, dtype=torch.bool, device=dev), o, ctypes.c_float(1.0), I(int(k == "scores")), I(1), I(K), I(n), c), n, joined.threads("scores", K))
    return o, c.tolist()
KS = tuple(int(k) for k in sys.argv[1:]) or (128, 1000, 1024, 2048); TOOK = [0, 0]; DATA = {K: {n: [b16(t).to(dev).contiguous() for t in (x[:1], w)] for n, (x, w) in cases(K).items()} for K in KS}; WANT = {}
def fr(K, n, x, w, q, want):
    a = x[0].double().tolist(); pick = R.sample(range(N), 40 if K < 1000 else 12); d = 0
    for i in pick:
        b = w[i].double().tolist()
        if any(v != v or abs(v) == float("inf") for v in b): continue
        d += by_fractions(a, b, q) != want[i].double().item()
    return d, len(pick)
def everything(tag, show):
    global bad; wrong = {}
    for K in KS:
        for n, (x, w) in DATA[K].items():
            if (K, n) not in WANT:
                a, b = exact16(x, w), exact32(x, w); WANT[K, n] = a, b; d1, c1 = fr(K, n, x, w, 8, a); d2, c2 = fr(K, n, x, w, 24, b); bad += d1 + d2; print(f"FIRST exact routine against fractions, K {K}, {n}: compared {c1 + c2} different {d1 + d2}", flush=True)
            a, b = WANT[K, n]; f = a.flip(0); line = []
            for k in ("lin", "three", "addlin", "values", "gate", "scores", "scores bf16"):
                o, c = go(k, x, w, K); e = b if k == "scores" else (a.float() * f.float()).to(torch.bfloat16) if k == "gate" else a
                if k == "addlin": e = (a.float() + 0.0).to(torch.bfloat16)
                d = int((bits(o) != bits(e)).sum()); TOOK[0] += (2 if k == "gate" else 1) * N * (k != "scores"); TOOK[1] += c[1]; wrong[k] = wrong.get(k, 0) + d; wrong[n] = wrong.get(n, 0) + d; line.append(f"{k} {d} ({c[1]}/{c[0]})")
            if show: print(f"FIRST K {K}, {n}: {N} places each, different (left by fp32 / by fp64): " + ", ".join(line), flush=True)
    return wrong
w = everything("as it is", True); t = sum(w[k] for k in ("lin", "three", "addlin", "values", "gate", "scores", "scores bf16")); bad += t; used = TOOK[0] - TOOK[1]; ok1 = not W3 or (used > 0 and TOOK[1]); bad += not ok1; W3 and print(f"FIRST decided by the fp32 stage: {used:,} of {TOOK[0]:,} places, left to fp64: {TOOK[1]:,} | {'PASS' if ok1 else 'FAIL'} (both have to happen)"); print(f"FIRST as it is: compared {7 * N * sum(len(DATA[K]) for K in KS):,} different {t} | {'PASS' if t == 0 else 'FAIL'}")
# decide_abs passes every place on to the exact routine when its bound is exactly 0 (e == 0.0), so in WIDE 2 "times 0" cannot give a wrong answer: it has to stay right. The bound is really gone with a factor so small that s - e and s + e are s.
# December 31, 2026, 10:35: the first run of WIDE 2 asked "times 0" to be noticed and ended FAILED for this reason; record results/token_a100_sxm_2026-12-31/attack_failed_bound_zero.txt
GONE = 0.0 if W3 else 1e-30
# fp64 bound: 3 places = cell64, the loop of j_gate, and the same text once more in j_ngate (the norm inside); fp32 bound: 1 = decide1
K0 = joined.K; B, SP = ("double e = 1.01 * (double)(HOPS(K, T) + 4) * 0x1p-24", lambda f: B.replace("1.01", f"{f} * 1.01")) if W3 else ("HOPS(K, T), 1.0,", lambda f: f"HOPS(K, T), {f},"); ROOM = "+ (double)(K) * 0x1p-90)"; assert K0.count(B) == (1 if W3 else 3) and K0.count(ROOM) == 1
for name, a, b, must in [(f"{TAG} bound times {f}", B, SP(f), f == GONE) for f in (0.5, 0.1, 0.03, 0.01, GONE)] + ([] if W3 else [("fp64 bound times 0.0", B, SP(0.0), None)]) + [("no room for products too small for fp32", ROOM, ")", True)]:
    joined.K = K0.replace(a, b); joined._g = None; w = everything(name, False); t = sum(w[k] for k in ("lin", "three", "addlin", "values", "gate", "scores", "scores bf16")); ok = t == 0 if must is None else t > 0 or not must; bad += not ok
    print(f"FIRST spoilt, {name}: different {t:,} | {'PASS' if ok else 'FAIL'} ({'every place is passed on to the exact routine: has to stay right' if must is None else 'has to be noticed' if must else 'noticed' if t else 'NOT noticed: so much room is left'}) | " + ", ".join(f"{k} {v}" for k, v in w.items() if v), flush=True)
print("FIRST", "ALL PASSED" if not bad else f"FAILED {bad}"); sys.exit(bad > 0)
