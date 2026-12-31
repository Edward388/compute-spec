"""The parts of same.py by themselves, before a model is run. usage: test_same.py cpu|cuda"""
import ctypes, math, os, struct, sys, torch, same
from fractions import Fraction as Q
dev = torch.device(sys.argv[1]); ok = True; g = torch.Generator().manual_seed(7); P, I, L = same.P, same.I, same.L
def say(what, n, want, bad): global ok; good = n == want and bad == 0; ok &= good; print(f"SAME {dev} {what}: compared {n} / expected {want} / different {bad} {'PASS' if good else 'FAIL'}")
def wide(*s): return torch.ldexp(torch.randn(s, generator=g), torch.randint(-140, 100, s, generator=g)).float()      # subnormal numbers included
def bf(q):      # exact fraction to bf16 bits, half to even
    if q == 0: return 0
    a = abs(q); e = max(math.frexp(float(a))[1] - 8, -133) if float(a) > 0 else -133
    m = round(a / Q(2) ** e)
    if m == 256: m, e = 128, e + 1
    b = m if m < 128 else ((e + 134) << 7) | (m - 128); return (b | 32768 if q < 0 else b)
# exact sum against math.fsum, which rounds the exact sum once
bad = n = 0
for k in (1, 2, 7, 64, 1000):
    x = wide(400, k); x[::4, -1] = -x[::4, 0] if k > 1 else x[::4, -1]; o = torch.empty(400, dtype=torch.float64); same.cpu().s_xsum(P(x), P(o), I(k), L(400)); w = [math.fsum(r) for r in x.tolist()]; bad += sum(struct.pack("d", a + 0.0) != struct.pack("d", b + 0.0) for a, b in zip(o.tolist(), w)); n += 400
say("exact sum against math.fsum (CPU text)", n, 2000, bad)
bad = n = 0
for k in (1, 5, 128, 1024):
    x = torch.randn(300, k, generator=g) ** 2 * 3 if k > 5 else wide(300, k); o = torch.empty(300, device=dev); same.run("s_mean", (x.to(dev).contiguous(), o, I(k)), 300, dev); w = torch.tensor([math.fsum(r) / k for r in x.tolist()], dtype=torch.float64).float(); bad += int((o.cpu() != w).sum()); n += 300
say("mean", n, 1200, bad)
x = torch.cat([torch.ldexp(torch.randn(20000, generator=g, dtype=torch.float64), torch.randint(-140, 126, (20000,), generator=g)), torch.tensor([(1 + (2 * i + 1) / 256) * 2.0 ** e * (1 + d * 2.0 ** -40) for i in range(128) for e in (-120, 0, 60) for d in (-1, 0, 1)], dtype=torch.float64), torch.tensor([(2 * i + 1) * 2.0 ** -134 * (1 + d * 2.0 ** -45) for i in range(200) for d in (-1, 0, 1)], dtype=torch.float64)])
o = torch.empty(len(x), dtype=torch.int16, device=dev); same.run("s_d2b", (x.to(dev), o), len(x), dev); w = [bf(Q(v)) for v in x.tolist()]; a = [v & 65535 for v in o.tolist()]; say("fp64 to bf16 against fractions", len(a), len(x), sum(p != q and (p | q) & 32767 != 0 for p, q in zip(a, w)))
# softmax against 60-digit arithmetic on the rounded differences: every weight within one bf16 step, and the same as the definition computed with Python's exact sums
bad = n = 0
for k in (1, 3, 22, 200):
    s = (torch.randn(100, k, generator=g) * 6).float(); s[::3, ::4] = -math.inf; s[1, :] = -math.inf; s[2, 0] = 5; o = torch.empty(100, k, dtype=torch.int16, device=dev); same.run("s_soft", (s.to(dev).contiguous(), o, I(k)), 100, dev)
    d = s - s.max(1, keepdim=True).values; e = torch.empty_like(d).contiguous(); same.cpu().s_fun(I(2), P(d.contiguous()), P(e), L(d.numel()))
    for r in range(100):
        w = [0] * k if s[r].max() == -math.inf else [bf(Q(float(v) / math.fsum(e[r].tolist()))) for v in e[r].tolist()]; bad += sum(a & 65535 != b for a, b in zip(o[r].tolist(), w)); n += k
say("softmax against its definition", n, 100 * 226, bad)
# attention against its definition, step by step, with the exact routine in place of the unit; mask of three kinds, grouped heads
import cspec
bad = n = 0
for kind in ("none", "causal", "bool", "number"):
    q, k, v = [(torch.randn(2, h, l, 32, generator=g) * 2).bfloat16() for h, l in ((4, 7), (2, 9 if kind != "causal" else 7), (2, 9 if kind != "causal" else 7))]; Lk = k.shape[2]; M = torch.rand(2, 1, 7, Lk, generator=g) > .3; M[..., 0] = True; m = None if kind in ("none", "causal") else M if kind == "bool" else torch.where(M, 0.0, -1.5).bfloat16()
    y = same.attention(q.to(dev), k.to(dev), v.to(dev), None if m is None else m.to(dev), 0.0, kind == "causal", scale=.17, enable_gqa=True).cpu()
    def ex(a, b): o = torch.empty(len(a), len(b), dtype=torch.int16); a, b = a.contiguous(), b.contiguous(); cspec.cpu().exact_matmul(P(a), P(b), P(o), L(len(a)), L(len(b)), L(a.shape[1])); return o.view(torch.bfloat16)
    for b in range(2):
        for h in range(4):
            s = (ex(q[b, h], k[b, h // 2]).float() if same.ATTENTION == "1" else torch.tensor([[math.fsum(x * y for x, y in zip(A, B)) for B in k[b, h // 2].double().tolist()] for A in q[b, h].double().tolist()], dtype=torch.float64).float()) * .17
            if kind == "causal": s = s.masked_fill(~torch.ones(7, Lk, dtype=torch.bool).tril(), -math.inf)
            if kind == "bool": s = s.masked_fill(~M[b, 0], -math.inf)
            if kind == "number": s = s + m[b, 0].float()
            s = s.contiguous(); w = torch.empty(7, Lk, dtype=torch.int16); same.cpu().s_soft(P(s), P(w), I(Lk), L(7)); e = ex(w.view(torch.bfloat16), v[b, h // 2].t())
            if same.ATTENTION == "3": z = torch.empty(7, Lk); same.cpu().s_soft32(P(s), P(z), I(Lk), L(7)); V = [[Q(c) for c in r] for r in v[b, h // 2].t().double().tolist()]; e = torch.tensor([[bf(sum(Q(x) * y for x, y in zip(r, c))) for c in V] for r in z.double().tolist()]); e = torch.where(e > 32767, e - 65536, e).to(torch.int16).view(torch.bfloat16)
            bad += int(((e + 0.0) != (y[b, h] + 0.0)).sum()); n += e.numel()
say("attention against its definition", n, 4 * 2 * 4 * 7 * 32, bad)
for f in same.TABLES: t = same.table(f, dev); q = torch.arange(65536).to(torch.int16).view(torch.bfloat16).to(dev); y = same.unary(f)(q); say("table " + f + " read back", y.numel(), 65536, int((y.view(torch.int16) != t).sum()))
y = torch.linspace(0, 1, 1001); say("pow 1e6 ** y, against the same on the CPU", 1001, 1001, int((same.pow(1e6, y.to(dev)).cpu() != same.pow(1e6, y)).sum())); print("SAME", dev, "ALL PASS" if ok else "FAILED"); sys.exit(not ok)
