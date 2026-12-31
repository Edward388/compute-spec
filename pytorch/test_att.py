"""The new dot products of the attention against Python fractions, before any model. usage: test_att.py cpu|cuda"""
import math, os, sys, torch; os.environ["CSPEC_UNIT32"] = "1"
import same; from fractions import Fraction as Q
dev = torch.device(sys.argv[1]); g = torch.Generator().manual_seed(11); ok = True
def say(what, n, want, bad): global ok; good = n == want and bad == 0; ok &= good; print(f"ATT {dev} {what}: compared {n} / expected {want} / different {bad} {'PASS' if good else 'FAIL'}")
def rnd(q, p, emin):      # half to even, p bits, smallest step 2^emin; infinity above
    if q == 0: return 0.0
    a = abs(q); e = a.numerator.bit_length() - a.denominator.bit_length(); e += (Q(2) ** e <= a) - 1; e = max(e + 1 - p, emin); e = e if a < Q(2) ** (e + p) else e + 1; v = round(a / Q(2) ** e) * Q(2) ** e; v = math.inf if v >= Q(2) ** 128 else float(v); return -v if q < 0 else v
def draw(t, *s): r = torch.randn(s, generator=g); r = r * 2.0 ** torch.randint(*((-8, 8) if t else (-70, 60)), s, generator=g) if t < 2 else r; return r
def go(name, X, W, to32):
    H, M, K = X.shape; N = W.shape[1]; o = same.other(X.to(dev).contiguous(), W.to(dev).contiguous(), "s_bb32" if to32 else "s_fb16", to32).cpu().float(); x, w = X.float().tolist(), W.float().tolist(); bad = n = 0
    for h in range(H):
        for i in range(M):
            for j in range(N): n += 1; e = rnd(sum(Q(a) * Q(b) for a, b in zip(x[h][i], w[h][j])), *((24, -149) if to32 else (8, -133))); bad += o[h, i, j].item() != e
    say(name, n, H * M * N, bad)
for to32 in (True, False):
    c = (lambda t: t.bfloat16()) if to32 else (lambda t: t.float()); w = "bf16 . bf16 to fp32" if to32 else "fp32 . bf16 to bf16"
    for t, k in ((0, 1), (0, 7), (0, 64), (1, 64), (2, 200)): go(f"{w}, length {k}, kind {t}", c(draw(t, 2, 12, k)), draw(t, 2, 10, k).bfloat16(), to32)
    X = c(draw(1, 1, 20, 9)); W = draw(1, 1, 10, 9).bfloat16(); X[0, :, 8] = -X[0, :, 0]; W[0, :, 8] = W[0, :, 0]; X[0, :, 1:8] *= 2.0 ** -9; go(w + ", large ones cancel", X, W, to32)
    # exactly halfway between two results, the lower one even or odd, both signs, and a hair above and below
    p = 24 if to32 else 8; k = torch.arange(480); one = 2.0 ** (8 - p); odd = (k // 2 % 2) * one; tail = torch.where(k % 6 < 2, 0.0, torch.where(k % 6 < 4, 1.0, -1.0)) * 2.0 ** (-24 if to32 else -20); lead = 128.0 + k // 12; X = torch.stack([lead, odd, torch.full((480,), one / 2), tail], 1)
    X = c(X * torch.where(k % 2 == 0, 1.0, -1.0)[:, None])[None]; W = torch.ones(1, 1, 4).bfloat16(); before = dict(same.A32); go(w + ", halfway and next to it", X, W, to32); print(f"ATT {dev} {w}: of these 480, {int((tail == 0).sum())} exactly halfway ({int(((tail == 0) & (odd > 0)).sum())} with the extra odd place); decided from fp64 {same.A32['fp64'] - before['fp64']}")
    f = [sum(Q(v) for v in r) for r in X[0].double().tolist()]; u = [math.floor(abs(q) / Q(one)) if True else 0 for q in f]; tie = [abs(q) / Q(one) % 1 == Q(1, 2) for q in f]; say(w + ", ties: up to even, down to even", sum(a for a in tie), 160, 0 if any(a and b % 2 for a, b in zip(tie, u)) and any(a and not b % 2 for a, b in zip(tie, u)) else 1)
    X = c(torch.randint(-300, 300, (1, 20, 5), generator=g) * 2.0 ** (-133 if to32 else -149)); W = (torch.randint(-3, 4, (1, 10, 5), generator=g) * .25).bfloat16(); go(w + ", subnormal", X, W, to32)
A = same.A32; say("the unit with an fp32 output gives the same numbers", A["unit_outputs"], 2 * 12 * 10 * 5 + 200 + 480 + 200, A["unit_different"]); print("ATT", A)
s = torch.randn(300, 90, generator=g) * 6; s[::3, ::4] = -math.inf; s[1] = -math.inf; o = torch.empty(300, 90, device=dev); same.run("s_soft32", (s.to(dev).contiguous(), o, same.I(90)), 300, dev); d = (s - s.max(1, keepdim=True).values).contiguous(); e = torch.empty_like(d); same.cpu().s_fun(same.I(2), same.P(d), same.P(e), same.L(d.numel())); bad = 0
for r in range(300): t = math.fsum(e[r].tolist()); bad += int((torch.tensor([v / t if t == t and t else 0.0 for v in e[r].tolist()], dtype=torch.float64).float() != o[r].cpu()).sum()) if r != 1 else int((o[r] != 0).sum())
say("softmax with fp32 weights against its definition", 300 * 90, 27000, bad); print("ATT", dev, "ALL PASS" if ok else "FAILED"); sys.exit(not ok)
