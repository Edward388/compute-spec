"""Weights kept in fp64 (same.kept): is every change of a weight noticed, however it is made, also while a recorded program plays? usage: test_keep.py      needs a GPU"""
import random, sys, torch, cspec, same
lib = cspec.install(); W_ = same.WAY; bad = 0; G = torch.Generator("cuda").manual_seed(3); R = random.Random(4); L = torch.nn.functional.linear
def say(what, ok, more=""): global bad; bad += not ok; print(f"KEEP {what}: {more} | {'PASS' if ok else 'FAIL'}", flush=True)
rnd = lambda *s: (torch.randn(*s, device="cuda", generator=G) * torch.exp2(torch.randint(-6, 6, s, device="cuda", generator=G).float())).bfloat16()
bits = lambda t: t.contiguous().view(torch.int16); diff = lambda a, b: int((bits(a) != bits(b)).sum())
def plain(x, w): W_["keep"] = False; o = L(x, w.clone()); W_["keep"] = True; return o
torch.set_grad_enabled(False); n = d = c = 0; W_["keep"] = True; shapes = ((1024, 2048), (2048, 1024), (3072, 1024), (1024, 3072), (2048, 6144), (1000, 1028))
for N, K in shapes:
    w = rnd(N, K); a = same.copied()
    for i in range(3): x = rnd(200, K); o = L(x, w); n += o.numel(); d += diff(o, plain(x, w)); e = cspec.exact_all(x, w); c += int((torch.where(bits(o) == -32768, 0, bits(o)) != torch.where(e == -32768, 0, e)).sum())
    say(f"{N} x {K} used three times", same.copied() - a == 1, f"copied {same.copied() - a}, expected 1")
say("answers", d == 0 and c == 0 and n == 600 * sum(s[0] for s in shapes), f"compared {n}, different from the way without keeping {d}, from the exact routine {c}")
N, K = 1024, 2048; w = torch.nn.Parameter(rnd(N, K), requires_grad=False); x = rnd(200, K); L(x, w)
def flip(t, j, b): bits(t.data).view(-1)[j] ^= b
def swap(t): a = t.data[3].clone(); t.data[3] = t.data[900]; t.data[900] = a
def moved(t): t.data[:, [5, 6]] = t.data[:, [6, 5]]
for what, f in (("in place (mul_)", lambda t: t.mul_(2)), ("through .data, all 1,024 times larger", lambda t: t.data.mul_(1024)), ("through .data.copy_", lambda t: t.data.copy_(rnd(N, K))), ("one last bit of the first weight", lambda t: flip(t, 0, 1)), ("one last bit of the last weight", lambda t: flip(t, N * K - 1, 1)), ("a sign", lambda t: flip(t, 12345, -32768)), ("two rows exchanged", swap), ("two columns exchanged", moved), ("through dlpack", lambda t: torch.from_dlpack(torch.to_dlpack(t.data)).add_(1)), ("nothing", lambda t: None)):
    v = w._version; a = same.copied(); f(w); o = L(x, w); k = same.copied() - a; q = diff(o, plain(x, w)); L(x, w); say(f"changed: {what}", k == (what != "nothing") and same.copied() - a == k and q == 0, f"copied again {k}, compared {o.numel()}, different {q}, PyTorch's own mark {'moved' if w._version != v else 'did NOT move'}")
a = same.copied()
for _ in range(300): flip(w, R.randrange(N * K), 1 << R.randrange(15)); L(x, w)
say("300 single bits at random places, one at a time", same.copied() - a == 300, f"noticed {same.copied() - a} of 300")
p = w.data_ptr(); del w; w = rnd(N, K); a = same.copied(); q = diff(L(x, w), plain(x, w)); say("other weights at the same place in memory", q == 0 and w.data_ptr() == p and same.copied() - a == 1, f"same place {w.data_ptr() == p}, copied {same.copied() - a}, different {q}")
b = x.clone(); [L(b, w) for _ in range(2)]; g = torch.cuda.CUDAGraph()
with torch.cuda.graph(g): out = L(b, w)
n = d = 0; a = same.copied()
for i in range(20): w.data.copy_(rnd(N, K)); y = rnd(200, K); b.copy_(y); g.replay(); n += out.numel(); d += diff(out, plain(y, w))
say("recorded, weights exchanged before each of 20 plays", d == 0 and same.copied() - a == 20, f"compared {n}, different {d}, copied {same.copied() - a}")
K0 = same.K; t = "st[2] = st[0] != st[1] || !st[3];"; assert K0.count(t) == 1; same.K = K0.replace(t, "st[2] = !st[3];"); same._g = None; same.forget(); w = rnd(N, K); L(x, w); w.data.copy_(rnd(N, K)); q = diff(L(x, w), plain(x, w)); say("spoilt: the change is not looked at", q > 0, f"wrong {q} (has to be noticed)")
same.settle(); print(f"KEEP {torch.cuda.get_device_name()} {'ALL PASS' if not bad else 'FAIL'}"); sys.exit(bool(bad))
