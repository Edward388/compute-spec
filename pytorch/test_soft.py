"""softmax by one kernel (256 threads for a row) against the exact routine, on the GPU and on the CPU, then the time in the sizes of the models. usage: test_soft.py      needs a GPU"""
import collections, ctypes, statistics, sys, time, torch
import cspec, same
I = ctypes.c_int; g = torch.Generator().manual_seed(6); R = 256; bad = 0; same.COUNT_ONE = True; same.WAY["soft"] = True; inf = float("inf")
def rows(kind, k):
    x = torch.randn(R, k, generator=g) * 4
    if kind == "scores": return x
    if kind == "wide": return x * 30
    if kind == "equal": return x[:, :1].expand(R, k).clone()
    if kind == "one large": x[:, k // 2] += 60; return x
    if kind == "far below": return x - torch.rand(R, k, generator=g) * 110      # exponentials that are subnormal or 0
    if kind == "masked": return x.masked_fill(torch.arange(k)[None] > torch.randint(0, k, (R, 1), generator=g), -inf)
    if kind == "two values": return torch.where(torch.rand(R, k, generator=g) < .5, 0.0, -0.6931472)      # weights near simple fractions
    if kind == "everything masked": return torch.full((R, k), -inf)
    y = x.clone(); y[torch.arange(R), torch.randint(0, k, (R,), generator=g)] = torch.tensor([inf, float("nan")])[torch.arange(R) % 2]; return y
KINDS = ("scores", "wide", "equal", "one large", "far below", "masked", "two values", "everything masked", "+inf and nan"); LENGTHS = (1, 2, 3, 31, 40, 255, 256, 257, 511, 512, 513, 1000, 2048); DATA = {(a, k): rows(a, k) for a in KINDS for k in LENGTHS}
B = lambda t: t.cpu().view(torch.int16); want = len(KINDS) * R * sum(LENGTHS); nrows = len(KINDS) * len(LENGTHS) * R
def go(name, factor, good, flip=False):
    global bad
    same.FACTOR = factor; same.settle(); same.WAYS.clear(); n = d = c = 0; by = collections.Counter()
    for (kind, k), x in DATA.items():
        y = x.cuda(); same.WAY["soft"] = True; o = B(same.softmax16(y)); same.WAY["soft"] = False; e = B(same.softmax16(y)); z = B(same.softmax16(x))
        if flip and (kind, k) == ("scores", 512): o[7, 9] ^= 1
        w = int((o != e).sum()); by[kind] += w; d += w; c += int((e != z).sum()); n += o.numel()
    again = same.settle().get("softmax", [0])[0]; new = same.WAYS["softmax, one kernel"]; ok = n == want and new == nrows and c == 0 and good(d, again); bad += not ok
    print(f"SOFT {name}: weights compared {n} / expected {want}, rows by the new kernel {new} / {nrows}, whole rows exactly again {again} | new against exact on the GPU: different {d} {dict(+by) or ''} | exact, GPU against CPU: different {c} | {'PASS' if ok else 'FAIL'}", flush=True)
forced = 2 * len(LENGTHS) * R      # everything masked, +inf and nan: always the exact routine
go("as used", 1.0, lambda d, a: d == 0 and forced <= a < nrows); go("everything exactly", 1e300, lambda d, a: d == 0 and a == nrows); go("one bit changed, has to be noticed", 1.0, lambda d, a: d == 1, True)
right = same.K; text = "s += (double)cr_exp(a[k] - m); S[t] = s;"; assert same.K.count(text) == 1; same.K = same.K.replace(text, "s += (double)cr_exp(a[k] - m); S[t] = (double)(float)s * 1.0001;"); same._g = None; go("broken: the sum is wrong by 1 in 10,000, has to give wrong weights", 1.0, lambda d, a: d > 0); same.K = right; same._g = None
same.FACTOR = 1.0; same.COUNT_ONE = False
for h, m, k in ((16, 1, 40), (12, 512, 512), (16, 512, 512), (16, 2048, 2048)):
    x = torch.randn(h, m, k, generator=g).cuda() * 4; x = x.masked_fill(~torch.ones(m, k, dtype=torch.bool, device="cuda").tril(), -inf) if m > 1 else x; T = collections.defaultdict(list)
    for q in range(60):
        for n in ("PyTorch", "exact, one thread for a row", "new"):
            same.WAY["soft"] = n == "new"; torch.cuda.synchronize(); t = time.perf_counter(); torch.softmax(x, -1) if n == "PyTorch" else same.softmax16(x); torch.cuda.synchronize(); T[n].append(time.perf_counter() - t)
    print(f"SOFT time, {h} x {m} x {k}: " + " | ".join(f"{n}: median {1e3 * statistics.median(t[10:]):.3f} ms" for n, t in T.items()), flush=True)
print(f"SOFT {torch.cuda.get_device_name()} {'ALL PASS' if not bad else 'FAIL'}"); sys.exit(bool(bad))
