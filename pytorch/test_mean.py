"""mean on the GPU by one kernel (256 threads for one output) against the exact routine, on the GPU and on the CPU. usage: test_mean.py      needs a GPU"""
import collections, ctypes, sys, torch
import cspec, same
I = ctypes.c_int; g = torch.Generator().manual_seed(5); R = 400; bad = 0; same.COUNT_ONE = True
def rows(kind, k):
    x = torch.randn(R, k, generator=g)
    if kind == "squares": return x * x * 3
    if kind == "wide": return x * torch.exp2(torch.randint(-100, 60, (R, k), generator=g).float())
    if kind == "cancelling":      # large numbers that cancel, and the rest is what is left
        h = k // 3; b = x[:, :h] * 2.0 ** 40; y = torch.cat([b, -b, x[:, 2 * h:]], 1); return torch.gather(y, 1, torch.rand(R, k, generator=g).argsort(1))
    if kind == "halfway":      # k copies of a number halfway between two fp32 numbers cannot be written; two neighbours alternating give it when k is even
        a = (x[:, :1].abs() + 1).expand(R, k).clone(); a[:, 1::2] = torch.nextafter(a[:, 1::2], torch.tensor(9.0)); return a
    if kind == "nearly halfway": a = rows("halfway", k); a[:, 0] += torch.where(torch.arange(R) % 2 == 0, 1, -1) * 2.0 ** -22; return a
    if kind == "small": return (torch.randint(-3, 4, (R, k), generator=g)).float() * 2.0 ** -149
    if kind == "zero": return torch.zeros(R, k) * torch.where(torch.arange(R)[:, None] % 2 == 0, 1.0, -1.0)
    if kind == "largest": return torch.full((R, k), 3.4e38) * torch.sign(x)
    y = x.clone(); y[torch.arange(R), torch.randint(0, k, (R,), generator=g)] = torch.tensor([float("inf"), float("-inf"), float("nan")])[torch.arange(R) % 3]; y[::4, 0] = float("inf"); return y
KINDS = ("squares", "wide", "cancelling", "halfway", "nearly halfway", "small", "zero", "largest", "inf and nan"); LENGTHS = (1, 2, 3, 31, 255, 256, 257, 511, 512, 1000, 1024, 2048, 2560, 4099)
B = lambda t: t.cpu().view(torch.int32)
def go(name, factor, good):
    global bad
    same.FACTOR = factor; n = d = c = 0; same.settle(); same.WAYS.clear(); by = collections.Counter(); again = 0
    for kind in KINDS:
        for k in LENGTHS:
            x = DATA[kind, k]; y = x.cuda(); o = same.mean(y, -1); e = torch.empty(R, device="cuda"); same.run("s_mean", (y, e, I(k)), R, y.device); z = torch.empty(R); same.run("s_mean", (x.contiguous(), z, I(k)), R, x.device)
            w = int((B(o) != B(e)).sum()); by[kind] += w; d += w; c += int((B(e) != B(z)).sum()); n += R
    again = same.settle().get("mean", [0])[0]; new = same.WAYS["mean, one kernel"]; ok = n == len(KINDS) * len(LENGTHS) * R == new and c == 0 and good(d, again, n); bad += not ok
    print(f"MEAN {name}: compared {n} / expected {len(KINDS) * len(LENGTHS) * R}, by the new kernel {new}, exactly again {again} | new against exact on the GPU: different {d} {dict(+by) or ''} | exact, GPU against CPU: different {c} | {'PASS' if ok else 'FAIL'}", flush=True)
DATA = {(a, k): rows(a, k) for a in KINDS for k in LENGTHS}
go("as used", 1.0, lambda d, a, n: d == 0 and 0 < a < n)
go("everything exactly", 1e300, lambda d, a, n: d == 0 and a == n)
go("broken: the bound 10^12 times too small, has to give wrong answers", 1e-12, lambda d, a, n: d > 0)
import statistics, time
same.FACTOR = 1.0; same.COUNT_ONE = False
for r, k in ((1, 1024), (1, 2048), (512, 1024), (512, 2048)):      # time of the mean alone, waiting for the GPU after every call; the three by turns
    x = (torch.randn(1, r, k, generator=g) ** 2).cuda(); T = {n: [] for n in ("PyTorch", "exact, one thread for one output", "new")}
    def call(n):
        if n == "PyTorch": return torch.mean(x, -1, keepdim=True)
        same.WAY["one"] = n == "new"; return same.mean(x, -1, True)
    for q in range(330):
        for n in T:
            torch.cuda.synchronize(); t = time.perf_counter(); call(n); torch.cuda.synchronize(); t = time.perf_counter() - t
            if q >= 30: T[n].append(t)
    print(f"MEAN time, {r} rows of {k}: " + " | ".join(f"{n}: median {1e6 * statistics.median(t):.1f} us" for n, t in T.items()), flush=True)
print(f"MEAN {torch.cuda.get_device_name()} {'ALL PASS' if not bad else 'FAIL'}"); sys.exit(bool(bad))
