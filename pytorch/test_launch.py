"""The short ways to the same kernels: linear layers straight to s_one, tables by one kernel, launches with kept arguments, and the choice by size. Against the exact routine and the table on the CPU. usage: test_launch.py      needs a GPU and CSPEC_FAST=1 CSPEC_SAME=all"""
import statistics, sys, threading, time, torch
import cspec, same
g = torch.Generator().manual_seed(7); bad = 0; same.COUNT_ONE = True
def say(what, ok, more=""):
    global bad
    bad += not ok; print(f"LAUNCH {what}: {more} {'PASS' if ok else 'FAIL'}", flush=True)
def num(*s):
    x = (torch.randint(-255, 256, s, generator=g).double() * 2.0 ** torch.randint(-20, 21, s, generator=g)).bfloat16(); x[torch.rand(s, generator=g) < .0005] = float("inf"); return x
B = lambda t: t.cpu().view(torch.int16)
for limit in (None, 0, 1 << 30):      # by size; everything the long way; everything by one kernel
    n = d = 0; same.settle(); same.WAYS.clear(); same.ONE_M = limit; want = 0
    for shape in ((1, 1), (2, 3), (1, 7), (1, 40), (3, 50), (1, 300), (5,), ()):
        for N, K in ((1, 5), (64, 256), (300, 257), (2000, 100)):
            x, w = num(*shape, K).cuda(), num(N, K).cuda(); M = max(1, x.numel() // K); o = cspec.linear(x, w); e = cspec.exact_all(x.reshape(-1, K), w); z = lambda t: torch.where(t == -32768, 0, t)
            assert o.shape == (*shape, N) and o.dtype == torch.bfloat16; n += o.numel(); d += int((z(B(o).reshape(-1)) != z(B(e.contiguous()).reshape(-1))).sum()); want += o.numel() * (limit is not None and limit > 0 or limit is None and (M <= 4 or M * N <= 65536))
    same.settle(); new, old = same.WAYS["one kernel"], same.WAYS["long way"]
    say(f"linear, one kernel up to {'by size' if limit is None else limit}", d == 0 and new == want and new + old == n and (limit is not None or (new and old)), f"compared {n}, different {d}, by the new kernel {new} (expected {want}), the old way {old}")
# on both sides of the borders of the choice by size, the three ways against the exact routine; also several heads and fp32 outputs
for H, M, N, K in ((1, 4, 16384, 33), (1, 4, 16385, 33), (1, 5, 13107, 33), (1, 5, 13108, 33), (1, 64, 1024, 70), (1, 65, 1024, 70), (1, 16, 4096, 70), (1, 17, 4096, 70), (1, 1, 151936, 40), (1, 4, 151936, 40), (1, 5, 151936, 40), (16, 64, 64, 128), (16, 64, 65, 128), (16, 4, 5000, 64), (16, 5, 819, 64), (16, 5, 820, 64)):
    X, W = num(H, M, K).cuda(), num(H, N, K).cuda(); small = M <= 4 or H * M * N <= 65536; z = lambda t, s: torch.where(t == s, 0, t); line = []; ok = True
    e = {"bf16": z(torch.stack([cspec.exact_all(X[h].contiguous(), W[h].contiguous()) for h in range(H)]), -32768), "fp32": z(same.again("s_bb32", X, W, torch.arange(H * M * N, device="cuda"), True).view(H, M, N), -2 ** 31)}
    for limit in (None, 0, 1 << 30):
        for kind in ("bf16", "fp32"):
            same.ONE_M = limit; same.settle(); same.WAYS.clear(); o = same.fast(X, W) if kind == "bf16" else same.other(X, W, "s_bb32", True); d = int((z(*((o.view(torch.int16), -32768) if kind == "bf16" else (o.view(torch.int32), -2 ** 31))) != e[kind]).sum()); same.settle()
            new, old = same.WAYS["one kernel"], same.WAYS["long way"]; by_new = small if limit is None else limit > 0; ok &= d == 0 and (new, old) == ((o.numel(), 0) if by_new else (0, o.numel())); line.append(f"{kind} {'by size' if limit is None else 'new' if limit else 'old'}: different {d}, new {new}, old {old}")
    say(f"border, heads {H}, rows {M}, outputs in a row {N} (all {H * M * N}; by size: {'new' if small else 'old'} way)", ok, "; ".join(line))
same.ONE_M = None
x = (torch.arange(65536) - 32768).to(torch.int16).view(torch.bfloat16)
for name in same.TABLES:
    r, c = B(same.unary(name)(x.cuda())), B(same.unary(name)(x)); say(f"table {name}", torch.equal(r, c) and r.numel() == 65536, f"compared {r.numel()}, different {int((r != c).sum())}")
t = same.table("silu", x.cuda().device); s = t[40000].item(); t[40000] = s ^ 1; r, c = B(same.unary("silu")(x.cuda())), B(same.unary("silu")(x)); t[40000] = s; say("table with one broken entry has to be seen", int((r != c).sum()) == 1, f"different {int((r != c).sum())}")
# two threads at the same time with different sizes: kept arguments must not get mixed up
out = {}
def work(i, N, K):
    h = torch.Generator().manual_seed(i); w, x = [(torch.randint(-255, 256, s, generator=h).double() / 64).bfloat16().cuda() for s in ((N, K), (1, K))]; e = B(cspec.exact_all(x, w)); q = 0
    for _ in range(300): q += int((B(cspec.linear(x, w)) != e).sum())
    out[i] = q
T = [threading.Thread(target=work, args=a) for a in ((1, 300, 64), (2, 77, 500))]; [a.start() for a in T]; [a.join() for a in T]; say("two threads at once", out == {1: 0, 2: 0}, f"different {out}, 2 x 300 calls")
same.COUNT_ONE = False; w = num(1024, 1024).nan_to_num(0, 0, 0).cuda(); x = num(1, 1, 1024).nan_to_num(0, 0, 0).cuda(); y = torch.randn(1, 1, 3072).bfloat16().cuda()
for what, f in (("linear 1024 -> 1024, one row", lambda: cspec.linear(x, w)), ("silu of 3072", lambda: same.unary("silu")(y)), ("ordinary linear", lambda: torch.nn.functional.linear(x, w)), ("ordinary silu", lambda: torch.nn.functional.silu(y))):
    a = []
    for _ in range(500): torch.cuda.synchronize(); s = time.perf_counter(); f(); a.append(time.perf_counter() - s)
    print(f"LAUNCH time on the CPU only, {what}: median {1e6 * statistics.median(a[100:]):.1f} us", flush=True)
print(f"LAUNCH {torch.cuda.get_device_name()} {'ALL PASS' if not bad else 'FAIL'}"); sys.exit(bool(bad))
