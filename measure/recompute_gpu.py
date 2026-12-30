"""A100: time of one scattered output computed again in fp64 (products exact, sum with a bound, interval decides) against one output of the full product.
Ordinary products of the same size on the same GPU: bf16 @ bf16 (the chip's default) and fp32 @ fp32. Median of 9 after warm-up, torch.cuda.synchronize around each. Weights and inputs random, bf16.
Outputs are picked at random with the undecided rate; the ones not settled by fp64 are counted (they would go to the CPU). A sample is checked against math.fsum."""
import math, time, statistics as st
import torch
from stamp import stamp
stamp(); g = torch.Generator("cuda").manual_seed(0); D = "cuda"
TB = torch.tensor([2.0 ** k for k in range(-300, 301)], dtype=torch.float64).to(D)   # made on the CPU: torch.pow and ldexp on this GPU are not exact in fp64 (torch 2.8)
pw = lambda k: TB[k + 300]
def r8d(x):  # fp64 -> nearest bf16 value, ties to even, no detour through fp32
    e = ((x.view(torch.int64) >> 52) & 2047) - 1023; z = x == 0; e = torch.where(z, 0, e); return torch.round(x * pw(7 - e)) * pw(e - 7)
_x = torch.randn(200000, dtype=torch.float64, device=D, generator=g) * pw(torch.randint(-60, 60, (200000,), device=D, generator=g)); _r = r8d(_x).cpu().tolist()
for _a, _b in zip(_x.cpu().tolist(), _r): _m, _e = math.frexp(_a); assert _b == math.ldexp(round(math.ldexp(_m, 8)), _e - 8), "rounding on the GPU is wrong"
def tm(f, k=9):
    f(); f(); L = []
    for _ in range(k): torch.cuda.synchronize(); s = time.perf_counter(); f(); torch.cuda.synchronize(); L.append(time.perf_counter() - s)
    return st.median(L), min(L), max(L)
for M, N, L in ((2048, 4096, 1024), (2048, 4096, 2048), (2048, 4096, 4096), (2048, 4096, 6144), (64, 4096, 2048)):
    mk = lambda *s: (torch.randn(*s, device=D, generator=g) * torch.exp2(torch.randint(-6, 3, s, device=D, generator=g).float())).bfloat16()
    X, W = mk(M, L), mk(N, L); Wt = W.t().contiguous(); Xf, Wf = X.float(), Wt.float(); Xd, Wd = X.double(), W.double()
    a = tm(lambda: X @ Wt); b = tm(lambda: Xf @ Wf)
    for p in (0.012808, 0.002468):
        q = max(1, round(p * M * N)); I = torch.randint(0, M, (q,), device=D, generator=g); J = torch.randint(0, N, (q,), device=D, generator=g); ch = max(1, 2 ** 26 // L)
        def again(x, w):
            out, sure = [], []
            for i in range(0, q, ch):
                P = x[I[i:i + ch]].double() * w[J[i:i + ch]].double(); s = P.sum(-1); c = 2 * L * 2.0 ** -53 * P.abs().sum(-1); lo, hi = r8d(s - c), r8d(s + c); out.append(lo); sure.append(lo == hi)
            return torch.cat(out), torch.cat(sure)
        c = tm(lambda: again(X, W)); v, ok = again(X, W); k = min(400, q); bad = 0
        for i in range(k):
            s = math.fsum((X[I[i]].double() * W[J[i]].double()).tolist()); m, e = math.frexp(s); bad += bool(ok[i]) and float(v[i]) != math.ldexp(round(math.ldexp(m, 8)), e - 8)
        t1, t2, t3 = a[0] / (M * N), b[0] / (M * N), c[0] / q
        print(f"GPU M {M} N {N} L {L} p {100*p:.4f} % | ns per output: bf16 {1e9*t1:.4f} (spread {a[1]/a[0]:.2f}-{a[2]/a[0]:.2f}), fp32 {1e9*t2:.4f}, computed again {1e9*t3:.3f} (spread {c[1]/c[0]:.2f}-{c[2]/c[0]:.2f}) | ratio again/fp32 {t3/t2:.1f}, again/bf16 {t3/t1:.1f} | total time with recomputation / bf16 product {1+c[0]/a[0]:.3f} | not settled {int((~ok).sum())} of {q}, checked {k} wrong {bad}", flush=True)
print("GPU_DONE")
