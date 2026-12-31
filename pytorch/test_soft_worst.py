"""Rows made against the new softmax kernel: the weight of the largest entry lies within a few last places of fp64 of the middle between two bf16 numbers. usage: test_soft_worst.py      needs a GPU
What each narrower bound has to get wrong is worked out first, on the CPU, by a program of its own (whole numbers for the exact sum, fp64 in the order of the kernel's additions); only then does the card run. Both numbers have to agree, for every bound."""
import ctypes, hashlib, math, random, sys, numpy as np, torch, cspec, same
from fractions import Fraction as Q
R = random.Random(12); I = ctypes.c_int; F = (1.0, 0.5, 0.25, 0.1, 0.03, 0.01, 0.0); bad = 0; KS = (40, 512, 2048); ROWS = 128
def exp(a): x = torch.tensor(np.atleast_1d(np.array(a, dtype=np.float32))); o = torch.empty_like(x); same.cpu().s_fun(I(2), same.P(x), same.P(o), same.L(x.numel())); return o.numpy().astype(np.float64)
whole = lambda v: int(math.ldexp(v, 149))      # every fp32 number is a whole multiple of 2^-149
def row(K):
    free = 14; a = [0.0] + [-R.random() * 5 for _ in range(K - 1 - free)]; s = sum(map(whole, exp(a))); one = whole(1.0); e = 0
    c = [Q(2 ** k, o) for k in range(8, 24) for o in range(257, 512, 2)]; t = min(x for x in c if x * one > s + one // 100); left = int(t * one * (1 + Q(R.randint(-4, 4), 2 ** 54))) - s; b = []
    for _ in range(free):
        v = -math.inf
        if left > 0:
            v = float(np.float32(min(0.0, math.log(left / one)))) if left >= 1 else -math.inf
            while whole(exp(v)[0]) > left: v = float(np.nextafter(np.float32(v), np.float32(-np.inf)))
            left -= whole(exp(v)[0])
        b.append(v)
    a += b; R.shuffle(a); return a
def to_bf16(v): e = np.maximum(np.frexp(v)[1] - 8, -133); return np.ldexp(np.rint(np.ldexp(v, -e)), e)      # halfway to the even one; below 2^-126 the grid stays 2^-133
def exactly(y, s): return to_bf16(y / float(Q(s, 2 ** 149)))      # the rule as written in sameops.h: the exact sum (here in whole numbers) rounded to fp64, the quotient in fp64, that one rounded to bf16. NOT the quotient rounded once: rows made this near to a middle tell the two apart
def tree(y):
    n = (len(y) + 255) // 256; z = np.zeros(256); p = np.concatenate([y, np.zeros(256 * n - len(y))]).reshape(n, 256)
    for r in p: z = z + r
    d = 128
    while d: z[:d] = z[:d] + z[d:2 * d]; d //= 2
    return z[0]
D = {K: np.array([row(K) for _ in range(ROWS)], dtype=np.float32) for K in KS}; right, want = {}, {f: [0, 0] for f in F}
for K, X in D.items():
    out = np.zeros((ROWS, K))
    for i, x in enumerate(X):
        y = exp(x - x.max()); out[i] = exactly(y, sum(map(whole, y))); s = tree(y)
        for f in F:
            e = f * (1.01 * float((K + 255) // 256 + 12) * 2.0 ** -53); lo, hi = s * (1.0 - e), s * (1.0 + e); p, r = to_bf16(y / hi), to_bf16(y / lo)
            if (p != r).any(): want[f][1] += 1
            else: want[f][0] += int((p != out[i]).sum())
    right[K] = out
n = ROWS * sum(KS); print(f"WORST rows {ROWS * len(KS)}, weights {n}, input {hashlib.sha256(b''.join(D[K].tobytes() for K in KS)).hexdigest()[:16]} | worked out before the card runs: " + ", ".join(f"{f} x bound: {a} wrong, {b} rows exactly" for f, (a, b) in want.items()), flush=True)
same.COUNT_ONE = True; same.WAY["soft"] = True
def card(f):
    same.FACTOR = f; same.settle(); same.WAYS.clear(); w = 0
    for K, X in D.items(): w += int((same.softmax16(torch.tensor(X).cuda()).double().cpu().numpy() != right[K]).sum())
    return [w, same.settle()["softmax"][0]], same.WAYS["softmax, one kernel"]
for f in F: g, k = card(f); ok = g == want[f] and k == ROWS * len(KS) and (f < 1 or g[0] == 0) and (f > 0 or g[0] > 0); bad += not ok; print(f"WORST bound times {f}: wrong weights {g[0]} / expected {want[f][0]}, rows exactly again {g[1]} / expected {want[f][1]}, rows by the quick way {k} | {'PASS' if ok else 'FAIL'}", flush=True)
e = sum(int((same.softmax16(torch.tensor(X)).double().numpy() != right[K]).sum()) for K, X in D.items()); bad += e > 0; print(f"WORST the exact routine on the CPU against the whole numbers: compared {n}, different {e} | {'PASS' if not e else 'FAIL'}")
K0 = same.K
for what, a, b in (("one thread adds nothing", "s += (double)cr_exp(a[k] - m); S[t] = s;", "s += (double)cr_exp(a[k] - m); S[t] = t == 17 ? 0 : s;"), ("the last round of additions is missing", "for (int d = 128; d; d >>= 1) { if (t < d) S[t] += S[t + d]; __syncthreads(); }\n  double e = f", "for (int d = 128; d > 1; d >>= 1) { if (t < d) S[t] += S[t + d]; __syncthreads(); }\n  double e = f")):
    assert K0.count(a) == 1; same.K = K0.replace(a, b); same._g = None; g, k = card(1.0); ok = g[0] > 0; bad += not ok; print(f"WORST spoilt, {what}: wrong weights {g[0]} (has to be noticed) | {'PASS' if ok else 'FAIL'}", flush=True)
print(f"WORST {torch.cuda.get_device_name()} {'ALL PASS' if not bad else 'FAIL'}"); sys.exit(bool(bad))
