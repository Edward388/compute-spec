"""The matrix product as PyTorch sees it (cspec.py), with subnormal numbers, infinities and NaN planted in some rows: the entrance check must stop exactly those rows, and every output must be the exact sum
rounded once (Python fractions; infinities and NaN by the IEEE rules). usage: test_matmul.py cpu|cuda SEED"""
import ctypes, math, sys, numpy as np, torch, cspec
import same      # says the setting
from fractions import Fraction as Fr
dev, seed = sys.argv[1], int(sys.argv[2]); rng = np.random.default_rng(seed)
def val(v): e = v >> 7 & 255; m = v & 127; return (-1 if v >> 15 else 1) * Fr(m if e == 0 else m + 128) * Fr(2) ** (max(e, 1) - 134)
def rnd(q):
    if q == 0: return 0
    s, q = q < 0, abs(q); n = q / Fr(2) ** -133; k = max(0, (n.numerator // n.denominator).bit_length() - 8); u = n / 2 ** k; f = u.numerator // u.denominator; r = u - f; f += r > Fr(1, 2) or (r == Fr(1, 2) and f & 1)
    if f == 256: f, k = 128, k + 1
    e = k + 1 if f >= 128 else 0; return s << 15 | (255 << 7 if e >= 255 else e << 7 | f & 127)
def ref(x, y):
    p = n = 0; q = Fr(0)
    for a, b in zip(x, y):
        a, b = int(a), int(b); A, F = a >> 7 & 255, b >> 7 & 255
        if A == 255 or F == 255:
            if (A == 255 and a & 127) or (F == 255 and b & 127) or not a & 0x7fff or not b & 0x7fff: return "nan"
            if (a ^ b) >> 15: n = 1
            else: p = 1
        else: q += val(a) * val(b)
    return "nan" if p and n else 0x7f80 if p else 0xff80 if n else rnd(q)
tot = bad = exp = ref_rows = want = 0
for K in (7, 64, 300):
    for c in (120, 60):                                 # 60: results near and below the smallest normal number
        M, N = 24, 20; g = lambda s: (rng.integers(0, 2, s) << 15 | np.clip(np.round(rng.normal(c, 4, s)), 1, 250).astype(int) << 7 | rng.integers(0, 128, s)).astype(np.uint16); x, w = g((M, K)), g((N, K)); x[rng.random(x.shape) < .05] = 0
        for a, rows in ((x, (3, 9, 15, 20)), (w, (2, 11))):
            for i, v in zip(rows, (0x0005, 0x7f80, 0xff80, 0x7fc1)): a[i, rng.integers(K)] = v
        T = lambda a: torch.from_numpy(a.astype(np.int32)).to(torch.int32).apply_(lambda z: z - 65536 if z >= 32768 else z).to(torch.int16).view(torch.bfloat16).to(dev)
        b = cspec.C["refused"]; o = cspec.matmul(T(x), T(w)).view(torch.int16).cpu().numpy().astype(np.uint16); ref_rows += cspec.C["refused"] - b; want += M * N - (M - 4) * (N - 2); exp += M * N
        for i in range(M):
            for j in range(N): r, q = ref(x[i], w[j]), int(o[i, j]); tot += 1; bad += ((q & 0x7fff) <= 0x7f80) if r == "nan" else (q != r and not (r == 0 and q == 0x8000))
print(f"MATMUL {dev} seed {seed}: compared {tot} / expected {exp} / mismatches {bad} | stopped at the entrance {ref_rows}, expected {want} | first pass {cspec.C['first']}, later passes {cspec.C['later']}, in software {cspec.C['software']} | fp64 with a bound {cspec.C.get('fp64', 0)}, then exactly {cspec.C.get('exactly_again', 0)} | {'PASS' if tot == exp and not bad and (ref_rows == want or cspec.FAST or cspec.ANY) else 'FAIL'}")
