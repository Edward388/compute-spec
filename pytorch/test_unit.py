"""Is the software unit (unit.h) the circuit? One clock step and the output circuit, on the same inputs: software, Lean's own evaluation of the definition, and the synthesized Verilog file.
Then whole sums: software unit with its later passes against the exact sum by Python integers. usage: test_unit.py up|all EMIT LIB SEED STEPS SUMS [broken]   up: the recommended unit, normal numbers and zeros; all: the unit for any input     (Verilog part: vectors are written to FILE and run by test_unit.sbatch)"""
import ctypes, subprocess, sys
ALL = sys.argv.pop(1) == "all"
from fractions import Fraction as Fr
import numpy as np
em, lib, seed, N, NS = sys.argv[1], ctypes.CDLL(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]); rng = np.random.default_rng(seed); P = lambda a: a.ctypes.data_as(ctypes.c_void_p); broken = len(sys.argv) > 6
def ops(sh, kind):                                       # stored bf16 operands
    s = rng.integers(0, 2, sh); m = rng.integers(0, 128, sh)
    e = {"any": lambda: rng.integers(0, 256, sh), "near": lambda: rng.integers(120, 134, sh), "low": lambda: rng.integers(0, 70, sh), "model": lambda: np.clip(np.round(rng.normal(120, 4, sh)), 0, 254).astype(int), "high": lambda: rng.integers(180, 255, sh)}[kind]()
    z = rng.random(sh) < .06; e = np.where(z, 0, e); m = np.where(z & (rng.random(sh) < .7), 0, m)
    if not ALL: e = np.where(e == 255, 254, e); m = np.where(e == 0, 0, m)
    return (s << 15 | e << 7 | m).astype(np.uint16)
kinds = ["any", "near", "low", "model", "high"]; tot = bad = 0; T = 16; per = N // (len(kinds) * T); vec = open(f"vec_{seed}.txt", "w")
for kd in kinds:                                         # registers are reached by running, so they are ones that occur; every 7th sequence takes back what it added, except one operand
    x, y = ops((per, T, 8), kd), ops((per, T, 8), kd); x[::7, 1::2] = x[::7, ::2] ^ 0x8000; y[::7, 1::2] = y[::7, ::2]; x[::7, 1::2, 7] ^= (x[::7, 1::2, 7] & 0x7f80 != 0).astype(np.uint16)
    reg = np.tile(np.array([0, 0, 126 if ALL else 0, 0, 0], np.uint64), (per, 1))
    for t in range(T):
        L = []
        for i in range(per):
            q = 0
            for j in reversed(range(8)):
                for v in (int(y[i, t, j]), int(x[i, t, j])): q = q << 16 | (v >> 15) << 15 | (v & 127) << 8 | (v >> 7 & 255) if ALL else q << 17 | (v >> 15) << 16 | (v & 127 | (128 if v >> 7 & 255 else 0)) << 8 | (v >> 7 & 255)
            s, m, e, f, p = map(int, reg[i]); L.append(format(((((s << 38 | m) << 10 | e) << 1 | f) << 1 | p) << 256 | q if ALL else (((s << 38 | m) << 10 | e) << 1 | f) << 272 | q, "x"))
        r = subprocess.run([em, "ulines", "upx+sub" if ALL else "up", "8", "8", "8", "38", "4", "10", "2"], input="\n".join(L) + "\n", capture_output=True, text=True).stdout.split(); assert len(r) == per
        a, b = x[:, t].copy(order="C"), y[:, t].copy(order="C"); out = np.zeros((per, 5), np.uint64); lib.one_step(P(reg), P(a), P(b), P(out), ctypes.c_long(per))
        for i in range(per):
            v = int(r[i], 16) << (not ALL); w = [v >> 50, v >> 12 & (1 << 38) - 1, v >> 2 & 1023, v >> 1 & 1, v & 1]; o = list(map(int, out[i]))
            if broken and i == 0: o[1] ^= 1
            tot += 1; bad += w != o; vec.write(L[i].zfill(81) + " " + r[i].zfill(13) + "\n")
        reg = out
        if t % 4 == 3:
            K = np.full(per, t + 1, np.uint32) if t < 15 else rng.integers(1, 2 ** 17, per).astype(np.uint32); L = []
            for i in range(per): s, m, e, f, p = map(int, reg[i]); L.append(format((((((s << 38 | m) << 10 | e) << 1 | f) << 21 | int(K[i]) * 10) << 1 | p) >> (not ALL), "x"))
            r = subprocess.run([em, "outlines", "upx" if ALL else "up"] + "38 10 21 8 8 6 5 3971".split(), input="\n".join(L) + "\n", capture_output=True, text=True).stdout.split(); o = np.zeros(per, np.uint32); lib.one_out(P(reg), P(K), P(o), ctypes.c_long(per)); assert len(r) == per
            tot += per; bad += sum(int(v, 16) != int(u) for v, u in zip(r, o))
exp = len(kinds) * per * T + len(kinds) * per * 4
print(f"UNIT {'all' if ALL else 'up'} seed {seed} software against Lean, step and output | compared {tot} / expected {exp} / mismatches {bad} | {'PASS' if tot == exp and not bad else 'FAIL'}")
def val(v): e = v >> 7 & 255; m = v & 127; return (-1 if v >> 15 else 1) * Fr(m if e == 0 else m + 128) * Fr(2) ** (max(e, 1) - 134)
def rnd(q):
    if q == 0: return 0
    s, q = q < 0, abs(q); n = q / Fr(2) ** -133; k = max(0, (n.numerator // n.denominator).bit_length() - 8); u = n / 2 ** k; f = u.numerator // u.denominator; r = u - f; f += r > Fr(1, 2) or (r == Fr(1, 2) and f & 1)
    if f == 256: f, k = 128, k + 1
    e = k + 1 if f >= 128 else 0; return s << 15 | (255 << 7 if e >= 255 else e << 7 | f & 127)
tot = bad = 0; C = np.zeros(6, np.int64)
for kd in kinds:
    for K in (8, 13, 64, 200):
        M = NS // (len(kinds) * 4); x = ops((M, K), kd); y = ops((1, K), kd); fin = lambda a: np.where((a >> 7 & 255) == 255, a & 0xbfff, a).astype(np.uint16); x, y = fin(x), fin(y)
        if K >= 64: x[::3, K // 2:] = x[::3, :K // 2] ^ 0x8000; y[0, K // 2:] = y[0, :K // 2]; x[::3, 5] ^= np.where(x[::3, 5] & 0x7f80, 3, 0).astype(np.uint16)
        o = np.zeros((M, 1), np.uint16); q = o.copy(); lib.unit_matmul(P(x), P(y), P(o), *map(ctypes.c_long, (M, 1, K)), P(np.zeros(M, np.uint8)), P(np.zeros(1, np.uint8)), P(C)); lib.exact_matmul(P(x), P(y), P(q), *map(ctypes.c_long, (M, 1, K)))
        for i in range(M):
            r = rnd(sum((val(int(a)) * val(int(b)) for a, b in zip(x[i], y[0])), Fr(0))); g = lambda v: 0 if v == 0x8000 else v; tot += 1; bad += not (g(r) == g(int(o[i, 0])) == g(int(q[i, 0])))
print(f"SUMS {'all' if ALL else 'up'} seed {seed} software unit and exact routine against Python fractions | compared {tot} / expected {len(kinds) * 4 * (NS // (len(kinds) * 4))} / mismatches {bad} | first pass {C[0]}, later passes {C[1]}, in software {C[2]}, most passes {C[3]} | {'PASS' if not bad else 'FAIL'}")
