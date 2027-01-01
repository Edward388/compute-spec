"""fv2_xscale.h on the CPU (compiled with the system C compiler, called through ctypes) against fv2.xscale and fv2.split, bit for bit: e, hi, lo, bad.
Rows: random of many sizes of numbers, subnormal rows, rows at the top of bf16, all zero, with an infinity, with a NaN, single large values, ties. usage: test_fv2_xscale.py"""
import ctypes, os, subprocess, sys, tempfile, torch, fv2
H = os.path.dirname(os.path.abspath(__file__)); d = tempfile.mkdtemp(); c = os.path.join(d, "x.c"); so = os.path.join(d, "x.so")
open(c, "w").write('#include "fv2_xscale.h"\nvoid rows(const unsigned short *x, signed char *hi, signed char *lo, int *e, unsigned char *bad, int M, int K) { for (int r = 0; r < M; r++) { unsigned mb = 0; for (int k = 0; k < K; k++) { unsigned a = x[r * K + k] & 0x7fffu; if (a > mb) mb = a; } int b = mb >= 0x7f80u, ee = b ? 0 : fv2_x_e(mb); e[r] = ee; bad[r] = b; for (int k = 0; k < K; k++) fv2_x_split(b ? 0 : fv2_x_q(x[r * K + k], ee), hi + r * K + k, lo + r * K + k); } }\n')
subprocess.run([os.environ.get("CC", "cc"), "-O2", "-shared", "-fPIC", "-I", H, c, "-o", so], check=True); lib = ctypes.CDLL(so)
g = torch.Generator().manual_seed(7); K = 96; rows = []
for lo_, hi_ in ((-6, 6), (-40, 40), (-133, -120), (100, 127), (-126, -110), (-140, 127)):
    for _ in range(400): rows.append((torch.randn(K, generator=g, dtype=torch.float64) * torch.exp2(torch.randint(lo_, hi_, (K,), generator=g).double())).bfloat16())
z = torch.zeros(K, dtype=torch.bfloat16); rows += [z, z.clone()]
for v in (float("inf"), float("-inf"), float("nan")): r = rows[3].clone(); r[5] = v; rows.append(r)
for v in (3.0e38, -3.3e38, 1e-40, -9.2e-41, 1.0, 32639.0, 32640.0, 65280.0): r = rows[7].clone() * 0; r[0] = v; r[1] = v / 3; r[2] = -v / 7; rows.append(r.bfloat16())
bits = torch.arange(0, 0x7f80, dtype=torch.int32).to(torch.int16).view(torch.bfloat16); rows += list(bits[: (len(bits) // K) * K].view(-1, K))      # every finite positive bf16 once, in rows
x = torch.stack(rows).contiguous(); M = x.shape[0]
hi = torch.empty(M, K, dtype=torch.int8); lo = torch.empty_like(hi); e = torch.empty(M, dtype=torch.int32); bad = torch.empty(M, dtype=torch.uint8)
P = lambda t: ctypes.c_void_p(t.data_ptr()); lib.rows(P(x.view(torch.int16)), P(hi), P(lo), P(e), P(bad), ctypes.c_int(M), ctypes.c_int(K))
re, rq, rb = fv2.xscale(x); rh, rl = fv2.split(rq)
n = {"e": int((re.to(torch.int32) != e).sum()), "hi": int((rh.to(torch.int8) != hi).sum()), "lo": int((rl.to(torch.int8) != lo).sum()), "bad": int((rb.to(torch.uint8) != bad).sum())}
print(f"XSCALE rows {M}, numbers {M * K}, different {n} | {'PASS' if not any(n.values()) else 'FAIL'}"); sys.exit(any(n.values()))
