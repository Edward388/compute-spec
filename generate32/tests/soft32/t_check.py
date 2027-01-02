"""t (soft_thi.c ++ soft_tlo.c) for the sum rows of ties.py against the exact sum of the e rounded once to fp64 (Python Fraction)."""
import ctypes, os, sys, struct, torch
from fractions import Fraction as F
sys.argv += []; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ties
so = sys.argv[1]; hi = ctypes.CDLL(os.path.join(so, "libgenmv_softthi.so")); lo = ctypes.CDLL(os.path.join(so, "libgenmv_softtlo.so"))
d = torch.load(sys.argv[2]); n = bad = 0
for s, k in zip(d["rows"], d["kinds"]):
    e = torch.tensor([[ties.ex(x) for x in s]], dtype=torch.float32).view(torch.int32).contiguous(); K = e.shape[1]
    th = torch.empty(1, dtype=torch.int32); tl = torch.empty(1, dtype=torch.int32)
    hi.g_softt(ctypes.c_void_p(e.data_ptr()), ctypes.c_void_p(th.data_ptr()), ctypes.c_long(1), ctypes.c_long(K))
    lo.g_softt(ctypes.c_void_p(e.data_ptr()), ctypes.c_void_p(tl.data_ptr()), ctypes.c_long(1), ctypes.c_long(K))
    t = ((int(th[0]) & 0xffffffff) << 32) | (int(tl[0]) & 0xffffffff)
    want = ties.dbits(float(sum((F(ties.ex(x)) for x in s), F(0))))
    n += 1; bad += t != want
print(f"rows {n} | t compared {n} | differ {bad}")
