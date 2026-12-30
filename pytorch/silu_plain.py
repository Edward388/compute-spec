"""What ordinary PyTorch gives for silu on all 65,536 bf16 inputs, against the exact value rounded once; the inputs whose exact result is subnormal one by one. usage: silu_plain.py cpu|cuda"""
import sys, torch, torch.nn.functional as F
from fractions import Fraction as Fr
import mpmath as mp
mp.mp.prec = 400; dev = sys.argv[1]; b = torch.arange(65536, dtype=torch.int32); b = torch.where(b >= 32768, b - 65536, b).to(torch.int16); x = b.view(torch.bfloat16)
def rnd(v):
    if v == 0: return 0
    s, v = v < 0, abs(v); m, e = mp.frexp(v); k = max(e - 8, -133); n = mp.ldexp(v, -k); f = int(mp.floor(n)); d = n - f; f += d > 0.5 or (d == 0.5 and f & 1); w = mp.ldexp(f, k); return s, w
o = F.silu(x.to(dev)).cpu(); one = torch.stack([F.silu(x[i:i + 1].to(dev))[0].cpu() for i in range(0xc200, 0xc300)]); n = d = 0; print("SILU", dev, torch.__version__, torch.cuda.get_device_name() if dev == "cuda" else "")
for i in range(65536):
    v = float(x[i]); 
    if v != v or abs(v) == float("inf"): continue
    X = mp.mpf(v); e = rnd(X / (1 + mp.exp(-X))); w = 0.0 if e == 0 else float(-e[1] if e[0] else e[1]); n += 1; g = float(o[i]); d += g != w
    if 0 < abs(w) < 2.0 ** -126: print(f"SILU {dev} input {v}: exactly rounded {w:.4e}, PyTorch {g:.4e} (one number alone: {float(one[i - 0xc200]) if 0xc200 <= i < 0xc300 else None})")
print(f"SILU {dev}: finite inputs compared {n} / expected 65280 / different from the exact value rounded once {d}")
