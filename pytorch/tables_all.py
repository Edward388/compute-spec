"""silu and the other bf16 functions that are one table: every one of the 65,536 inputs, through PyTorch's own names, on the CPU and on the GPU. usage: tables_all.py"""
import sys, torch, torch.nn.functional as F
bf = torch.arange(65536).to(torch.int16).view(torch.bfloat16); own = F.silu(bf); import same
lib = same.install("silu,sigmoid,tanh,cos,sin,exp,rsqrt"); ok = True; v = lambda t: t.cpu().view(torch.int16)
for n in same.TABLES:
    f = F.silu if n == "silu" else getattr(torch, n); a, b = v(f(bf)), v(f(bf.cuda())); d = int((a != b).sum()); c = b.clone(); c[12345] ^= 1; caught = int((a != c).sum()) == d + 1; ok &= d == 0 and caught and a.numel() == b.numel() == 65536
    print(f"TABLE {n}: compared {a.numel()} / expected 65536 / different {d}" + (f", first at input {int((a != b).nonzero()[0]):#06x}" if d else "") + f" | one bit changed on purpose: {'noticed' if caught else 'NOT NOTICED'} | {'PASS' if d == 0 and caught else 'FAIL'}")
print("TABLES", "PASS" if ok else "FAIL", "| ordinary silu gives another value on the CPU for", int((v(own) != v(F.silu(bf))).sum()), "inputs"); sys.exit(not ok)
