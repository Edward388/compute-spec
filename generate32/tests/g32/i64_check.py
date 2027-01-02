"""int64 -> fp32 by the printed i64to32.c (through gen_ops, as the model uses it) against an exact reference in Python whole
numbers (24 significant bits, half to even) and against PyTorch's own conversion.
usage: python i64_check.py COMPUTE_SPEC_PYTORCH_DIR GENERATE_G_DIR N SEED
Prints compared / expected / differing for each side; ends with PASSED only if every number was compared and none differ."""
import os, sys, random, struct
P, G, N, SEED = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
os.environ["CSPEC_GENERATED32"] = G
sys.path.insert(0, P)
import torch, gen_ops

def ref(v):                       # v rounded once to fp32, half to even, as the bits
    s = 1 if v < 0 else 0; a = -v if v < 0 else v
    if a == 0: return s << 31 if False else 0          # int 0 is +0
    L = a.bit_length() - 1
    if L <= 23: q, up = a << (23 - L), 0
    else:
        sh = L - 23; q, r = a >> sh, a & ((1 << sh) - 1); h = 1 << (sh - 1)
        up = 1 if r > h or (r == h and q & 1) else 0
    m = ((L + 127) << 23) + (q - (1 << 23)) + up      # a carry into the next binade is still right
    return (s << 31) | m

rng = random.Random(SEED); vals = []
for e in range(64):                                    # every bit length, both signs, with ties and near-ties
    for d in (-2, -1, 0, 1, 2):
        for base in (1 << e, (1 << e) | 1, (3 << e) if e < 62 else 1 << e):
            x = base + d
            if -(1 << 63) <= x < (1 << 63): vals.append(x)
            if -(1 << 63) <= -x < (1 << 63): vals.append(-x)
    if e >= 25:                                        # exact halfway numbers, even and odd kept part
        for q in (1 << 23, (1 << 23) + 1, (1 << 24) - 1, (1 << 24) - 2):
            for extra in (0, 1, -1):
                x = (q << (e - 23)) + (1 << (e - 24)) + extra
                if x < (1 << 63): vals += [x, -x]
vals += [0, 1, -1, (1 << 63) - 1, -(1 << 63)]
vals += list(range(0, 40960))                          # the position numbers
while len(vals) < N:
    b = rng.randrange(0, 64); x = rng.getrandbits(b) if b else 0
    vals.append(-x if rng.random() < 0.5 and x < (1 << 63) else min(x, (1 << 63) - 1))
vals = vals[:max(N, len(vals))]
t = torch.tensor(vals, dtype=torch.int64)
want = [ref(v) for v in vals]
with gen_ops.Gen():
    got = t.to(torch.float32)
torch_own = t.to(torch.float32)
g = got.view(torch.int32).tolist(); o = torch_own.view(torch.int32).tolist()
g = [x & 0xffffffff for x in g]; o = [x & 0xffffffff for x in o]
dg = sum(1 for a, b in zip(g, want) if a != b); do = sum(1 for a, b in zip(o, want) if a != b)
print(f"printed i64to32.c vs exact reference: compared {len(g)} / expected {len(vals)} / differing {dg}")
print(f"PyTorch {torch.__version__} own conversion vs exact reference: compared {len(o)} / expected {len(vals)} / differing {do}")
print("DONE", dict(gen_ops.DONE))
ok = len(g) == len(vals) and dg == 0
print("PASSED" if ok else "FAILED"); sys.exit(0 if ok else 1)
