"""Is the Python model behind the undecided rates (unit() in hrate.py) the same unit as the Lean definition? Random bf16 operands, normal numbers and zeros, step by step:
value and flag of the model's register against `emit ulines flag` (Lean's own evaluation of KC.Hw.step), whose register is fed back.
usage: model_vs_lean.py EMIT W_LEAN W_MODEL KIND SEQUENCES STEPS SEED    KIND near|wide (exponents) | cancel (large terms cancel) | edge (sum close to
a bf16 rounding boundary) | MODEL_NAME (real inputs and weights of its linear layers). At the end the answer is also decided from Lean's register with H = 1.02 |x||w| and compared
with the exact sum rounded once."""
import json, math, subprocess, sys
import numpy as np
import hrate
from design import E
from real import rnd
em, w, wm, kind, N, T, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7]); n = 8; J = 5; rng = np.random.default_rng(seed)
sh = (N, T * n); s = rng.integers(0, 2, (2,) + sh); m = rng.integers(128, 256, (2,) + sh); lo, hi = (117, 137) if kind != "wide" else (1, 255); e = rng.integers(lo, hi, (2,) + sh); z = rng.random((2,) + sh) < .05; m[z] = 0; e[z] = 0
if kind == "cancel":   # every second step takes back the one before it, except for one operand
    for t in range(1, T, 2):
        a, b = slice(t * n, t * n + n - 1), slice(t * n - n, t * n - 1); m[:, :, a] = m[:, :, b]; e[:, :, a] = e[:, :, b]; s[:, :, a] = s[:, :, b]; s[0][:, a] ^= 1
if kind == "edge":     # (2k+1) 2^j is halfway between two bf16 numbers; everything else is 2^-14 to 2^-34 times smaller, or cancels exactly
    e = np.where(z, 0, rng.integers(110, 120, (2,) + sh) + 0); k = rng.integers(128, 256, N); at = rng.integers(0, T * n - 1, N); r = np.arange(N); g = rng.integers(0, 2, N)
    for o, mm, ee in ((0, k, 134), (1, 128, 134)): m[o, r, at] = mm; e[o, r, at] = ee; s[o, r, at] = g * (o == 0)
    m[0, r, at + 1] = 128; m[1, r, at + 1] = 128; e[0, r, at + 1] = 126; e[1, r, at + 1] = 134; s[0, r, at + 1] = g; s[1, r, at + 1] = 0
v = np.where(s == 1, -1.0, 1.0) * np.ldexp(m.astype(float), e - 134)
if "/" in kind:
    import torch; from transformers import AutoModelForCausalLM, AutoTokenizer
    tok = AutoTokenizer.from_pretrained(kind); model = AutoModelForCausalLM.from_pretrained(kind, dtype=torch.bfloat16).eval(); C = []; V = [[], []]
    for q in model.modules():
        if isinstance(q, torch.nn.Linear): q.register_forward_pre_hook(lambda q, x: C.append((x[0][0].detach(), q.weight.detach())))
    ids = tok.apply_chat_template([{"role": "user", "content": json.loads(open("prompts.jsonl").readline())["text"]}], add_generation_prompt=True, return_tensors="pt", return_dict=True)["input_ids"]
    with torch.no_grad(): model(ids)
    for i in range(N):
        X, Wt = C[rng.integers(len(C))]; L0 = X.shape[1]; b0 = rng.integers(0, L0 // (T * n)) * T * n if L0 >= T * n else 0
        for o, A in ((0, X), (1, Wt)): V[o].append(A[rng.integers(len(A)), b0:b0 + T * n].double().numpy())
    v = np.array(V); f, ex = np.frexp(v); s = (v < 0).astype(int); m = np.abs(f * 256).astype(int); e = np.where(v == 0, 0, ex + 126); assert v.shape == (2,) + sh and (np.abs(f * 256) == m).all() and e.min() >= 0
Q = v[0] * v[1]; K = E(v[0]) + E(v[1]); reg = [0] * N; cmp = bad = flags = 0
for t in range(T):
    L = []
    for i in range(N):
        q = 0
        for j in reversed(range(n)):
            for o in (1, 0): k = t * n + j; q = q << 17 | int(s[o, i, k]) << 16 | int(m[o, i, k]) << 8 | int(e[o, i, k])
        L.append(format(reg[i] << (2 * n * 17) | q, "x"))
    out = subprocess.run([em, "ulines", "flag"] + [str(x) for x in (n, 8, 8, w, 4, 10, J)], input="\n".join(L) + "\n", capture_output=True, text=True).stdout.split(); assert len(out) == N
    reg = [int(x, 16) for x in out]; a, lost = hrate.unit(Q[:, :(t + 1) * n], K[:, :(t + 1) * n], wm)
    for i, r in enumerate(reg):
        f = r & 1; ex = r >> 1 & 1023; mm = r >> 11 & (1 << w) - 1; val = (-1.0 if r >> (11 + w) else 1.0) * np.ldexp(float(mm), ex - 268 - (w - 16)); cmp += 1; bad += (val != a[i]) or (f != int(lost[i])); flags += f
B0 = T * 38 * 2.0 ** -w * 1.02 * np.sqrt((v[0] ** 2).sum(-1)) * np.sqrt((v[1] ** 2).sum(-1)); und = wrong = mid = 0
for i, r in enumerate(reg):
    val = (-1.0 if r >> (11 + w) else 1.0) * np.ldexp(float(r >> 11 & (1 << w) - 1), (r >> 1 & 1023) - 268 - (w - 16)); c = B0[i] if r & 1 else 0.0; A, D = rnd(np.array([val - c, val + c])); x = math.fsum(Q[i]); und += A != D; wrong += A == D and A != rnd(np.array([x]))[0]
    mm = abs(np.frexp(x)[0]) * 256; mid += abs(mm - np.floor(mm) - .5) < 2 ** -9
print(f"MVL lean w {w} model w {wm} {kind} seed {seed} | compared {cmp} / expected {N*T} / mismatches {bad} ; flag on in {flags} | final answers {N}: undecided {und}, wrong {wrong}, exact sum within 2^-9 ulp of a boundary {mid} | {'PASS' if bad == 0 and wrong == 0 and cmp == N * T else 'FAIL'}")
