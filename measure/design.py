"""Blueprint v0: which window and which report make a bf16 matrix unit certifiable? CPU model of the unit in design/cdot.v.

Unit: each step takes 8 products and the running accumulator. Scale k = largest exponent (operand exponents added, not
normalised, as hardware does). Terms are cut toward zero to the grid 2^(k-w), added exactly, the sum is cut to w bits.
Reports per output (software knows T = number of steps):
  none   bound c ||x|| ||w||                     flag   1 bit: something was lost somewhere (bound as above if set)
  exp    L = exponent of the coarsest grid on which something was lost: |error| <= 10 T 2^L
  exp2   L separately for losses that make the result too small / too large
  sum    running sum of (terms lost) * grid, rounded up to 8 significant bits;   sum2   the same, one per direction
'wrong' counts sure-but-wrong answers, 'violated' counts outputs whose true error exceeds the bound. Both must be 0.
Also FP8: weights and inputs quantised to E4M3 (largest magnitude of the tensor -> 448), split into 2 signed 7-bit slices.
"""
import argparse, json, math, time
import numpy as np, torch
from transformers import AutoModelForCausalLM, AutoTokenizer
from real import rnd, selftest
B = 8; W = [24, 26, 28, 30, 31, 32, 33, 34, 35, 36, 38, 40]
E = lambda v: np.where(v == 0, -4000, np.frexp(v)[1])
def up8(v): m, e = np.frexp(v); return np.ldexp(np.ceil(np.ldexp(m, 8)), e - 8)
def unit(Q, K, w):
    n = len(Q); a = np.zeros(n); lost = np.zeros(n, bool); L = np.full((n, 2), -4000); S = np.zeros((n, 2))
    for i in range(0, Q.shape[1], B):
        T = np.concatenate([Q[:, i:i + B], a[:, None]], -1); k = np.maximum(K[:, i:i + B].max(-1), E(a)); k = np.maximum(k, -900); g = np.ldexp(1.0, k - w)[:, None]
        C = np.trunc(T / g) * g; d = T - C; s = C.sum(-1); m, e = np.frexp(s); a = np.ldexp(np.trunc(np.ldexp(m, w)), e - w); r = s - a
        for z, sg in ((0, 1), (1, -1)):
            c = (d * sg > 0).sum(-1); q = r * sg > 0
            L[:, z] = np.maximum(L[:, z], np.where(c > 0, k - w, -4000)); L[:, z] = np.maximum(L[:, z], np.where(q, e - w, -4000))
            S[:, z] = up8(S[:, z] + c * g[:, 0] + q * np.ldexp(1.0, e - w))
        lost |= (d != 0).any(-1) | (r != 0)
    return a, lost, L, S
def e4m3(v):  # nearest even, scaled so that the largest magnitude is 448; returned as integers in units of 2^-9
    v = v / np.abs(v).max() * 448; m, e = np.frexp(v); g = np.ldexp(1.0, np.maximum(e - 4, -9)); return np.rint(v / g) * g * 512
def slices(v, S, b=7): g = np.ldexp(1.0, np.maximum(np.frexp(np.abs(v).max(-1, keepdims=True))[1] - b * S, 0)); return np.trunc(v / g) * g
def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--model"); ap.add_argument("--prompts"); ap.add_argument("--out"); ap.add_argument("--seed", type=int, default=0); a = ap.parse_args()
    from stamp import stamp; stamp(); selftest(); t0 = time.time(); rng = np.random.default_rng(a.seed)
    tok = AutoTokenizer.from_pretrained(a.model); model = AutoModelForCausalLM.from_pretrained(a.model, dtype=torch.bfloat16).eval(); CAP = []
    for m in model.modules():
        if isinstance(m, torch.nn.Linear): m.register_forward_pre_hook(lambda m, x: CAP.append((x[0][0].detach(), m.weight.detach())))
    R = {}; tot = 0; Ln = lambda v: np.sqrt((v ** 2).sum(-1))
    def rec(key, r, lo, hi, s, ref):
        A, Z = rnd(r - lo), rnd(r + hi); un = A != Z; q = R.setdefault(key, np.zeros(3, int)); t = 2.0 ** -45 * (np.abs(r) + lo + hi)
        q += [int(un.sum()), int((~un & (A != ref)).sum()), int(((s < r - lo - t) | (s > r + hi + t)).sum())]
    for line in list(open(a.prompts))[:3]:
        CAP.clear(); ids = tok.apply_chat_template([{"role": "user", "content": json.loads(line)["text"]}], add_generation_prompt=True, return_tensors="pt", return_dict=True)["input_ids"]
        with torch.no_grad(): model(ids)
        for X, Wt in CAP:
            ix = rng.choice(len(X), min(6, len(X)), replace=False); iw = rng.choice(len(Wt), min(16, len(Wt)), replace=False)
            x = X[ix].double().numpy(); w = Wt[iw].double().numpy(); n = x.shape[1]; T = -(-n // B)
            Q = (x[:, None] * w[None]).reshape(-1, n); K = (E(x)[:, None] + E(w)[None]).reshape(-1, n); s = np.array([math.fsum(q) for q in Q]); ref = rnd(s); tot += len(Q)
            G = (Ln(x)[:, None] * Ln(w)[None]).reshape(-1)
            for win in W:
                r, lost, L, S = unit(Q, K, win); c = T * ((B + 1) * 4 * 2.0 ** -win + 2 * 2.0 ** -win) * 1.02 * G; u = 10 * T * np.where(L > -4000, np.ldexp(1.0, L), 0); m = u.max(-1)
                for name, lo, hi in (("none", c, c), ("flag", c * lost, c * lost), ("exp", m, m), ("exp2", u[:, 1], u[:, 0]), ("sum", S.sum(-1), S.sum(-1)), ("sum2", S[:, 1], S[:, 0])): rec((win, name), r, lo, hi, s, ref)
            xq = e4m3(X.double().numpy())[ix]; wq = e4m3(Wt.double().numpy())[iw]; s = np.array([math.fsum(q) for q in (xq[:, None] * wq[None]).reshape(-1, n)]); ref = rnd(s)
            assert max(np.abs(xq).max(), np.abs(wq).max()) <= 229376
            for b, S in ((7, 2), (6, 2), (6, 3)):
                xh, wh = slices(xq, S, b), slices(wq, S, b); r = np.array([math.fsum(q) for q in (xh[:, None] * wh[None]).reshape(-1, n)])
                e = (Ln(xq - xh)[:, None] * Ln(wq)[None] + Ln(xh)[:, None] * Ln(wq - wh)[None]).reshape(-1) * (1 + 2.0 ** -40); rec((S, f"E4M3 {b}-bit slices"), r, e, e, s, ref)
        print(line[:40], time.time() - t0, flush=True)
    print(f"MODEL {a.model} seed {a.seed} outputs {tot}")
    for k, q in R.items(): print("DES", k, f"not sure {100*q[0]/tot:.4f}% wrong {q[1]} violated {q[2]}")
    np.savez(a.out, keys=np.array([str(k) for k in R]), res=np.array(list(R.values())), tot=tot); print("DESIGN_DONE")
if __name__ == "__main__": main()
