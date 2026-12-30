"""Same outputs, same layers, same lengths: software bound against unit reports, with the register bits each needs.

Registers per output: sign + w significand + 10 exponent bits, plus the report (loss register: b significand bits + 10
exponent bits, rounded up at every step). software = fp32 pairwise tree sum of exact products, bound g(h) sum|x w|
(the method behind the 1.6% / 2.3% figures measured earlier on other outputs).
flagsum = per step, (9 terms) x grid is added when a flag is raised, which is what the circuit in lean/KC/Circuit.lean
reports; losssum = only the terms that lost something are counted.
"""
import argparse, json, math, time
import numpy as np, torch
from transformers import AutoModelForCausalLM, AutoTokenizer
from real import rnd, selftest
from design import E
B = 8; W = [22, 23, 24, 25, 26, 28, 30, 32, 34, 36, 38, 40]; MB = [2, 3, 4, 8]
def up(v, b): m, e = np.frexp(v); return np.ldexp(np.ceil(np.ldexp(m, b)), e - b)
def unit(Q, K, w):
    n = len(Q); a = np.zeros(n); lost = np.zeros(n, bool); CM = np.zeros((n, 2)); CE = np.full((n, 2), -9000); L = np.full(n, -4000); S = {(k, b): np.zeros((n, 2)) for k in ("losssum", "flagsum") for b in MB}
    for i in range(0, Q.shape[1], B):
        T = np.concatenate([Q[:, i:i + B], a[:, None]], -1); k = np.maximum(np.maximum(K[:, i:i + B].max(-1), E(a)), -900); g = np.ldexp(1.0, k - w)
        C = np.trunc(T / g[:, None]) * g[:, None]; d = T - C; s = C.sum(-1); m, e = np.frexp(s); a = np.ldexp(np.trunc(np.ldexp(m, w)), e - w); r = s - a; g2 = np.ldexp(1.0, e - w)
        for z, sg in ((0, 1), (1, -1)):
            c = (d * sg > 0).sum(-1); q = r * sg > 0
            # exactly lossAdd of lean/KC/Unit.lean: align to the largest exponent rounding up, add, halve up to three times
            el = np.where(CM[:, z] > 0, CE[:, z], -9000); et = np.where(c > 0, k - w - 4, -9000); eq = np.where(q, e - w - 7, -9000); X = np.maximum(np.maximum(el, et), eq)
            v = np.ceil(np.ldexp(CM[:, z], el - X)) + np.ceil(np.ldexp(c * 16.0, et - X)) + np.ceil(np.ldexp(q * 128.0, eq - X))
            for _ in range(3): h = v >= 256; v = np.where(h, np.ceil(v / 2), v); X = X + h
            CM[:, z], CE[:, z] = v, X
            for b in MB:
                S["losssum", b][:, z] = up(S["losssum", b][:, z] + c * g + q * g2, b); S["flagsum", b][:, z] = up(S["flagsum", b][:, z] + (c > 0) * T.shape[1] * g + q * g2, b)
        h = (d != 0).any(-1); lost |= h | (r != 0); L = np.maximum(L, np.where(h, k - w, -4000)); L = np.maximum(L, np.where(r != 0, e - w, -4000))
    return a, lost, L, S, np.where(CM > 0, np.ldexp(CM, np.where(CM > 0, CE, 0)), 0)
def tree32(Q):
    Q = Q.astype(np.float32)
    while Q.shape[1] > 1:
        if Q.shape[1] % 2: Q = np.concatenate([Q, np.zeros((len(Q), 1), np.float32)], 1)
        Q = Q[:, 0::2] + Q[:, 1::2]
    return Q[:, 0].astype(np.float64)
def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--model"); ap.add_argument("--prompts"); ap.add_argument("--out"); ap.add_argument("--seed", type=int, default=0); ap.add_argument("--block", type=int, default=8); ap.add_argument("--windows", default=""); a = ap.parse_args(); global B, W; B = a.block; W = [int(v) for v in a.windows.split(",")] if a.windows else W
    from stamp import stamp; stamp(); selftest(); t0 = time.time(); rng = np.random.default_rng(a.seed); lens = {}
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
            x = X[rng.choice(len(X), min(6, len(X)), replace=False)].double().numpy(); w = Wt[rng.choice(len(Wt), min(12, len(Wt)), replace=False)].double().numpy(); n = x.shape[1]; T = -(-n // B); lens[n] = lens.get(n, 0) + len(x) * len(w)
            Q = (x[:, None] * w[None]).reshape(-1, n); K = (E(x)[:, None] + E(w)[None]).reshape(-1, n); s = np.array([math.fsum(q) for q in Q]); ref = rnd(s); tot += len(Q); G = (Ln(x)[:, None] * Ln(w)[None]).reshape(-1)
            h = math.ceil(math.log2(n)); r = tree32(Q); b = ((1 + 2.0 ** -24) ** h - 1) * np.abs(Q).sum(-1) * (1 + 2.0 ** -40); rec(("software", "fp32 tree"), r, b, b, s, ref)
            for win in W:
                r, lost, L, S, C = unit(Q, K, win); c = T * ((B + 1) * 4 + 2) * 2.0 ** -win * 1.02 * G; m = 10 * T * np.where(L > -4000, np.ldexp(1.0, L), 0); base = 11 + win
                rec((base, win, "none"), r, c, c, s, ref); rec((base + 1, win, "one flag"), r, c * lost, c * lost, s, ref); rec((base + 10, win, "largest exponent"), r, m, m, s, ref)
                rec((base + 36, win, "circuit 8b two directions"), r, C[:, 1], C[:, 0], s, ref); R.setdefault((base + 1, win, "flag on"), np.zeros(3, int))[0] += int(lost.sum())
                for (k, b), v in S.items(): rec((base + 10 + b, win, f"{k} {b}b"), r, v.sum(-1), v.sum(-1), s, ref); rec((base + 20 + 2 * b, win, f"{k} {b}b two directions"), r, v[:, 1], v[:, 0], s, ref)
        print(line[:40], time.time() - t0, flush=True)
    print(f"MODEL {a.model} seed {a.seed} block {B} outputs {tot} lengths {lens}")
    for k, q in R.items(): print("SAME", *k, "|", f"{100*q[0]/tot:.4f} {q[1]} {q[2]}")
    np.savez(a.out, keys=np.array([str(k) for k in R]), res=np.array(list(R.values())), tot=tot); print("SAME_DONE")
if __name__ == "__main__": main()
