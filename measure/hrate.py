"""One-flag design: how often "not sure" for each way of getting H (KC/Safe.lean). Same models, prompts, samples and seeds as same.py.
error bound with the flag on = T (4(n+1)+2) H / 2^w. H = 1.02 |x||w| (Euclid) is what all rates published before used."""
import argparse, json, math, time
import numpy as np, torch
from transformers import AutoModelForCausalLM, AutoTokenizer
from real import rnd, selftest
from design import E
B = 8
def unit(Q, K, w):
    n = len(Q); a = np.zeros(n); lost = np.zeros(n, bool)
    for i in range(0, Q.shape[1], B):
        T = np.concatenate([Q[:, i:i + B], a[:, None]], -1); k = np.maximum(np.maximum(K[:, i:i + B].max(-1), E(a)), -900); g = np.ldexp(1.0, k - w)
        C = np.trunc(T / g[:, None]) * g[:, None]; s = C.sum(-1); m, e = np.frexp(s); a = np.ldexp(np.trunc(np.ldexp(m, w)), e - w); lost |= (T != C).any(-1) | (s != a)
    return a, lost
def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--model"); ap.add_argument("--prompts"); ap.add_argument("--seed", type=int, default=0); ap.add_argument("--windows", default="34,36,38,40,42"); a = ap.parse_args(); W = [int(v) for v in a.windows.split(",")]
    from stamp import stamp; stamp(); selftest(); t0 = time.time(); rng = np.random.default_rng(a.seed); lens = {}
    tok = AutoTokenizer.from_pretrained(a.model); model = AutoModelForCausalLM.from_pretrained(a.model, dtype=torch.bfloat16).eval(); CAP = []
    for m in model.modules():
        if isinstance(m, torch.nn.Linear): m.register_forward_pre_hook(lambda m, x: CAP.append((x[0][0].detach(), m.weight.detach())))
    R = {}; tot = 0; sub = 0; ratio = {}
    for line in list(open(a.prompts))[:3]:
        CAP.clear(); ids = tok.apply_chat_template([{"role": "user", "content": json.loads(line)["text"]}], add_generation_prompt=True, return_tensors="pt", return_dict=True)["input_ids"]
        with torch.no_grad(): model(ids)
        for X, Wt in CAP:
            x = X[rng.choice(len(X), min(6, len(X)), replace=False)].double().numpy(); w = Wt[rng.choice(len(Wt), min(12, len(Wt)), replace=False)].double().numpy(); n = x.shape[1]; T = -(-n // B); lens[n] = lens.get(n, 0) + len(x) * len(w)
            sub += int(((x != 0) & (np.abs(x) < 2.0 ** -126)).sum() + ((w != 0) & (np.abs(w) < 2.0 ** -126)).sum())
            Q = (x[:, None] * w[None]).reshape(-1, n); K = (E(x)[:, None] + E(w)[None]).reshape(-1, n); s = np.array([math.fsum(q) for q in Q]); ref = rnd(s); tot += len(Q)
            A = np.abs(Q).sum(-1); eu = (np.sqrt((x ** 2).sum(-1))[:, None] * np.sqrt((w ** 2).sum(-1))[None]).reshape(-1); no = (np.abs(x).max(-1)[:, None] * np.abs(w).sum(-1)[None]).reshape(-1)
            H = {"1.02 euclid": 1.02 * eu, "2 abs sum": 2 * A, "1.02 abs sum": 1.02 * A, "2 max x sum w": 2 * no, "1.02 max x sum w": 1.02 * no}
            for k, v in H.items(): ratio.setdefault(k, []).append(v / np.where(A > 0, A, 1))
            for win in W:
                r, lost = unit(Q, K, win)
                for k, h in H.items():
                    c = lost * T * (4 * (B + 1) + 2) * h * 2.0 ** -win; lo, hi = rnd(r - c), rnd(r + c); un = lo != hi; t = 2.0 ** -45 * (np.abs(r) + c)
                    q = R.setdefault((win, k), np.zeros(3, int)); q += [int(un.sum()), int((~un & (lo != ref)).sum()), int((np.abs(s - r) > c + t).sum())]
        print(line[:40], time.time() - t0, flush=True)
    print(f"MODEL {a.model} seed {a.seed} block {B} outputs {tot} lengths {lens} subnormal inputs {sub}")
    for k, v in ratio.items(): v = np.concatenate(v); print(f"H/A {k} | median {np.median(v):.2f} max {v.max():.1f}")
    for (w, k), q in R.items(): print(f"HRATE w {w} | {k} | not sure {100*q[0]/tot:.4f} % | wrong {q[1]} | outside bound {q[2]}")
    print("HRATE_DONE")
if __name__ == "__main__": main()
