"""How many extra passes of the one-flag unit settle an undecided output? Same models, prompts, samples and seeds as hrate.py; first pass with H = 1.02 |x||w|.
Pass j takes the products whose exponent is in the top D of what is left, D = w - 15 - ceil(log2(L+1)): then nothing can be cut (checked: the flag must be 0). The last pass of a round takes
all the rest, error bound T (4(n+1)+2) H / 2^w if its flag is on, with H = 2 * (number of nonzero products) * 2^(largest exponent) (safe: never_wrong_from_inputs). If the interval does not settle the
rounding, that last pass is replaced by one more exact pass and a new rest."""
import argparse, json, math, time
import numpy as np, torch
from transformers import AutoModelForCausalLM, AutoTokenizer
from real import rnd, selftest
from design import E
from hrate import unit, B
def settle(q, k, w):
    L = len(q); T = -(-L // B); D = w - 15 - math.ceil(math.log2(L + 1)); exact = []; left = q != 0; n = 0
    while True:
        if left.any():
            hi = left & (k > k[left].max() - D); s, f = unit(np.where(hi, q, 0)[None], np.where(hi, k, -4000)[None], w); n += 1; assert not f[0], "exact pass was cut"
            exact.append(s[0]); left = left & ~hi
        if not left.any(): return n, rnd(np.array([math.fsum(exact)]))[0]
        s, f = unit(np.where(left, q, 0)[None], np.where(left, k, -4000)[None], w)
        c = T * (4 * (B + 1) + 2) * 2.0 * left.sum() * 2.0 ** int(k[left].max()) * 2.0 ** -w if f[0] else 0.0
        S = math.fsum(exact + [s[0]]); t = 2.0 ** -50 * (abs(S) + c) if c else 0.0; lo, hi_ = rnd(np.array([S - c - t, S + c + t]))
        if lo == hi_: return n + 1, lo
def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--model"); ap.add_argument("--prompts"); ap.add_argument("--seed", type=int, default=0); a = ap.parse_args(); W = [34, 36, 38, 40, 42]
    from stamp import stamp; stamp(); selftest(); t0 = time.time(); rng = np.random.default_rng(a.seed)
    tok = AutoTokenizer.from_pretrained(a.model); model = AutoModelForCausalLM.from_pretrained(a.model, dtype=torch.bfloat16).eval(); CAP = []
    for m in model.modules():
        if isinstance(m, torch.nn.Linear): m.register_forward_pre_hook(lambda m, x: CAP.append((x[0][0].detach(), m.weight.detach())))
    P = {w: [] for w in W}; bad = {w: 0 for w in W}; tot = 0; span = []
    for line in list(open(a.prompts))[:3]:
        CAP.clear(); ids = tok.apply_chat_template([{"role": "user", "content": json.loads(line)["text"]}], add_generation_prompt=True, return_tensors="pt", return_dict=True)["input_ids"]
        with torch.no_grad(): model(ids)
        for X, Wt in CAP:
            x = X[rng.choice(len(X), min(6, len(X)), replace=False)].double().numpy(); w = Wt[rng.choice(len(Wt), min(12, len(Wt)), replace=False)].double().numpy(); n = x.shape[1]; T = -(-n // B)
            Q = (x[:, None] * w[None]).reshape(-1, n); K = (E(x)[:, None] + E(w)[None]).reshape(-1, n); K = np.where(Q == 0, -4000, K); s = np.array([math.fsum(q) for q in Q]); ref = rnd(s); tot += len(Q)
            H = 1.02 * (np.sqrt((x ** 2).sum(-1))[:, None] * np.sqrt((w ** 2).sum(-1))[None]).reshape(-1)
            for win in W:
                r, lost = unit(Q, K, win); c = lost * T * (4 * (B + 1) + 2) * H * 2.0 ** -win
                for i in np.nonzero(rnd(r - c) != rnd(r + c))[0]:
                    p, v = settle(Q[i], K[i], win); P[win].append(p); bad[win] += v != ref[i]
        print(line[:40], time.time() - t0, flush=True)
    for w in W:
        p = np.array(P[w]); print(f"PASS {a.model} seed {a.seed} w {w} | outputs {tot} undecided {len(p)} = {100*len(p)/tot:.4f} % | passes mean {p.mean() if len(p) else 0:.4f} max {p.max() if len(p) else 0} counts {np.bincount(p).tolist() if len(p) else []} | recomputed {len(p)} wrong {bad[w]}")
    print("PASS_DONE")
if __name__ == "__main__": main()
