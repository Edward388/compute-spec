"""Real model inputs: how often would a matrix unit have to say "not sure"?

For sampled outputs of every linear layer: K exact bf16 products are cut into blocks of n, each block
starts from zero, is aligned to its largest product and cut toward zero to w bits (a model of a
unit, not a chip run). Block sums are added exactly; software then rounds once to bf16.
Reports per block: none / one lost flag / two flags (lost from positive, lost from negative) / number of lost terms of
each sign. The scale of each block is known in all cases. Counted per output: "not sure", and
answers that are wrong (must be 0) against the exact sum (math.fsum, then one rounding).
"""
import argparse, json, math, sys, time, os
import numpy as np, torch
from transformers import AutoModelForCausalLM, AutoTokenizer
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
W = [12, 16, 20, 22, 24, 25, 26, 28, 32, 40, 48]; REP = ["none", "one flag", "two flags", "counts"]
def rnd(x):  # nearest bf16 value, ties to even, no exponent limits
    m, e = np.frexp(x); return np.ldexp(np.rint(np.ldexp(m, 8)), e - 8)
def selftest():
    x = np.random.default_rng(1).standard_normal(200000).astype(np.float32)
    assert (torch.tensor(x).bfloat16().double().numpy() == rnd(x.astype(float))).all(), "rounding broken"
def block(P, n, w):
    """P (outputs, K) exact products in fp64. Per output: cut sum and error interval for each report, lossless blocks."""
    K = P.shape[1]; pad = -K % n; Q = np.pad(P, ((0, 0), (0, pad))).reshape(len(P), -1, n)
    k = np.frexp(np.abs(Q).max(-1, keepdims=True))[1]; g = np.ldexp(1.0, k - w)
    C = np.trunc(Q / g) * g; lost = C != Q; lp = (lost & (Q > 0)).sum(-1); ln = (lost & (Q < 0)).sum(-1); g = g[..., 0]; a = lp + ln > 0
    lo = [n * g, n * g * a, n * g * (ln > 0), g * ln]; hi = [n * g, n * g * a, n * g * (lp > 0), g * lp]
    return C, [x.sum(-1) for x in lo], [x.sum(-1) for x in hi], a
def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--model"); ap.add_argument("--prompts"); ap.add_argument("--out"); ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--rows", type=int, default=6); ap.add_argument("--cols", type=int, default=24); ap.add_argument("--nprompt", type=int, default=4); a = ap.parse_args()
    from stamp import stamp; stamp(); selftest(); t0 = time.time(); rng = np.random.default_rng(a.seed); torch.set_num_threads(int(os.environ.get("SLURM_CPUS_PER_TASK", 4)))
    tok = AutoTokenizer.from_pretrained(a.model); model = AutoModelForCausalLM.from_pretrained(a.model, dtype=torch.bfloat16).eval()
    CAP = []
    for name, m in model.named_modules():
        if isinstance(m, torch.nn.Linear): m.register_forward_pre_hook(lambda m, x, name=name: CAP.append((name, x[0][0].detach(), m.weight.detach())))
    res = {(n, w): np.zeros((4, 2), int) for n in (8, 16) for w in W}; free = {k: np.zeros(2, int) for k in res}; naive = {k: 0 for k in res}; tot = 0; mid = 0
    for line in list(open(a.prompts))[:a.nprompt]:
        CAP.clear(); ids = tok.apply_chat_template([{"role": "user", "content": json.loads(line)["text"]}], add_generation_prompt=True, return_tensors="pt", return_dict=True)["input_ids"]
        with torch.no_grad(): model(ids)
        for name, X, B in CAP:
            r = rng.choice(len(X), min(a.rows, len(X)), replace=False); c = rng.choice(len(B), min(a.cols, len(B)), replace=False)
            x = X[r].double().numpy(); b = B[c].double().numpy(); P = (x[:, None] * b[None]).reshape(-1, x.shape[1])
            s = np.array([math.fsum(p) for p in P]); ref = rnd(s); tot += len(P)
            m = np.frexp(s)[0] * 256; mid += int((m - np.floor(m) == .5).sum())
            for (n, w) in res:
                C, lo, hi, lossy = block(P, n, w); S = np.array([math.fsum(p) for p in C.reshape(len(P), -1)])
                free[n, w] += [int((~lossy).sum()), lossy.size]; naive[n, w] += int((rnd(S) != ref).sum())
                for j in range(4):
                    # widen outward by a little: the interval ends are computed in fp64
                    e = 2.0 ** -48 * (np.abs(S) + lo[j] + hi[j]); z = (lo[j] == 0) & (hi[j] == 0); e = np.where(z, 0, e)
                    A, D = rnd(S - lo[j] - e), rnd(S + hi[j] + e); u = A != D
                    res[n, w][j] += [int(u.sum()), int((~u & (A != ref)).sum())]
        print(line[:60], time.time() - t0, flush=True)
    print(f"MODEL {a.model} seed {a.seed} outputs {tot} exact sums on a bf16 midpoint {mid}")
    for (n, w), R in res.items():
        print(f"n {n} w {w} blocks with nothing lost {100*free[n,w][0]/free[n,w][1]:.3f}% | no check wrong {naive[n,w]} | " + " | ".join(f"{REP[j]}: not sure {100*R[j,0]/tot:.4f}% wrong {R[j,1]}" for j in range(4)))
    np.savez(a.out, keys=np.array(list(res)), res=np.array(list(res.values())), free=np.array(list(free.values())), naive=np.array(list(naive.values())), tot=tot, model=a.model, seed=a.seed); print("REAL_DONE")
if __name__ == "__main__": main()
