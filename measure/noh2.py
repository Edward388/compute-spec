"""Orders of the products (notes/noH_rule.md, second amendment): --order model | last | cancel | pair. Version 1.0 (flag, H = 1.02 |x||w|) is measured next to the two units.
Units that need no H from software (notes/noH_rule.md): peak = version 1.0 plus the largest scale kept; up = the scale only moves up. Same models, prompts, samples and seeds as hrate.py.
Bound with the flag on: T (B+2) 2^M in units of the grid at scale M."""
import argparse, json, math, time
import numpy as np, torch
from transformers import AutoModelForCausalLM, AutoTokenizer
from real import rnd, selftest
from design import E
B = 8
def peak(Q, K, w):
    n = len(Q); a = np.zeros(n); lost = np.zeros(n, bool); M = np.full(n, -4000)
    for i in range(0, Q.shape[1], B):
        T = np.concatenate([Q[:, i:i + B], a[:, None]], -1); k = np.maximum(np.maximum(K[:, i:i + B].max(-1), E(a)), -900); g = np.ldexp(1.0, k - w)
        C = np.trunc(T / g[:, None]) * g[:, None]; s = C.sum(-1); m, e = np.frexp(s); a = np.ldexp(np.trunc(np.ldexp(m, w)), e - w); lost |= (T != C).any(-1) | (s != a); M = np.maximum(M, k)
    M = np.maximum(M, np.where(a == 0, -4000, E(a))); return a, lost, np.ldexp(1.0, np.maximum(M, -900) - w)
def up(Q, K, w):
    """Register: signed w-bit significand on the grid 2^(M-w); M never goes down. A sum that needs more than w bits moves M up."""
    n = len(Q); a = np.zeros(n); lost = np.zeros(n, bool); M = np.full(n, -900)
    for i in range(0, Q.shape[1], B):
        T = np.concatenate([Q[:, i:i + B], a[:, None]], -1); k = np.maximum(K[:, i:i + B].max(-1), M); g = np.ldexp(1.0, k - w)
        C = np.trunc(T / g[:, None]) * g[:, None]; s = C.sum(-1); M = np.maximum(k, E(s)); h = np.ldexp(1.0, M - w); a = np.trunc(s / h) * h; lost |= (T != C).any(-1) | (s != a)
    return a, lost, np.ldexp(1.0, M - w)
from hrate import unit as flagunit
from passes import settle as flagsettle   # version 1.0 again on the same unit: every pass with its own safe H from the products left
def order(name, Q, K):
    """Same products, another order. pair: +X, -X added in the middle, X = 2^10 * largest product; the exact sum stays."""
    n = Q.shape[1]; A = np.abs(Q)
    if name == "model": return Q, K
    if name == "last": ix = np.argsort(A, 1, kind="stable")
    if name == "cancel":
        rk = np.argsort(np.argsort(A, 1, kind="stable"), 1); small = rk < n // 2; grp = np.where(small, np.where(rk % 2 == 0, 0, 3), np.where(Q > 0, 1, 2)); ix = np.lexsort((A, grp), 1)
    if name == "pair":
        X = np.abs(Q).max(1) * 1024; X = np.where(X == 0, 1.0, X); k = np.where(Q == 0, -4000, K).max(1) + 10; k = np.maximum(k, E(X)); h = n // 2 // B * B; z = np.zeros((len(Q), B - 1)); zk = np.full((len(Q), B - 1), -4000)
        ins = np.concatenate([X[:, None], z, -X[:, None], z], 1); ik = np.concatenate([k[:, None], zk, k[:, None], zk], 1)   # in two different steps, so that the big value reaches the register
        return np.concatenate([Q[:, :h], ins, Q[:, h:]], 1), np.concatenate([K[:, :h], ik, K[:, h:]], 1)
    return np.take_along_axis(Q, ix, 1), np.take_along_axis(K, ix, 1)
def settle(f, q, k, w):
    """Passes until the rounding is settled (as in passes.py, bound from the unit itself). 99: a pass cannot be made narrow enough."""
    L = len(q); T = -(-L // B); D = w - 15 - math.ceil(math.log2(L + 1)); exact = []; left = q != 0; n = 0
    if D < 1: return 99, None
    while True:
        if left.any():
            hi = left & (k > k[left].max() - D); s, l, u = f(np.where(hi, q, 0)[None], np.where(hi, k, -4000)[None], w); n += 1; assert not l[0], "exact pass was cut"
            exact.append(s[0]); left = left & ~hi
        if not left.any(): return n, rnd(np.array([math.fsum(exact)]))[0]
        s, l, u = f(np.where(left, q, 0)[None], np.where(left, k, -4000)[None], w); c = T * (B + 2) * u[0] if l[0] else 0.0
        S = math.fsum(exact + [s[0]]); t = 2.0 ** -50 * (abs(S) + c) if c else 0.0; lo, h = rnd(np.array([S - c - t, S + c + t]))
        if lo == h: return n + 1, lo
def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--model"); ap.add_argument("--prompts"); ap.add_argument("--seed", type=int, default=0); ap.add_argument("--order", default="model"); ap.add_argument("--units", default="flag,peak,up"); ap.add_argument("--flagpasses", action="store_true"); ap.add_argument("--line", type=int, default=-1, help="only this prompt; the random numbers are drawn for all, so that the parts add up to the whole run"); ap.add_argument("--windows", default="29,30,31,32,33,34,36"); a = ap.parse_args(); W = [int(v) for v in a.windows.split(",")]; P = {}
    from stamp import stamp; stamp(); selftest(); t0 = time.time(); rng = np.random.default_rng(a.seed)
    tok = AutoTokenizer.from_pretrained(a.model); model = AutoModelForCausalLM.from_pretrained(a.model, dtype=torch.bfloat16).eval(); CAP = []
    for m in model.modules():
        if isinstance(m, torch.nn.Linear): m.register_forward_pre_hook(lambda m, x: CAP.append((x[0][0].detach(), m.weight.detach())))
    R = {}; tot = 0
    G = {}
    for ln, line in enumerate(list(open(a.prompts))[:3]):
        CAP.clear(); ids = tok.apply_chat_template([{"role": "user", "content": json.loads(line)["text"]}], add_generation_prompt=True, return_tensors="pt", return_dict=True)["input_ids"]
        with torch.no_grad(): model(ids)
        for X, Wt in CAP:
            ix, iw = rng.choice(len(X), min(6, len(X)), replace=False), rng.choice(len(Wt), min(12, len(Wt)), replace=False)
            if a.line not in (-1, ln): continue
            x = X[ix].double().numpy(); w = Wt[iw].double().numpy(); n = x.shape[1]; T = -(-n // B)
            Q = (x[:, None] * w[None]).reshape(-1, n); K = (E(x)[:, None] + E(w)[None]).reshape(-1, n); s = np.array([math.fsum(q) for q in Q]); ref = rnd(s); tot += len(Q)
            eu = 1.02 * (np.sqrt((x ** 2).sum(-1))[:, None] * np.sqrt((w ** 2).sum(-1))[None]).reshape(-1)
            if a.order == "pair": eu = eu + 2.04 * np.where(np.abs(Q).max(1) == 0, 1.0, np.abs(Q).max(1) * 1024)   # 1.02 |x||w| of the row with the pair, split between x and w in the way that is best for version 1.0
            Q, K = order(a.order, Q, K); T = -(-Q.shape[1] // B); assert all(math.fsum(q) == v for q, v in zip(Q, s))
            for win in W:
                for name, f in (("flag", None), ("peak", peak), ("up", up)):
                    if name not in a.units.split(","): continue
                    if name == "flag":
                        r, lost = flagunit(Q, K, win); c = lost * T * (4 * (B + 1) + 2) * eu * 2.0 ** -win
                    else: r, lost, u = f(Q, K, win); c = lost * T * (B + 2) * u
                    lo, hi = rnd(r - c), rnd(r + c); un = lo != hi; t = 2.0 ** -45 * (np.abs(r) + c)
                    q = R.setdefault((name, win), np.zeros(4, int)); q += [int(un.sum()), int((~un & (lo != ref)).sum()), int((np.abs(s - r) > c + t).sum()), int((lost).sum())]
                    g = G.setdefault((name, win, n), np.zeros(3, int)); g += [len(Q), int(un.sum()), int((~un & (lo != ref)).sum())]
                    for j in np.flatnonzero(un)[:0 if name == "flag" and not a.flagpasses else None]: c_, v = flagsettle(Q[j], K[j], win) if name == "flag" else settle(f, Q[j], K[j], win); P.setdefault((name, win), []).append((c_, v is not None and v != ref[j]))
        print(line[:40], time.time() - t0, flush=True)
    for (n, w), q in R.items(): print(f"NOH {a.order} {a.model} seed {a.seed} {n} w {w} | outputs {tot} | not sure {100*q[0]/tot:.4f} % | wrong {q[1]} | outside bound {q[2]} | flag on {100*q[3]/tot:.2f} % | " + (lambda z: f"undecided {len(z)} passes mean {np.mean([c for c, _ in z]):.4f} max {max(c for c, _ in z)} recomputed wrong {sum(b for _, b in z)}" if z else "undecided 0")(P.get((n, w))))
    for (n, w), q in R.items():   # whole numbers, to be added up over the parts
        z = [v[0] for v in P.get((n, w), [])]; print(f"PART {a.order} {a.model} seed {a.seed} line {a.line} {n} w {w} outputs {tot} undecided {q[0]} wrong {q[1]} outside {q[2]} flag {q[3]} passes {json.dumps({str(k): z.count(k) for k in sorted(set(z))})} recomputed_wrong {sum(v[1] for v in P.get((n, w), []))}")
    for (n, w, L), g in sorted(G.items()): print(f"LEN {a.order} {a.model} seed {a.seed} line {a.line} {n} w {w} length {L} outputs {g[0]} undecided {g[1]} wrong {g[2]}")
    print("NOH_DONE")
if __name__ == "__main__": main()
