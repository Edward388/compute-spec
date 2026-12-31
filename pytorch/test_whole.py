"""Whole texts with joined kernels (whole.py): the same bits as the single operations, and how fast. usage: test_whole.py MODEL TEXT.txt [bits] [time] [split] [attack]      needs a GPU"""
import collections, random, statistics as st, sys, time, torch, cspec, same, joined, whole
from transformers import AutoModelForCausalLM, AutoTokenizer
from transformers.cache_utils import DynamicCache
name, path, *parts = sys.argv[1:]; S = name[-4:]; lib = cspec.install(); same.ATTENTION = "2"; torch.set_grad_enabled(False); bad = 0; wait = torch.cuda.synchronize
def say(what, ok, more=""): global bad; bad += not ok; print(f"WHOLE {S} {what}: {more} | {'PASS' if ok else 'FAIL'}", flush=True)
ids = AutoTokenizer.from_pretrained(name)(open(path).read(), return_tensors="pt").input_ids.cuda(); m = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).cuda().eval(); piece = lambda n, i: ids[:, 600 * i:600 * i + n]
bits = lambda t: t.contiguous().view(torch.int16 if t.element_size() == 2 else torch.int32); diff = lambda a, b: int((bits(a) != bits(b)).sum()) if a.shape == b.shape else -1
print(f"WHOLE {S} | {torch.cuda.get_device_name()} | torch {torch.__version__} | {same.setting()} | blocks for a list {whole.AGAIN}, threads for a place {whole.TA}")
def plain(x, last): c = DynamicCache(config=m.config); o = m(input_ids=x, past_key_values=c, use_cache=True, logits_to_keep=last).logits; return [o] + [t for l in c.layers for t in (l.keys, l.values)]
def ours(x, last): o, kv = whole.text(m, x, last, w, True); return [o] + [t for q in kv for t in q]
say("this model", whole.fits(m)); t = time.perf_counter(); w = whole.weights(m); wait(); print(f"WHOLE {S} weights: {w.n} matrices, {w.blocks} blocks to look at them, {time.perf_counter() - t:.2f} s, memory {torch.cuda.memory_allocated() / 2 ** 30:.2f} GiB")
if "bits" in parts:
    n = d = 0; shapes = [(L, i, k) for L in (2, 3, 17, 129, 300, 512) for i in range(3) for k in (1, 0)]
    for L, i, k in shapes:
        a, b = plain(piece(L, i), k), ours(piece(L, i), k); e = sum(diff(p, q) if p.shape == q.shape else 10 ** 9 for p, q in zip(a, b)); d += e; n += sum(p.numel() for p in a)
        if e: j = next(j for j, (p, q) in enumerate(zip(a, b)) if diff(p, q)); print(f"WHOLE {S} length {L}, text {i}, last {k}: {e} different, first in number {j} (0: scores, then keys and values of the layers)"); break
    say("scores, keys and values against the single operations", d == 0, f"{len(shapes)} texts, lengths 2 to 512, compared {n:,}, different {d}")
    for what, change in (("one weight in the middle", lambda W: W.view(-1).__setitem__(W.numel() // 2 + 1, 3.0)), ("a whole matrix times 1.5", lambda W: W.mul_(1.5))):
        W = m.model.layers[5].mlp.up_proj.weight.data; old = W.clone(); r0 = ours(piece(300, 1), 1); c0 = int(w.st[:, 3].sum()); change(W); a, b = plain(piece(300, 1), 1), ours(piece(300, 1), 1); c1 = int(w.st[:, 3].sum()); W.copy_(old); z = ours(piece(300, 1), 1); say("weights changed: " + what, sum(map(diff, a, b)) == 0 and c1 == c0 + 1 and sum(map(diff, z, r0)) == 0, f"different {sum(map(diff, a, b))}, copies {c1 - c0}, back again {sum(map(diff, z, r0))}, change seen in the answers {sum(map(diff, a, r0))}")
    e = ours(piece(512, 2), 1); saved = whole.K
    for what, a, b in (("the list is not worked through", "for (long b_ = blockIdx.x * per_; b_ < all;", "for (long b_ = blockIdx.x * per_; b_ < all / 2;"), ("the row's own place is masked too", "if (c > a % M)", "if (c >= a % M && c)"), ("+ the numbers that went around: left out", "return how == 1 ? rb(bf(add[j]) + bf(v)) : v", "return v")):
        assert saved.count(a) == 1, a; whole.K = saved.replace(a, b); whole._g = None; r = sum(map(diff, ours(piece(512, 2), 1), e)); say("spoilt: " + what, r > 0, f"different {r:,} (has to be more than 0)")
    whole.K = saved; whole._g = None; say("right again", sum(map(diff, ours(piece(512, 2), 1), e)) == 0)
if "attack" in parts:
    # numbers made against the bound: the sum lies on the middle between two answers, plus a part too small for fp64. Right answers from fractions, not from any kernel. An ordinary text does not show a bound left out (0 different in 28 million numbers, December 31, 2026)
    import ctypes; from fractions import Fraction as Fr
    def nearest(v, p):      # v rounded to p binary digits, half to even (no small or huge numbers here)
        if v == 0: return 0.0
        a, e = abs(v), 0
        while a >= 2 ** p: a /= 2; e += 1
        while a < 2 ** (p - 1): a *= 2; e -= 1
        n = a.numerator // a.denominator; q = a - n; n += q > Fr(1, 2) or (q == Fr(1, 2) and n % 2); return float((n if v > 0 else -n) * Fr(2) ** e)
    rnd = random.Random(7); I, L, f64, bf = whole.I, whole.L, torch.float64, torch.bfloat16; dev = "cuda"; cnt = same.ones("whole", dev)
    def rows(n, K, half):      # row i: 1, a half step of the answer, and +- 2^-(50 to 90), at places of its own order; the columns pick with 1, -1 and +-2^k
        X = [[Fr(0)] * K for _ in range(n)]; at = rnd.sample(range(K), 6)
        for x in X: x[at[0]], x[at[1]] = Fr(1 + rnd.randrange(2) * 2), Fr(1); x[at[2]], x[at[3]] = Fr(rnd.choice([1, -1])) / 2 ** rnd.randrange(20, 50), Fr(rnd.randrange(2)); x[at[4]] = x[at[5]] = Fr(rnd.randrange(2) * 128)
        W = [[Fr(0)] * K for _ in range(n)]
        for w in W: w[at[0]] = Fr(rnd.choice([1, -1])); w[at[1]] = w[at[0]] * half * (1 + rnd.randrange(2) * 2); w[at[2]] = Fr(1, 2 ** rnd.randrange(25, 45)); w[at[3]] = Fr(rnd.choice([0, 1]) * rnd.choice([1, -1])) / 2 ** 70; w[at[4]] = Fr(rnd.randrange(2)); w[at[5]] = -w[at[4]]
        return X, W
    T = lambda A: torch.tensor([[float(v) for v in a] for a in A], dtype=bf, device=dev); length = lambda x: (x.double() ** 2).sum(-1).sqrt(); lines = {}
    def small(row):      # the largest power of two, at most 1, that divides the row
        g = Fr(1)
        for v in row:
            while v and (v / g).denominator != 1: g /= 2
        return float(g)
    for kind in ("linear", "scores fp32", "scores bf16"):
        N, KK = 96, 1024 if kind == "linear" else 128; X, W = rows(N, KK, Fr(1, 2 ** (24 if "32" in kind else 8))); x, w_ = T(X), T(W); p = 24 if "32" in kind else 8; nz = [k for k in range(KK) if any(a[k] for a in X)]; right = torch.tensor([[nearest(sum(a[k] * b[k] for k in nz), p) for b in W] for a in X], dtype=torch.float32, device=dev); s = torch.mm(x.double(), w_.double().t()).contiguous(); row = []
        if kind != "linear": right = right.masked_fill(torch.ones(N, N, dtype=torch.bool, device=dev).triu(1), float("-inf")); gx, gw = [torch.tensor([small(a) for a in A], dtype=f64, device=dev) for A in (X, W)]
        for F in (1.0, 0.5, 0.1, 1e-3, 1e-9):
            li, co = torch.empty(N * N, dtype=torch.int32, device=dev), torch.zeros(1, dtype=torch.int32, device=dev); fa = ctypes.c_double(F)
            if kind == "linear": o = torch.empty(N, N, dtype=bf, device=dev); whole.run("w_dec", (s, length(x), length(w_), o, I(0), None, li, co, fa, I(N), I(KK), I(N), I(N), I(0), L(N * N)), (N * N + 255) // 256); whole.run("w_again", (x, w_, None, None, I(N), I(0), o, I(0), None, li, co, I(N), I(KK), I(N), I(N), I(0), cnt), whole.AGAIN); o = o.float()
            else: o = torch.empty(N, N, dtype=torch.float32, device=dev); k1 = I(int("32" in kind)); one = ctypes.c_float(1.0); whole.run("w_sdec", (s, length(x), length(w_), gx, gw, o, one, k1, li, co, fa, I(1), I(KK), I(N), L(N * N)), (N * N + 255) // 256); whole.run("w_sagain", (x, w_, o, one, k1, li, co, I(1), I(KK), I(N), cnt), whole.AGAIN)
            row.append((F, int((o != right).sum()), int(co)))
        print(f"WHOLE {S} attack, {kind}: {N * N} places; bound times, wrong, sent on: " + ", ".join(f"{a:g}: {b}, {c}" for a, b, c in row)); say(f"attack, {kind}", row[0][1] == 0 and row[0][2] > 0 and row[-1][1] > 0, f"wrong with the bound {row[0][1]}, without it {row[-1][1]} (has to be more than 0)")
import replay
def graph(f):
    g = torch.cuda.CUDAGraph(); [f() for _ in range(2)]; wait()
    with torch.cuda.graph(g): o = f()
    return g, o
if "time" in parts:
    x = piece(512, 0).clone(); b = whole.LAUNCHED + joined.LAUNCHED; g1, o1 = graph(lambda: whole.text(m, x, 1, w, False)[0]); starts = (whole.LAUNCHED + joined.LAUNCHED - b) // 3; same.RECORDING = True; g0, o0 = graph(lambda: m(input_ids=x, use_cache=False, logits_to_keep=1).logits); same.RECORDING = False; R = {0: [], 1: []}
    for r in range(8):
        for q in random.sample([0, 1], 2):
            wait(); t = time.perf_counter()
            for i in range(8): x.copy_(piece(512, i)); (g0, g1)[q].replay()
            wait(); R[q].append(1000 * (time.perf_counter() - t))
    v0, v1 = [st.median(R[q][1:]) for q in (0, 1)]; say("time for 8 texts of 512 tokens, recorded", diff(o0, o1) == 0, f"single operations {v0:.1f} ms ({min(R[0][1:]):.1f} to {max(R[0][1:]):.1f}), joined {v1:.1f} ms ({min(R[1][1:]):.1f} to {max(R[1][1:]):.1f}), kernels of ours started for a text {starts}")
if "split" in parts:
    from torch.profiler import ProfilerActivity, profile
    x = piece(512, 0); [whole.text(m, x, 1, w, False) for _ in range(2)]; wait()
    with profile(activities=[ProfilerActivity.CUDA]) as p: [whole.text(m, x, 1, w, False) for _ in range(4)]; wait()
    T, N = collections.Counter(), collections.Counter()
    for e in p.profiler.kineto_results.events():
        if "CUDA" in str(e.device_type()) and e.duration_ns() > 0: T[e.name()[:90]] += e.duration_ns() / 4e6; N[e.name()[:90]] += 1
    print(f"WHOLE {S} split, one text: programs {sum(N.values()) // 4}, working {sum(T.values()):.2f} ms"); [print(f"WHOLE {S}    {v:.3f} ms, {N[k] // 4} times: {k}") for k, v in T.most_common(28)]
    whole.text(m, x, 1, w, False)
print(f"WHOLE {S} {torch.cuda.get_device_name()} {'ALL PASS' if not bad else 'FAIL'}"); sys.exit(bool(bad))
