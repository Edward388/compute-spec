"""The whole of fv2 on 8 texts of 512 in one pass (whole.textb), Qwen3-1.7B: bits first, then the time of everything and where it goes. usage: bench_r.py MODEL TEXT.txt ROUNDS
1. bits: textb (8 texts, one pass) = whole.text text by text (fv2 on the linear layers, today's definition elsewhere), every score of the last place; with fv2fast, and on AMD with each fv2_mfma variant.
   (whole.text with fv2 = the judged combination: fv2_long.py, results/amd/2026-12-31_fv2_long_MI300X.) Stops before timing if any text differs.
2. time, recorded: textb with each product way, ROUNDS times, median; the products alone (the same 112 calls of whole.fv2_product on inputs of the same sizes) with the same way; R = all - products.
3. where the time goes: the card's kernels of two passes (profiler, not recorded), summed by kind."""
import collections, os, statistics as st, sys, time, torch
name, text, ROUNDS = sys.argv[1], sys.argv[2], int(sys.argv[3]); S = name[-4:]; wait = torch.cuda.synchronize; bad = []; torch.set_grad_enabled(False)
import cspec, same, joined, whole, fv2fast
from transformers import AutoModelForCausalLM, AutoTokenizer
def say(what, ok, more=""): bad.append(what) if not ok else None; print(f"BR {S} {what}: {more} | {'PASS' if ok else 'FAIL'}", flush=True)
AMD = torch.version.hip is not None; lib = cspec.install()
print(f"BR {S} | {torch.cuda.get_device_name()} | torch {torch.__version__} | {same.setting()} | AMD {AMD}", flush=True)
tok = AutoTokenizer.from_pretrained(name); ids = tok(open(text).read(), return_tensors="pt").input_ids[0]; B8 = torch.stack([ids[i * 512:(i + 1) * 512] for i in range(8)]).cuda()
m = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).cuda().eval(); say("this model fits the long-text path", whole.fits(m)); w = whole.weights(m); whole.use_fv2(m, w)
bits = lambda t: t.contiguous().view(torch.int16)
ref = torch.cat([whole.text(m, B8[b:b + 1], 1, w, False)[0].reshape(1, 1, -1) for b in range(8)]); wait()
WAYS = {"fv2fast (torch._int_mm + join kernel)": None}
if AMD:
    import fv2_mfma
    for n, d in (("fv2_mfma, weights through LDS, prefetch, input scaling by torch", ("FV2_LDSB", "FV2_PREFETCH")), ("fv2_mfma, weights through LDS, prefetch, input scaling by fv2_xscale", ("FV2_LDSB", "FV2_PREFETCH", "FUSED"))): WAYS[n] = d
PREP = {}
def use(way):
    d = WAYS[way]
    if d is None: whole.use_fv2(m, w); whole.MFMA = False
    else:
        fv2_mfma.FUSED = "FUSED" in d; d = tuple(x for x in d if x != "FUSED"); fv2_mfma.KERNEL = None; fv2_mfma.load_kernel(d); key = "mfma"
        if key not in PREP: whole.use_fv2_mfma(m, w); PREP[key] = whole.FV2
        whole.FV2 = PREP[key]; whole.MFMA = True
for way in WAYS:
    use(way); got = whole.textb(m, B8, w); wait(); dd = [int((bits(ref[b]) != bits(got[b])).sum()) for b in range(8)]
    say(f"textb, 8 texts in one pass, {way} = whole.text text by text", got.shape == ref.shape and all(v == 0 for v in dd), f"texts 8, scores {ref.numel()}, different per text {dd}")
if bad: print("BR STOP before timing"); sys.exit(1)
def graph(f):
    f(); f(); wait(); g = torch.cuda.CUDAGraph()
    with torch.cuda.graph(g): o = f()
    return g, o
def tm(g, n):
    for _ in range(3): g.replay()
    q = []
    for _ in range(n): wait(); t = time.perf_counter(); g.replay(); wait(); q.append(1000 * (time.perf_counter() - t))
    return st.median(q), min(q), max(q)
c = m.config; H, G_, D, E, F = c.num_attention_heads, c.num_key_value_heads, 128, c.hidden_size, c.intermediate_size; L = c.num_hidden_layers
gen = torch.Generator(device="cuda").manual_seed(5); SIZES = [((H + 2 * G_) * D, E, 0), (E, H * D, 1), (2 * F, E, 2), (E, F, 3)]
XS = [(torch.randn(4096, K, device="cuda", generator=gen) * 0.5).bfloat16() for N, K, _ in SIZES]
T = {}
for way in WAYS:
    use(way); g, o = graph(lambda: whole.textb(m, B8, w)); a = tm(g, ROUNDS); hs = bits(o).sum().item(); del g
    def prods():
        for i in range(L):
            for (N, K, j), x in zip(SIZES, XS): whole.fv2_product(x, w.at[i][j])
    gp, _ = graph(prods); p = tm(gp, ROUNDS); del gp; T[way] = (a, p)
    print(f"BR {S} {way}: all of textb, 8 texts in one pass, recorded: {a[0]:.2f} ms ({a[1]:.2f} to {a[2]:.2f}) | the 112 fv2 products alone (input scaling, products, joining, rounding): {p[0]:.2f} ms ({p[1]:.2f} to {p[2]:.2f}) | R = {a[0] - p[0]:.2f} ms", flush=True)
best = min(T, key=lambda k: T[k][0][0]); use(best)
from torch.profiler import ProfilerActivity, profile
whole.textb(m, B8, w); wait()
with profile(activities=[ProfilerActivity.CUDA]) as pr: [whole.textb(m, B8, w) for _ in range(2)]; wait()
KIND = [("fv2 products (int8 kernels, joining)", ("I8", "fv2_mfma", "fv2_join", "int_mm", "Int8")), ("attention: Q x K and softmax x V, fp64 products", ("Cijk", "gemm", "Gemm")), ("attention: decide and again (Q x K, x V)", ("w_sdec", "w_sagain", "w_dec", "w_again")),
        ("attention: softmax", ("w_soft",)), ("attention: heads (norm, rotation, fp64 copies)", ("w_heads", "w_prep")), ("norms", ("w_norm", "j_norm")), ("gate (silu x up)", ("w_gate",)), ("look at the weights", ("w_see", "w_new", "w_fill", "w_len")),
        ("last layer", ("j_lin",)), ("copies", ("copy", "Copy", "cat")), ("reductions (input scaling: max)", ("reduce",)), ("elementwise (input scaling, split, residual add)", ("elementwise", "vectorized"))]
TT, NN, OTHER = collections.Counter(), collections.Counter(), collections.Counter()
for ev in pr.profiler.kineto_results.events():
    if "CUDA" in str(ev.device_type()) and ev.duration_ns() > 0:
        n = ev.name(); k = next((kk for kk, pats in KIND if any(p_ in n for p_ in pats)), "other"); TT[k] += ev.duration_ns() / 2e6; NN[k] += 1
        if k == "other": OTHER[n[:100]] += ev.duration_ns() / 2e6
tot = sum(TT.values()); print(f"BR {S} where the time goes ({best}, not recorded, a pass): kernels {sum(NN.values()) // 2}, working {tot:.2f} ms", flush=True)
for k, v in TT.most_common(): print(f"BR {S}    {v:7.2f} ms {100 * v / tot:5.1f} %  {NN[k] // 2:6d} kernels  {k}", flush=True)
for k, v in OTHER.most_common(8): print(f"BR {S}        other: {v:.2f} ms  {k}", flush=True)
a, p = T[best]; print(f"BR {S} DECISION: ours all {a[0]:.2f} ms ({best}); the line (fastest PyTorch, 8 texts in one pass, TunableOp) is measured in its own step; products {p[0]:.2f} + R {a[0] - p[0]:.2f}", flush=True)
print("BR", "ALL DONE" if not bad else f"FAILED: {bad}"); sys.exit(bool(bad))
