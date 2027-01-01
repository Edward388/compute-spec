"""The int8 race on the MI300X (notes/int8_race.md): Qwen3-1.7B sizes, 8 texts of 512 (4,096 rows), fv2 with two input pieces. usage: bench_int8.py PART [TEXT ROUNDS]
PART line: the fastest PyTorch, 8 texts in one pass (torch.compile, recorded), with and without TunableOp choosing its bf16 products (tuned in eager passes, then switched off for compile and recording).
PART kernels: every kernel first passes the exact tests (the two int32 sums against exact sums, with extreme inputs; the bf16 output against fv2.linear bit for bit, with bad rows);
  then all 112 products of the 28 layers (weights of their own) in one recording: (1) torch._int_mm on the 8,192 stacked rows + fv2's join kernel (today), (2) fv2_mfma, one kernel with the
  joining and the rounding (two register budgets). Printed: ms and per cent of the int8 peak (23.08 * 10^12 operations for the two pieces)."""
import os, statistics as st, sys, time, torch
torch.set_grad_enabled(False); dev = "cuda"; wait = torch.cuda.synchronize; PART = sys.argv[1]; bad = []
def say(what, ok, more=""): bad.append(what) if not ok else None; print(f"I8 {what}: {more} | {'PASS' if ok else 'FAIL'}", flush=True)
def tm(f, n=20):
    for _ in range(3): f()
    q = []
    for _ in range(n): wait(); t = time.perf_counter(); f(); wait(); q.append(1000 * (time.perf_counter() - t))
    return st.median(q), min(q), max(q)
def graph_time(f, n=20):
    f(); wait(); gr = torch.cuda.CUDAGraph()
    with torch.cuda.graph(gr): f()
    return tm(gr.replay, n)
print(f"I8 {torch.cuda.get_device_name()} | torch {torch.__version__} | hip {torch.version.hip} | part {PART}", flush=True)
SIZES = [("Q K V", 4096, 2048), ("out", 2048, 2048), ("gate up", 12288, 2048), ("down", 2048, 6144)]; L = 28; ROWS = 4096; OPS = 2 * 2 * ROWS * 28 * sum(n * k for _, n, k in SIZES); PEAK = 2614.9e12
if PART == "line":
    text, ROUNDS = sys.argv[2], int(sys.argv[3]); tuned = os.environ.get("PYTORCH_TUNABLEOP_ENABLED") == "1"
    from transformers import AutoModelForCausalLM, AutoTokenizer
    name = "Qwen/Qwen3-1.7B"; tok = AutoTokenizer.from_pretrained(name); ids = tok(open(text).read(), return_tensors="pt").input_ids[0]; B8 = torch.stack([ids[i * 512:(i + 1) * 512] for i in range(8)]).to(dev)
    m = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).to(dev).eval(); f = lambda x: m(input_ids=x, use_cache=False, logits_to_keep=1).logits
    if tuned:
        t = time.time(); [f(B8) for _ in range(2)]; wait(); torch.cuda.tunable.tuning_enable(False)
        print(f"I8 TunableOp: tuned in eager passes in {time.time() - t:.0f} s, then tuning switched off; results {len(torch.cuda.tunable.get_results())} entries", flush=True)
    g = torch.compile(f); buf = B8.clone(); [g(buf) for _ in range(3)]; gr = torch.cuda.CUDAGraph()
    with torch.cuda.graph(gr): out = g(buf)
    A = tm(lambda: gr.replay(), ROUNDS); ref = f(B8)
    print(f"I8 the line{' with TunableOp' if tuned else ''}: fastest PyTorch (torch.compile, recorded), 8 texts in one pass: {A[0]:.1f} ms ({A[1]:.1f} to {A[2]:.1f}), {ROUNDS} times", flush=True)
    print("I8", "ALL DONE" if not bad else f"FAILED: {bad}"); sys.exit(1 if bad else 0)
import fv1, fv2, fv2fast, fv2_mfma
fv2fast.load_kernel(); fv2_mfma.load_kernel(); g = torch.Generator(device=dev).manual_seed(11)
import hip
class G: pass
VARIANTS = {"fv2_mfma, 2 waves a SIMD": (), "fv2_mfma, 2 waves, weights through LDS": ("FV2_LDSB",), "fv2_mfma, 2 waves, weights through LDS, next tile prefetched": ("FV2_LDSB", "FV2_PREFETCH")}      # one change at a time
def variant(defines):
    k = G(); hip.load(k, fv2_mfma.source("__launch_bounds__(256, 2)", defines), fv2_mfma.heads(), ("fv2_mfma",)); return k
KERNELS = {n: variant(d) for n, d in VARIANTS.items()}
def rbf(*s, lo=-6, hi=6): return (torch.randn(*s, device=dev, dtype=torch.float64, generator=g) * torch.exp2(torch.randint(lo, hi, s, device=dev, generator=g).double())).bfloat16()
# exact tests, every kernel, every shape
for kname, kern in KERNELS.items():
    fv2_mfma.KERNEL = kern
    for sname, N, K in SIZES:
        w = rbf(N, K); pw = fv2_mfma.Prepared(w); x = rbf(384, K); x[5] = float("nan"); x[7] = 0; x[9, 3] = float("inf")
        w2 = w.clone(); w2[11] = float("nan"); pw2 = fv2_mfma.Prepared(w2)
        x[11] = (torch.randn(K, device=dev, generator=g) * 1e-39).bfloat16(); x[13] = (torch.randn(K, device=dev, generator=g) * 1e36).bfloat16(); x[15, :] = 0; x[15, 7] = -2.5e-40      # subnormal rows, a row near the top
        r = fv2.linear(x, w2); same = True
        for fu in (False, True):      # the input scaling by torch operations, and by the kernel fv2_xscale
            o = fv2_mfma.linear(x, pw2, fused=fu); same = same and ((o.view(torch.int16) == r.view(torch.int16)) | (torch.isnan(o) & torch.isnan(r))).all().item()
        hi = torch.randint(-128, 128, (256, K), device=dev, generator=g, dtype=torch.int8); lo = torch.randint(-128, 128, (256, K), device=dev, generator=g, dtype=torch.int8); hi[:64] = -128; lo[:64] = -128
        qx = torch.randint(-127, 128, (N, K), device=dev, generator=g, dtype=torch.int8); qx[:32] = 127; pq = fv2_mfma.Prepared(w); pq.Wp = fv2_mfma.wprep(qx); pq.N, pq.K = N, K
        rh, rl = fv2_mfma.run(hi, lo, torch.zeros(256, dtype=torch.int32, device=dev), torch.zeros(256, dtype=torch.uint8, device=dev), pq, raw=True)
        ex = (rh.double() == hi.double() @ qx.double().T).all().item() and (rl.double() == lo.double() @ qx.double().T).all().item()
        say(f"{kname}, {sname} {K} x {N}: exact int32 sums (extreme rows included) and the bf16 output = fv2.linear bit for bit (input scaling by torch and by fv2_xscale; subnormal and near-top rows)", same and ex, f"output {o.numel()} values, sums {2 * rh.numel()}")
    # a spoilt layout is caught: the same weights with the two halves of k swapped in the prepared shape
    w = rbf(128, 128); x = rbf(128, 128); pw = fv2_mfma.Prepared(w); r = fv2.linear(x, w); pw.Wp = pw.Wp.view(-1, 2, 32).flip(1).reshape(-1).contiguous()
    say(f"{kname}: a spoilt weight layout (halves of k swapped) is caught", not torch.equal(fv2_mfma.linear(x, pw).view(torch.int16), r.view(torch.int16)))
if bad: print("I8 STOP: a kernel is not exact"); sys.exit(1)
# timing: all products of 28 layers in one recording
T = {}
ws = [[fv2_mfma.Prepared(rbf(N, K)) for _ in range(L)] for _, N, K in SIZES]
xs = [(torch.randint(-128, 128, (ROWS, K), device=dev, generator=g, dtype=torch.int8), torch.randint(-128, 128, (ROWS, K), device=dev, generator=g, dtype=torch.int8)) for _, N, K in SIZES]
e = torch.randint(-20, 0, (ROWS,), device=dev, generator=g, dtype=torch.int32); rb = torch.zeros(ROWS, dtype=torch.uint8, device=dev)
st8 = [torch.cat([h, l_]) for h, l_ in xs]
def today():
    for l in range(L):
        for i in range(4): C = torch._int_mm(st8[i], ws[i][l].qT); fv2fast.join_kernel(e, rb, C[:ROWS], C[ROWS:], ws[i][l])
def prod_only():
    for l in range(L):
        for i in range(4): torch._int_mm(st8[i], ws[i][l].qT)
T["torch._int_mm (hipBLASLt's first choice), products only"] = graph_time(prod_only)
T["today: torch._int_mm + fv2's join kernel"] = graph_time(today)
for kname, kern in KERNELS.items():
    fv2_mfma.KERNEL = kern
    def ours():
        for l in range(L):
            for i in range(4): fv2_mfma.run(xs[i][0], xs[i][1], e, rb, ws[i][l])
    T[kname + " (products, joining, rounding)"] = graph_time(ours)
for k, v in T.items(): print(f"I8 {k}: {v[0]:.2f} ms ({v[1]:.2f} to {v[2]:.2f}), {OPS / v[0] / 1e9:.0f} TOPS = {100 * OPS / v[0] / 1e9 / PEAK * 1e12:.1f} % of the int8 peak", flush=True)
full = {k: v[0] for k, v in T.items() if "products only" not in k}; best = min(full, key=full.get)
print(f"I8 DECISION: the quickest with joining and rounding: {best}: {full[best]:.2f} ms = {100 * OPS / full[best] / 1e9 / PEAK * 1e12:.1f} % of the peak; pass line 14.9 ms (59 %), {full[best] - 14.9:+.2f} ms from it", flush=True)
print("I8", "ALL DONE" if not bad else f"FAILED: {bad}")
