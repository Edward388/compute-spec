"""Long texts, before anything is built: where does our time go, how quick is the fastest ordinary PyTorch, and what would a first stage on the tensor cores bring? usage: long_split.py MODEL TEXT.txt PART TEXTS ROUNDS     PART: whole, parts, first, assume
whole   TEXTS texts of 512 tokens, one after the other, scores of the last place, by turns: ordinary PyTorch (as it is, recorded, torch.compile, both), ours (as it is, weights in fp64 kept, softmax by the new kernel, recorded). All of ours have to give the same bits.
parts   GPU time of ours by step, with PyTorch's profiler, and every GPU program by name.
first   real inputs of every linear layer: a product of pieces of c numbers with bf16 numbers in and fp32 sums out (cuBLAS), pieces added in fp64, bound (c + 2) f 2^-24 A for ANY order of the additions, A = sum of the absolute products. Undecided outputs, where they lie, wrong decided ones (against our bits), and the time of every step, scattered outputs again included.
assume  inputs made to break the assumption behind that bound: every addition has a relative error of at most f 2^-24. The documentation of cuBLAS says nothing about it.
Nothing here is used for answers."""
import collections, ctypes, glob, hashlib, os, random, statistics as st, sys, time, torch, cspec, same
from transformers import AutoModelForCausalLM, AutoTokenizer
name, text, part, TEXTS, ROUNDS = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]); S = name[-4:]; wait = torch.cuda.synchronize; I = ctypes.c_int; D = ctypes.c_double; LL = ctypes.c_longlong; bad = []; T0 = time.time()
same.ATTENTION = "2"; U = 2.0 ** -24
same.K += '''
// for the measurement only: a list of outputs in fp64, G threads for one output, 256 / G outputs in one block; not decided: the exact routine
extern "C" __global__ void s_list(const long long *at, const u16 *x, const u16 *w, u16 *o, int *count, int G, long cells, int N, int K, long n) { __shared__ double S[256], A[256]; const int t = threadIdx.x, g = t % G; const long q = (long)blockIdx.x * (256 / G) + t / G; double s = 0, z = 0; long j = 0; const u16 *a = 0, *b = 0;
  if (q < cells) { j = at[q]; a = x + j / N * K; b = w + j % N * K; for (int k = g; k < K; k += G) { b32u32_u p, r; p.u = (unsigned)a[k] << 16; r.u = (unsigned)b[k] << 16; double y = (double)p.f * (double)r.f; s += y; z += y < 0 ? -y : y; } } S[t] = s; A[t] = z; __syncthreads();
  for (int d = G / 2; d; d >>= 1) { if (g < d) { S[t] += S[t + d]; A[t] += A[t + d]; } __syncthreads(); }
  if (g || q >= cells) return; unsigned v = decide_abs(S[t], A[t], (K + G - 1) / G + 8, 1.0, 0); if (v == 0x10000u) { atomicAdd(count, 1); v = (unsigned)cell_exact(a, b, K); } o[j] = (u16)v; }
// first stage: the pieces added in fp64, the bound, decided or 0x10000
extern "C" __global__ void s_first(const float *p, const float *A, int *o, int parts, int c, double f, int K, long n) { ID; double s = 0, a = (double)A[i]; for (int q = 0; q < parts; q++) s += (double)p[q * n + i];
  double e = 1.01 * (((double)(c + 2) * f * 0x1p-24 + (double)(parts + 4) * 0x1p-53) * a + 2.0 * K * 0x1p-126); if (!(e < 1e300) || s - s != 0.0) { o[i] = 0x10000; return; } b16 l = d2b(s - e), h = d2b(s + e); o[i] = l == h && (l & 0x7fff) ? (int)l : 0x10000; }
'''
same.KERNELS += ("s_list", "s_first")
tok = AutoTokenizer.from_pretrained(name); ids = tok(open(text).read(), return_tensors="pt").input_ids[0]; assert len(ids) >= 512 * TEXTS, len(ids); X8 = [ids[i * 512:(i + 1) * 512][None].cuda() for i in range(TEXTS)]
m = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).cuda().eval(); libs = []; KEPT = same.KEPT
print(f"SPLIT {S} {part} | {torch.cuda.get_device_name()} | torch {torch.__version__} | {TEXTS} texts of 512 tokens | {same.setting()}", flush=True)
def switch(ours, kept=False, soft=False):
    while libs: libs.pop()._destroy()
    same.WAY["keep"], same.WAY["soft"] = bool(kept), bool(soft)
    if ours: q = cspec.install(); libs.extend(q if isinstance(q, tuple) else (q,)); same.ATTENTION = "2"
one = lambda x: m(input_ids=x, use_cache=False, logits_to_keep=1).logits
def clock(f, n=9, k=1):
    q = []
    for _ in range(n):
        wait(); t = time.perf_counter()
        for _ in range(k): z = f()
        wait(); q.append((time.perf_counter() - t) / k); del z
    return 1000 * st.median(q[2:])

@torch.no_grad()
def whole():
    WAYS = {"ordinary PyTorch": (0, 0, 0, 0, 0), "ordinary PyTorch, recorded": (0, 0, 0, 0, 1), "ordinary PyTorch, torch.compile": (0, 0, 0, 1, 0), "ordinary PyTorch, torch.compile, recorded": (0, 0, 0, 1, 1), "ours": (1, 0, 0, 0, 0), "ours, recorded": (1, 0, 0, 0, 1), "ours, weights kept in fp64": (1, 1, 0, 0, 0), "ours, softmax by the new kernel": (1, 0, 1, 0, 0), "ours, both": (1, 1, 1, 0, 0), "ours, both, recorded": (1, 1, 1, 0, 1), "ours, all three, as in use (replay.py)": (1, 1, 1, 0, 2)}
    F = {}; R, H = collections.defaultdict(list), collections.defaultdict(set); B = collections.defaultdict(int)
    for n, (o, k, s, c, r) in list(WAYS.items()):
        switch(o, k, s); torch.cuda.empty_cache(); a = torch.cuda.memory_reserved(); t = time.perf_counter()
        try:
            f = one
            if c: f = torch.compile(one, mode="default")
            if r == 2: import replay; replay.install(m, long=2); fw = m.forward; replay.remove(m); f = lambda x, fw=fw: fw(input_ids=x, use_cache=False, logits_to_keep=1).logits
            elif r:
                buf = X8[0].clone(); [f(buf) for _ in range(3)]; g = torch.cuda.CUDAGraph()
                with torch.cuda.graph(g): out = f(buf)
                def f(x, g=g, buf=buf, out=out): buf.copy_(x); g.replay(); return out.clone()
            for x in X8[:2]: f(x)
            F[n] = f; wait(); torch.cuda.empty_cache(); print(f"SPLIT {S} ready: {n}, {time.perf_counter() - t:.1f} s, memory held more than before {(torch.cuda.memory_reserved() - a) / 2 ** 30:.2f} GiB", flush=True)
        except Exception as e: print(f"SPLIT {S} NOT POSSIBLE: {n}: {type(e).__name__}: {str(e)[:300]}", flush=True); bad.append(n)
    print(f"SPLIT {S} weights kept in fp64: {sum(w.numel() * 8 + l.numel() * 8 for w, l, _ in KEPT.values()) / 2 ** 30:.2f} GiB more, {len(KEPT)} layers; the model itself {sum(p.numel() * p.element_size() for p in m.parameters()) / 2 ** 30:.2f} GiB")
    def go(n):
        switch(*WAYS[n][:3]); c = cspec.C["calls"]; wait(); a = time.perf_counter(); o = [F[n](x) for x in X8]; wait(); t = time.perf_counter() - a; assert WAYS[n][4] or (cspec.C["calls"] > c) == bool(WAYS[n][0]), "wrong path"; return 1000 * t, hashlib.sha256(b"".join(z.float().cpu().numpy().tobytes() for z in o)).hexdigest()[:16]
    import nvidia_smi_lite as smi
    L = list(F); r = random.Random(7); Q = collections.defaultdict(list)
    for _ in range(ROUNDS):
        r.shuffle(L)
        for n in L: smi.start(); t, h = go(n); Q[n].append(smi.stop()[0]); R[n].append(t); H[n].add(h)
    b = st.median(R["ordinary PyTorch"]); f = min((n for n in F if n[0] == "o" and n[:4] != "ours"), key=lambda n: st.median(R[n])); bf = st.median(R[f])
    for n in F: v = st.median(R[n]); print(f"SPLIT {S} {n}: {v:.1f} ms ({min(R[n]):.1f} to {max(R[n]):.1f}), {len(R[n])} times | {100 * b / v:.1f} % of ordinary, {100 * bf / v:.1f} % of the fastest ordinary | clock {' '.join(f'{c:.0f}' for c in Q[n])} | scores {sorted(H[n])}")
    u = set.union(*[H[n] for n in F if n[:4] == "ours"]); print(f"SPLIT {S} fastest ordinary: {f} {bf:.1f} ms | 40 % of ordinary: {b / .4:.0f} ms, 40 % of the fastest: {bf / .4:.0f} ms | ours, all ways the same bits: {'PASS' if len(u) == 1 else 'FAIL'}"); (len(u) == 1) or bad.append("bits")
    d = same.settle(); print(f"SPLIT {S} undecided after fp64 [all, products with more than the list holds, most in one, left out]: {d}")

@torch.no_grad()
def parts():
    from torch.profiler import ProfilerActivity, profile, record_function
    old = torch.Tensor.double, torch.bmm, same.lengths, same.run, cspec.linear, same.attention
    def label(f, n):
        def g(*a, **k):
            with record_function("OP:" + (n(*a) if callable(n) else n)): return f(*a, **k)
        return g
    KIND = {"s_dec": "bound and decision", "s_dec32": "bound and decision", "s_pick": "undecided: collect", "s_again": "undecided: exactly again", "s_over": "undecided: look for left-out ones", "s_soft": "softmax", "s_soft1": "softmax", "s_mean": "mean", "s_mean1": "mean", "s_fun": "cos, sin, exp, rsqrt", "s_table": "tables (silu)", "s_one": "single kernel"}
    for title, k, s in (("ours", False, False), ("ours, both", True, True)):
        switch(True, k, s); [one(x) for x in X8]; wait()
        try:
            torch.Tensor.double, torch.bmm, same.lengths, same.run = label(old[0], "bf16 to fp64"), label(old[1], "fp64 product"), label(old[2], "lengths for the bound"), label(old[3], lambda k, *a: KIND.get(k, k)); cspec.linear, same.attention = label(old[4], "linear: rest"), label(old[5], "attention: rest")
            while libs: libs.pop()._destroy()
            q = cspec.install(); libs.extend(q)
            with profile(activities=[ProfilerActivity.CPU, ProfilerActivity.CUDA]) as p: [one(x) for x in X8]; wait()
        finally: torch.Tensor.double, torch.bmm, same.lengths, same.run, cspec.linear, same.attention = old
        cpu, gpu, runs, names = [], [], [], collections.Counter()
        for e in p.profiler.kineto_results.events():
            n, a, d = e.name(), e.start_ns(), e.duration_ns(); on = "CUDA" in str(e.device_type())
            if n.startswith("OP:"): (None if on else cpu.append((a, a + d, n[3:])))
            elif on: gpu.append((a, a + d, n, e.correlation_id()))
            elif n.startswith(("cuda", "cu")) and any(w in n for w in ("LaunchKernel", "Memcpy", "Memset")): runs.append((e.correlation_id(), a, n)); names[n] += 1
        gpu.sort(); runs.sort(); cpu.sort(); C, N = collections.Counter(), collections.Counter(); q = len(X8); at = {c: a for c, a, _ in runs}; order = len(at) == len(runs) and all(y[3] in at for y in gpu) and len({y[3] for y in gpu}) == len(gpu); seen = {y[3] for y in gpu}; lost = collections.Counter(n for c, _, n in runs if c not in seen); starts = [y[0] for y in cpu]; import bisect
        for a, b, n, c in gpu:      # start and program carry the same number (correlation id)
            w = "not found"; t = at.get(c)
            if t is not None:
                w = "outside linear layers and attention: rest"; i = bisect.bisect_right(starts, t) - 1; best = None
                for y in cpu[max(0, i - 60):i + 1]:
                    if y[0] <= t < y[1] and (best is None or y[1] - y[0] < best[1] - best[0]): best = y
                if best: w = best[2]
            C[w] += b - a; N[w] += 1
        busy = sum(C.values()); print(f"SPLIT {S} {title}, one text, with the profiler: GPU works {busy / q / 1e6:.2f} ms, {len(gpu) / q:.0f} programs | starts seen {len(runs)}, programs {len(gpu)}, every program matched with its start by number: {order}, starts without a program {dict(lost)} | {dict(names)}"); order or bad.append("parts not matched")
        for k_, v in C.most_common(): print(f"SPLIT {S}    step {k_}: {v / q / 1e6:.2f} ms ({100 * v / busy:.1f} %), {N[k_] / q:.0f} programs")
        G, V = collections.Counter(), collections.Counter()
        for a, b, n, _ in gpu: G[n[:230]] += b - a; V[n[:230]] += 1
        for n, v in G.most_common(22): print(f"SPLIT {S}    program {v / q / 1e6:.2f} ms, {V[n] / q:.0f} times: {n}")
        sys.stdout.flush()

def cublas():
    import nvidia.cublas
    torch.randn(8, 8, device="cuda") @ torch.randn(8, 8, device="cuda"); L = ctypes.CDLL(glob.glob(list(nvidia.cublas.__path__)[0] + "/lib/libcublas.so.*")[0]); h = ctypes.c_void_p(); assert L.cublasCreate_v2(ctypes.byref(h)) == 0; v = I(); L.cublasGetVersion_v2(h, ctypes.byref(v)); N = {a: int(b) for a, b in (l.split() for l in open(os.environ["CUBLAS_NAMES2"]))}; assert len(N) == 10; print(f"SPLIT {S} cuBLAS {v.value}, numbers from the headers: {N}")
    al, ze = ctypes.c_float(1), ctypes.c_float(0); MODES = {"bf16 in, fp32 out": ("CUDA_R_16BF", "CUBLAS_COMPUTE_32F"), "fp32 in, FAST_16BF": ("CUDA_R_32F", "CUBLAS_COMPUTE_32F_FAST_16BF"), "fp32 in, FAST_TF32": ("CUDA_R_32F", "CUBLAS_COMPUTE_32F_FAST_TF32"), "fp32 in, plain fp32": ("CUDA_R_32F", "CUBLAS_COMPUTE_32F")}
    def mul(x, w, c, mode):      # x: M x K, w: N x K; returns parts x M x N in fp32: part q = the products q c to q c + c - 1
        M, K = x.shape; n = w.shape[0]; assert K % c == 0; t, how = MODES[mode]; x, w = (z.bfloat16() if t == "CUDA_R_16BF" else z.float() for z in (x, w)); x, w = x.contiguous(), w.contiguous(); o = torch.empty(K // c, M, n, device="cuda"); E = N
        r = L.cublasGemmStridedBatchedEx(h, I(E["CUBLAS_OP_T"]), I(E["CUBLAS_OP_N"]), I(n), I(M), I(c), ctypes.byref(al), same.P(w), I(E[t]), I(K), LL(c), same.P(x), I(E[t]), I(K), LL(c), ctypes.byref(ze), same.P(o), I(E["CUDA_R_32F"]), I(n), LL(M * n), I(K // c), I(E[how]), I(E["CUBLAS_GEMM_DEFAULT"]))
        if r: raise RuntimeError(f"cuBLAS says {r}")
        return o
    use = []
    for k in MODES:
        x, w = torch.randint(-9, 10, (5, 64), device="cuda").float(), torch.randint(-9, 10, (7, 64), device="cuda").float()
        try: g = bool(torch.equal(mul(x, w, 16, k).sum(0), x @ w.T)); print(f"SPLIT {S} small product of whole numbers, {k}: {'PASS' if g else 'FAIL'}"); (use.append(k) if g else bad.append(k))
        except RuntimeError as e: print(f"SPLIT {S} {k}: {e}, not used")
    return mul, use

@torch.no_grad()
def floor():
    """The fp64 products alone, in the sizes of the model, one text: what no way of ours that starts with fp64 can go below on this card."""
    sizes = collections.Counter(tuple(l.weight.shape) for n, l in m.named_modules() if isinstance(l, torch.nn.Linear) and n != "lm_head"); f, b, ops = 0, 0, 0; c = m.config; H, d, Y = c.num_attention_heads, c.head_dim, c.num_hidden_layers
    for (N, K), q in sizes.items(): x, w = torch.randn(1, 512, K, device="cuda", dtype=torch.float64), torch.randn(1, N, K, device="cuda", dtype=torch.float64); y = clock(lambda: torch.bmm(x, w.transpose(1, 2)), k=5); xb, wb = x.bfloat16(), w.bfloat16(); z = clock(lambda: xb @ wb.transpose(1, 2), k=5); f += q * y; b += q * z; ops += q * 2 * 512 * N * K; print(f"SPLIT {S} floor {q} x [512 x {K} x {N}]: fp64 {y:.4f} ms = {2 * 512 * N * K / y / 1e9:.2f} TFLOP/s, bf16 {z:.4f} ms")
    q, k, v = [torch.randn(H, 512, z, device="cuda", dtype=torch.float64) for z in (d, d, 512)]; a1 = clock(lambda: torch.bmm(q, k.transpose(1, 2)), k=5); a2 = clock(lambda: torch.bmm(v, k), k=5); print(f"SPLIT {S} floor {Y} x attention, {H} heads: fp64 {a1:.4f} + {a2:.4f} ms")
    print(f"SPLIT {S} floor, 8 texts: linear layers {8 * f:.1f} ms (bf16 {8 * b:.1f}), attention {8 * Y * (a1 + a2):.1f} ms, together {8 * (f + Y * (a1 + a2)):.1f} ms | {torch.cuda.get_device_name()}")

@torch.no_grad()
def first():
    mul, use = cublas(); mode = use[0]; print(f"SPLIT {S} first stage with: {mode}"); switch(True); CS = ("whole", 256, 64, 32, 16); dev = X8[0].device; cnt = torch.zeros(2, dtype=torch.int32, device=dev); st_ = {}; keep = {}; places = []
    def decide(p, A, c, K, f, n): o = torch.empty(n, dtype=torch.int32, device=dev); same.run("s_first", (p, A, o, I(p.shape[0]), I(c), D(f), I(K)), n, dev); return o
    def look(l, name_):
        def h(mod, i, out):
            if name_ == "lm_head": return
            x, w = i[0].reshape(-1, i[0].shape[-1]), mod.weight; M, K = x.shape; N = w.shape[0]; n = M * N; right = out.reshape(-1).view(torch.int16).int() & 65535; z = (right & 32767) == 0; A = mul(x.abs(), w.abs(), K, mode)[0]; kind = (N, K)
            for c in CS:
                q = K if c == "whole" else c; p = mul(x, w, q, mode)
                for f in (1.0, 2.0):
                    o = decide(p, A, q, K, f, n); u = o == 65536; wrong = ((o != right) & ~u & ~z).sum(); v = st_.setdefault((kind, c, f), [0, 0, 0]); v[0] += n; v[1] += u.sum(); v[2] += wrong
                    if f == 1.0 and c in (64, 32, 16): g = u.view(M, N); places.append((kind, c, name_, g.sum(1).cpu(), g.sum(0).cpu()))
                    if f == 1.0 and ".14." in name_ and c in (64, 32) and (kind, c) not in keep: keep[kind, c] = (x.clone(), w, u.nonzero().flatten(), right)
                del p
        return h
    hs = [l.register_forward_hook(look(l, n)) for n, l in m.named_modules() if isinstance(l, torch.nn.Linear)]
    for x in X8: one(x)
    [h.remove() for h in hs]; sizes = collections.Counter(tuple(l.weight.shape) for n, l in m.named_modules() if isinstance(l, torch.nn.Linear) and n != "lm_head"); allw = 0
    for f in (1.0, 2.0):
        for c in CS:
            v = [sum(int(st_[k, c, f][i]) for k in sizes) for i in range(3)]; allw += v[2]; print(f"SPLIT {S} undecided, pieces of {c}, additions {'rounded (f = 1)' if f == 1 else 'cut (f = 2)'}: {100 * v[1] / v[0]:.3f} % of {v[0]} outputs | decided but not our bits: {v[2]} | by size N x K: " + ", ".join(f"{k[0]} x {k[1]} {100 * int(st_[k, c, f][1]) / st_[k, c, f][0]:.2f}" for k in sizes))
    allw and bad.append("decided wrongly"); print(f"SPLIT {S} decided outputs that are not our bits, all together: {allw}: {'PASS' if not allw else 'FAIL: the assumption or the bound does not hold'}", flush=True)
    cell, full, tot = {}, {}, collections.Counter(); G = (1, 8, 32, 256)
    for kind, many in sizes.items():
        N, K = kind; M = 512; line = {}; x, w, at, right = keep[kind, 64]; xd, wd = x.double(), w.double(); n = M * N; xa, wa = x.abs(), w.abs(); xf, wf = (x, w) if mode.startswith("bf16") else (x.float(), w.float()); xa, wa = (xa, wa) if mode.startswith("bf16") else (xa.float(), wa.float())
        line["x to fp64"] = clock(lambda: x.double(), k=5); line["w to fp64"] = clock(lambda: w.double(), k=5); line["fp64 product"] = clock(lambda: xd @ wd.T, k=5); line["lengths of x"] = clock(lambda: (xd * xd).sum(-1).sqrt(), k=5); line["lengths of w"] = clock(lambda: (wd * wd).sum(-1).sqrt(), k=5)
        s = (xd @ wd.T).contiguous(); nx, nw = (xd * xd).sum(-1).sqrt(), (wd * wd).sum(-1).sqrt(); zx, zw = torch.zeros(M, dtype=torch.float64, device=dev), torch.zeros(N, dtype=torch.float64, device=dev); o = torch.empty(n, dtype=torch.int32, device=dev); line["fp64: deciding"] = clock(lambda: same.run("s_dec", (s, nx, nw, zx, zw, o, I(M), I(N), I(K)), n, dev), k=5); full[kind] = line["x to fp64"] + line["fp64 product"] + line["lengths of x"] + line["fp64: deciding"]
        line["ordinary bf16 product"] = clock(lambda: x @ w.T, k=5)
        for k in use: a_, b_ = (x, w) if k.startswith("bf16") else (x.float(), w.float()); line[f"whole product, {k}"] = clock(lambda: mul(a_, b_, K, k), k=5)
        A = mul(xa, wa, K, mode)[0]; line["absolute product"] = clock(lambda: mul(xa, wa, K, mode), k=5)
        for c in CS: q = K if c == "whole" else c; p = mul(xf, wf, q, mode); line[f"pieces of {c}: products"] = clock(lambda: mul(xf, wf, q, mode), k=3); line[f"pieces of {c}: adding, deciding"] = clock(lambda: decide(p, A, q, K, 1.0, n), k=3); del p
        O = torch.zeros(n, dtype=torch.int16, device=dev); at = at.long(); j = {}
        if at.numel():
            for g in G:
                O.zero_(); f = lambda: same.run("s_list", (at, x, w, O, cnt, I(g), same.L(at.numel()), I(N), I(K)), 256 * ((at.numel() * g + 255) // 256), dev); f(); r = int(((O[at].int() & 65535) != right[at]).sum()); z = int((((O[at].int() ^ right[at]) & 65535 & 32767) != 0).sum()); (bad.append("list") if z else None); j[g] = 1e6 * clock(f) / at.numel(); line[f"again, {g} threads an output, ns for one"] = j[g]
                if z: print(f"SPLIT {S} FAIL list, {g} threads: {z} of {at.numel()} different")
        cell[kind] = min(j.values()) if j else float("nan"); print(f"SPLIT {S} {many} x [512 x {K} x {N}], undecided list of layer 14: {at.numel()} | ms: " + ", ".join(f"{k} {v:.4f}" for k, v in line.items()), flush=True)
        for k, v in line.items():
            if "ns for one" not in k: tot[k] += many * v
        for c in CS:
            u = int(st_[kind, c, 1.0][1]) / st_[kind, c, 1.0][0]; a = line["absolute product"] + line[f"pieces of {c}: products"] + line[f"pieces of {c}: adding, deciding"]; b = u * n * cell[kind] / 1e6; tot[f"= pieces of {c}: first stage"] += many * a; tot[f"= pieces of {c}: again, scattered"] += many * b; tot[f"= pieces of {c}: least of both for every size"] += many * min(a + b, full[kind]); print(f"SPLIT {S}    break-even {N} x {K}, pieces of {c}: first stage {a:.3f} + {100 * u:.2f} % x {n} x {cell[kind]:.2f} ns = {a:.3f} + {b:.3f} = {a + b:.3f} ms, fp64 whole {full[kind]:.3f} ms: {'QUICKER' if a + b < full[kind] else 'slower'}")
        tot["= fp64 whole, weights kept"] += many * full[kind]; del xd, wd, s, A, O, o
    for k, v in tot.items(): print(f"SPLIT {S} all linear layers but the last, {'one text'}: {k}: {v:.2f} ms")
    for c in (64, 32, 16):      # do they lie in a few rows or columns?
        T = collections.Counter(); q = len(X8); share = {"rows": [], "columns": []}
        for kind, d, nm, r, k in places:
            if d != c: continue
            N, K = kind; M = 512; tr, tk = full[kind] / M, full[kind] / N; ce = cell[kind] / 1e6; a = r.sum().item(); T["scattered"] += a * ce
            for nn, v in (("rows", r), ("columns", k)):
                s = v.sort(descending=True).values.float(); a and share[nn].append(float(s[:max(1, len(s) // 10)].sum() / a))
            T["rows by fp64 product where cheaper"] += sum(min(v * ce, tr) for v in r.tolist()); T["columns by fp64 product where cheaper"] += sum(min(v * ce, tk) for v in k.tolist())
        print(f"SPLIT {S} where the undecided lie, pieces of {c}: the fullest tenth of the rows holds {100 * st.mean(share['rows']):.1f} %, of the columns {100 * st.mean(share['columns']):.1f} % (10 % would be even) | ms for one text, computed from the measured prices: " + ", ".join(f"{k} {v / q:.1f}" for k, v in T.items()))

@torch.no_grad()
def assume():
    mul, use = cublas(); g = torch.Generator(device="cuda").manual_seed(11); R = lambda *s: torch.rand(*s, generator=g, device="cuda"); M = 64
    def make(kind, K):
        x, w = torch.ones(M, K, device="cuda"), torch.ones(M, K, device="cuda"); e = lambda t: torch.exp2(t.float()); r = torch.arange(M, device="cuda")[:, None]; k = torch.arange(K, device="cuda")[None]
        if kind == "exponents at random": x = e((R(M, K) * 24).floor() - 12) * (1 + (R(M, K) * 128).floor() / 128) * (R(M, K) < .5).float().mul(2).sub(1); w = e((R(M, K) * 24).floor() - 12) * (1 + (R(M, K) * 128).floor() / 128)
        if kind == "all positive, odd last places": x = x * (1 + (2 * (r % 64) + 1) / 128); w = w * (1 + (2 * ((r * 7) % 64) + 1) / 128)
        if kind == "one large, then half a last place": x = x * 2.0 ** -12 * (1 + (r % 8) / 128); w = w * 2.0 ** -12; x[:, 0] = 1; w[:, 0] = 1
        if kind == "one large, then just under one last place": x = x * 2.0 ** -12 * (1 + 127 / 128); w = w * 2.0 ** -11 * (1 - (r % 8 + 1) / 256); x[:, 0] = 1; w[:, 0] = 1
        if kind == "large, small, minus large": x = x * 2.0 ** -12 * (1 + (r % 8) / 128); w = w * 2.0 ** -12; x[:, 0] = 1; x[:, -1] = -1; w[:, 0] = w[:, -1] = 1
        if kind == "signs by turns": x = x * (1 + (k % 2) * (r % 8) / 128) * (1 - 2 * (k % 2)) * e(-(k % 13)); w = w * (1 + ((k * 5 + r) % 128) / 128)
        if kind == "falling": x = x * e(-(k % 26)) * (1 + ((k + r) % 128) / 128)
        if kind == "tiny (products near 2^-130)": x = x * 2.0 ** -65 * (1 + (r % 128) / 128); w = w * 2.0 ** -65
        if kind == "huge that cancel": x = x * 2.0 ** 63 * (1 - 2 * (k % 2)); w = w * 2.0 ** 63 * (1 + ((k // 2) % 2) / 4)
        return x.bfloat16(), w.bfloat16()
    KINDS = ("exponents at random", "all positive, odd last places", "one large, then half a last place", "one large, then just under one last place", "large, small, minus large", "signs by turns", "falling", "tiny (products near 2^-130)", "huge that cancel"); worst = collections.defaultdict(float); n = 0; broken = {1: 0, 2: 0}
    for mode in use:
        for kind in KINDS:
            line = []
            for K, c in ((64, 64), (256, 256), (2048, 2048), (6144, 6144), (2048, 64), (6144, 16)):
                top = fin = zero = 0; hit = [0, 0]
                for shuffled in (False, True):
                    x, w = make(kind, K)
                    if shuffled: p = torch.randperm(K, generator=g, device="cuda"); x, w = x[:, p], w[:, p]
                    s = mul(x, w, c, mode).double(); X, W = x.double().unflatten(1, (-1, c)).transpose(0, 1), w.double().unflatten(1, (-1, c)).transpose(0, 1); t, A = X @ W.transpose(1, 2), X.abs() @ W.abs().transpose(1, 2); ok = s.isfinite(); fin += int((~ok).sum()); zero += int(((s == 0) & (t != 0)).sum()); d = (s - t).abs()[ok]; a = A[ok]; n += s.numel()
                    if not d.numel(): continue
                    top = max(top, float((d / (U * a)).max()))
                    for i, f in enumerate((1, 2)): hit[i] += int((d > 1.0001 * ((c + 2) * f * U * a + c * 2.0 ** -126)).sum())
                broken[1] += hit[0]; broken[2] += hit[1]; worst[mode] = max(worst[mode], top if "tiny" not in kind else 0); line.append(f"{c} of {K}: {top:.1f} (allowed {c + 2}; past it {hit[0]}, past the double {hit[1]}; not finite {fin}, flushed to 0 {zero})")
            print(f"ASSUME {mode} | {kind} | largest error in units of 2^-24 A: " + "; ".join(line), flush=True)
    print(f"ASSUME sums compared {n} | bound broken with f = 1: {broken[1]}, with f = 2: {broken[2]} | largest error in all: {dict(worst)} | seen in tests, not proved")
dict(whole=whole, parts=parts, floor=floor, first=first, assume=assume)[part](); print(f"SPLIT {S} {part} {'PASS' if not bad else 'FAIL ' + str(bad)} | {time.time() - T0:.0f} s"); sys.exit(bool(bad))
