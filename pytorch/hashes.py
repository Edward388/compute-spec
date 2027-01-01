"""One run on one machine: a hash of the output of every operation, time per operation, and whether the answer depends on batch, threads or the way the tokens are fed.
usage: hashes.py run MODEL cpu|cuda OUT.json     (CSPEC_SAME=all: our definitions; PLAIN=1: ordinary PyTorch)
       hashes.py compare A.json B.json ...       every file against the first: the first operation that differs, and layer by layer"""
import collections, hashlib, json, os, platform, sys, time
if sys.argv[1] == "compare":
    F = [json.load(open(f)) for f in sys.argv[2:]]; a = F[0]; print("HASH reference:", a["what"], "| operations", len(a["ops"]))
    for b in F[1:]:
        x, y = a["ops"], b["ops"]; k = next((i for i, (p, q) in enumerate(zip(x, y)) if p != q), None); same_len = len(x) == len(y); per = collections.OrderedDict()
        for p, q in zip(x, y): c = per.setdefault(p[0], [0, 0]); c[0] += 1; c[1] += p != q
        print(f"HASH {b['what']}: operations compared {min(len(x), len(y))} / expected {len(x)} and {len(y)} / different {sum(p != q for p, q in zip(x, y))} | first difference: {'none' if k is None else f'operation {k}, {x[k][0]}, {x[k][1]} / {y[k][1]}'} | steps of the generation equal {sum(p == q for p, q in zip(a['steps'], b['steps']))} of {len(a['steps'])} and {len(b['steps'])} | {'PASS' if k is None and same_len and a['steps'] == b['steps'] else 'DIFFERENT'}")
        print("LAYERS", " ".join(f"{n}:{'same' if not c[1] else 'DIFFERENT'}" for n, c in per.items()))
    sys.exit()
import torch, cspec
from transformers import AutoModelForCausalLM, AutoTokenizer
from torch.utils._python_dispatch import TorchDispatchMode
_, _, name, dev, out = sys.argv; lib = None if os.environ.get("PLAIN") == "1" else cspec.install(); B = lambda t: t.detach().cpu().contiguous(); H = lambda t: hashlib.sha256(B(t).reshape(-1).view(torch.uint8).numpy().tobytes()).hexdigest()[:16]
sync = torch.cuda.synchronize if dev == "cuda" else lambda: None; tok = AutoTokenizer.from_pretrained(name); model = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).to(dev).eval(); where = ["outside"]
for n, m in model.named_modules():
    if n.count(".") == 2 or n in ("model.embed_tokens", "model.norm", "model.rotary_emb", "lm_head"): m.register_forward_pre_hook(lambda m, i, n=n: where.append(n)); m.register_forward_hook(lambda m, i, o: where.pop() and None)
ops = []; tm = collections.defaultdict(lambda: [0, 0.0]); chip = torch.cuda.get_device_name() if dev == "cuda" else next((l.split(":")[1].strip() for l in (open("/proc/cpuinfo") if __import__("os").path.exists("/proc/cpuinfo") else ["model name: " + __import__("subprocess").run(["sysctl", "-n", "machdep.cpu.brand_string"], capture_output=True, text=True).stdout.strip()]) if "model name" in l), platform.machine())
class Rec(TorchDispatchMode):
    def __torch_dispatch__(s, f, types, args=(), kw=None):
        sync(); t = time.perf_counter(); r = f(*args, **(kw or {})); sync(); t = time.perf_counter() - t; n = str(f)[5:]; q = r[0] if isinstance(r, (tuple, list)) and len(r) else r
        if isinstance(q, torch.Tensor): c = tm[n]; c[0] += 1; c[1] += t
        if isinstance(q, torch.Tensor) and q.is_floating_point() and not any(w in n for w in ("empty", "_to_copy")) : ops.append((where[-1], n, H(q)))
        return r
P = ["Explain in two sentences why the sky is blue.", "What is 17 times 23?", "Write one line about the sea.", "Name three metals and their symbols, and say which one is the lightest."]
enc = lambda p: tok.apply_chat_template([{"role": "user", "content": p}], add_generation_prompt=True, enable_thinking=False, return_tensors="pt", return_dict=True)["input_ids"].to(dev)
X = [enc(p) for p in P]; steps = []
with torch.no_grad():
    model(X[0][:, :2])
    ops.append(("model made", "inv_freq", H(model.model.rotary_emb.inv_freq)))
    with Rec(): model(X[0])
    T = sorted(tm.items(), key=lambda kv: -kv[1][1]); tot = sum(v[1] for _, v in T)
    h = model.lm_head.register_forward_hook(lambda m, i, o: steps.append(H(o))); g = model.generate(X[0], attention_mask=torch.ones_like(X[0]), max_new_tokens=32, do_sample=False); h.remove()
    what = f"{'ordinary PyTorch' if lib is None else 'ours, fp64 first' if cspec.FAST else 'ours, unit'}, {chip}"; print(f"RUN {what}, torch {torch.__version__}, threads {torch.get_num_threads()}"); print("TEXT", tok.decode(g[0, X[0].shape[1]:], skip_special_tokens=True))
    print(f"TIME one pass over {X[0].shape[1]} tokens, {tot * 1000:.1f} ms measured operation by operation (this slows it down): " + "; ".join(f"{n} {v[1] * 1000:.1f} ms ({100 * v[1] / tot:.0f} %, {v[0]} calls)" for n, v in T[:12]))
    # the same questions in other ways. Reference: each text alone, all tokens at once
    ref = [model(x).logits[0] for x in X]; diff = lambda a, b: int((B(a).view(torch.int16) != B(b).view(torch.int16)).sum()); R = []
    n = d = 0
    for x, r in zip(X, ref):
        past = None; L = []
        for i in range(x.shape[1]): q = model(x[:, i:i + 1], past_key_values=past, use_cache=True); past = q.past_key_values; L.append(q.logits[0, 0])
        L = torch.stack(L); n += L.numel(); d += diff(L, r)
    R.append(("one token at a time", n, d)); y = X[0]
    for b in (2, 3, 8): o = model(y.repeat(b, 1)).logits; R.append((f"batch of {b} equal texts", o.numel(), sum(diff(z, ref[0]) for z in o)))
    m = max(x.shape[1] for x in X); pad = tok.pad_token_id; I = torch.cat([torch.cat([torch.full((1, m - x.shape[1]), pad, device=dev), x], 1) for x in X]); A = torch.cat([torch.cat([torch.zeros(1, m - x.shape[1], dtype=torch.long, device=dev), torch.ones_like(x)], 1) for x in X]); pos = (A.cumsum(1) - 1).clamp(min=0)
    o = model(I, attention_mask=A, position_ids=pos).logits; R.append((f"batch of {len(X)} different texts, filled up on the left", sum(r.numel() for r in ref), sum(diff(o[i, m - x.shape[1]:], r) for i, (x, r) in enumerate(zip(X, ref)))))
    if dev == "cpu":
        k = torch.get_num_threads()
        for t in (1, 5, k):
            torch.set_num_threads(t)
            if lib is not None: import ctypes; ctypes.CDLL("libgomp.so.1").omp_set_num_threads(t)
            o = model(y).logits[0]; R.append((f"{t} threads", o.numel(), diff(o, ref[0])))
    for w, n, d in R: print(f"WAY {what} | {w}: scores compared {n}, different {d} {'same' if d == 0 else 'DIFFERENT'}")
# speed without any recording: the same generation, twice, the faster one
with torch.no_grad():
    s = []
    for _ in range(2): sync(); t = time.perf_counter(); q = model.generate(X[0], attention_mask=torch.ones_like(X[0]), max_new_tokens=32, do_sample=False, eos_token_id=-1); sync(); s.append((q.shape[1] - X[0].shape[1]) / (time.perf_counter() - t))
print(f"SPEED {what}: {max(s):.1f} tokens/s ({', '.join(f'{v:.1f}' for v in s)})"); print("COUNTS", cspec.C)
json.dump({"what": what, "ops": ops, "steps": steps}, open(out, "w"))
