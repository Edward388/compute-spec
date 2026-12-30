"""What went through the unit, layer by layer, and what did not. usage: measure.py MODEL cuda|cpu TOKENS unit|plain OUT.pt     compare: measure.py compare A.pt B.pt
The generation is the one of generate.py (greedy). The first forward pass is recorded operation by operation, so that two runs can be compared up to the first operation whose result differs."""
import collections, hashlib, sys, time, torch
B = lambda t: t.detach().cpu().contiguous()
def bits(a, b): a, b = B(a), B(b); return int((a != b).sum()) if not a.is_floating_point() else int((a.view({2: torch.int16, 4: torch.int32, 8: torch.int64}[a.element_size()]) != b.view({2: torch.int16, 4: torch.int32, 8: torch.int64}[b.element_size()])).sum())
if sys.argv[1] == "compare":
    a, b = torch.load(sys.argv[2]), torch.load(sys.argv[3]); print(f"COMPARE {a['what']} with {b['what']}"); print("  same tokens:", a["ids"] == b["ids"], len(a["ids"]), "| steps whose logits are equal bit for bit:", sum(x == y for x, y in zip(a["steps"], b["steps"])), "of", len(a["steps"]))
    x, y = [[(n, o) for n, o in t["trace"] if o is not None] for t in (a, b)]; ka, kb = [collections.Counter(n for n, _ in q) for q in (x, y)]; i = 0; dif = 0; first = None
    for (n, o), (m, p) in zip(x, y):
        if o.shape != p.shape or o.dtype != p.dtype: print(f"  operation {i}: {n} / {m}, shapes or types differ, stop"); break
        d = bits(o, p)
        if d and first is None: first = f"operation {i} of {len(x)}: {n} / {m}, {d} of {o.numel()} values differ"
        dif += d > 0; i += 1
    print("  first operation with a different result:", first, "| compared", i, "of", len(x), "and", len(y), "| with a different result", dif); sys.exit()
name, dev, N, how, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4], sys.argv[5]
import cspec
from transformers import AutoModelForCausalLM, AutoTokenizer
from torch.utils._python_dispatch import TorchDispatchMode
lib = cspec.install() if how == "unit" else None
tok = AutoTokenizer.from_pretrained(name); model = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).to(dev).eval()
ids = tok.apply_chat_template([{"role": "user", "content": "Explain in two sentences why the sky is blue."}], add_generation_prompt=True, enable_thinking=False, return_tensors="pt", return_dict=True).to(dev); L0 = ids["input_ids"].shape[1]
sync = lambda: torch.cuda.synchronize() if dev == "cuda" else None
with torch.no_grad(): model(ids["input_ids"][:, :2])           # warm up: compile the kernels
for k in cspec.C: cspec.C[k] = 0
cspec.PER.clear(); steps = []; h = model.lm_head.register_forward_hook(lambda m, i, o: steps.append(hashlib.sha256(B(o).view(torch.int16).numpy().tobytes()).hexdigest()[:16])); sync(); t = time.time(); r = model.generate(**ids, max_new_tokens=N, do_sample=False); sync(); t = time.time() - t; h.remove(); new = r[0, L0:].tolist()
print(f"MEASURE {name} {dev} {how}: prompt {L0} tokens, {len(new)} new tokens, positions computed {L0 + len(new) - 1}, next-token choices {len(steps)}, {t:.2f} s = {len(new) / t:.1f} tokens/s"); print("TEXT", tok.decode(new, skip_special_tokens=True))
if how == "unit":
    P = {m.weight.data_ptr(): (n, tuple(m.weight.shape)) for n, m in model.named_modules() if isinstance(m, torch.nn.Linear)}; G = collections.OrderedDict(); bad = []
    for a, (n, s) in P.items():
        q = cspec.PER.get(a); want = [len(new), L0 + len(new) - 1 if n != "lm_head" else len(new)]
        if q is None or q[:2] != want: bad.append((n, q))
        g = G.setdefault((n.split(".")[-1], s), [0] * 8); g[0] += 1
        for i, v in enumerate(q or [0] * 7): g[i + 1] += v
    print(f"LAYERS linear layers in the model {len(P)}, through the unit {len(set(P) & set(cspec.PER))}, not as expected {len(bad)} {bad[:2]}, products from elsewhere {len(set(cspec.PER) - set(P))}, left to PyTorch {cspec.C['left_to_pytorch']}")
    print("LAYER name | weights (out, in) | layers | calls | rows | outputs | first pass | later passes | software | refused")
    for (n, s), g in G.items(): print("LAYER", n, "|", s, "|", " | ".join(map(str, g)))
    print("TOTAL", cspec.C)
trace = []; ops = collections.Counter()
class Rec(TorchDispatchMode):
    def __torch_dispatch__(s, f, types, args=(), kw=None):
        r = f(*args, **(kw or {})); q = r[0] if isinstance(r, (tuple, list)) and len(r) else r; n = str(f)
        if isinstance(q, torch.Tensor) and q.is_floating_point() and not any(w in n for w in ("view", "expand", "transpose", "slice", "select", "detach", "unsqueeze", "_to_copy", "empty", "alias", "permute", "reshape", "split", "as_strided", "copy_", "fill", "zero", "result_type")): ops[n, str(q.dtype)[6:]] += 1; trace.append((n, B(q)))
        return r
with torch.no_grad(), Rec(): model(ids["input_ids"])
print("OPERATIONS in one pass over the prompt that compute floating-point values:", ", ".join(f"{n[5:]} ({d}) x{c}" for (n, d), c in ops.most_common())); torch.save({"what": f"{how} {dev}", "ids": new, "steps": steps, "trace": trace}, out)
