"""Does the model stay as good? Ordinary PyTorch bf16, the unit with our definitions, and fp32 as the yardstick, on the same texts on the GPU. usage: quality.py MODEL TEXTS.jsonl"""
import json, os, sys, torch, cspec
from transformers import AutoModelForCausalLM, AutoTokenizer
name = sys.argv[1]; tok = AutoTokenizer.from_pretrained(name); load = lambda d: AutoModelForCausalLM.from_pretrained(name, dtype=d).cuda().eval(); T = [json.loads(l) for l in open(sys.argv[2])]; T = [t.get("text") or t.get("prompt") for t in T]; X = [tok(t, return_tensors="pt").input_ids[:, :512].cuda() for t in T]; X = [x for x in X if x.shape[1] > 8]
def go(m): 
    with torch.no_grad(): return [m(x).logits[0].float().cpu() for x in X]
def gen(m, x):
    with torch.no_grad(): return m.generate(x, attention_mask=torch.ones_like(x), max_new_tokens=48, do_sample=False)[0, x.shape[1]:].tolist()
f = load(torch.float32); lf = go(f); del f; m = load(torch.bfloat16); lp = go(m); gp = [gen(m, x[:, :64]) for x in X[:8]]; lib = cspec.install(); ls = go(m); gs = [gen(m, x[:, :64]) for x in X[:8]]
def nll(l): s = n = 0; return sum(float(torch.nn.functional.cross_entropy(a[:-1].double(), x[0, 1:].cpu(), reduction="sum")) for a, x in zip(l, X)) / sum(x.shape[1] - 1 for x in X)
def d(a, b): q = torch.cat([(x - y).abs().flatten() for x, y in zip(a, b)]); t = torch.cat([x.argmax(-1) == y.argmax(-1) for x, y in zip(a, b)]); kl = torch.cat([(x.double().softmax(-1) * (x.double().log_softmax(-1) - y.double().log_softmax(-1))).sum(-1) for x, y in zip(a, b)]); return f"mean score difference {q.mean():.4f}, largest {q.max():.3f}, same next token {int(t.sum())} of {len(t)}, mean KL {kl.mean():.2e}"
print(f"QUALITY {name}: texts {len(X)}, positions {sum(x.shape[1] for x in X)}; mean negative log-likelihood per token: fp32 {nll(lf):.5f}, ordinary bf16 {nll(lp):.5f}, ours {nll(ls):.5f}"); print("QUALITY ordinary bf16 against fp32:", d(lf, lp)); print("QUALITY ours against fp32:", d(lf, ls)); print("QUALITY ours against ordinary bf16:", d(lp, ls)); print("QUALITY sentences of 48 tokens equal to ordinary bf16:", sum(a == b for a, b in zip(gp, gs)), "of", len(gp)); print("TOTAL", cspec.C)
