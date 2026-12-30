"""CPU against GPU, bit for bit. 1: the same inputs (caught on the CPU) through every linear layer on both. 2: the whole model on both, layer by layer: where does the first difference come from? 3: ordinary PyTorch on the same inputs, for comparison."""
import sys, torch, cspec
from transformers import AutoModelForCausalLM, AutoTokenizer
name = sys.argv[1]; tok = AutoTokenizer.from_pretrained(name); m = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).eval(); G = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).cuda().eval()
ids = tok.apply_chat_template([{"role": "user", "content": "Explain in two sentences why the sky is blue."}], add_generation_prompt=True, enable_thinking=False, return_tensors="pt", return_dict=True)["input_ids"]
B = lambda t: t.detach().cpu().contiguous().view(torch.int16)
def trace(model, ids, plain):
    R = []; H = [q.register_forward_hook(lambda q, i, o, n=n: R.append((n, i[0].detach().cpu(), o.detach().cpu()))) for n, q in model.named_modules() if isinstance(q, torch.nn.Linear)]
    with torch.no_grad(): o = model(ids).logits
    for h in H: h.remove()
    return R, o.cpu()
pc, lp = trace(m, ids, True); pg, lpg = trace(G, ids.cuda(), True); lib = cspec.install(); uc, lc = trace(m, ids, False); ug, lg = trace(G, ids.cuda(), False)
W = dict(m.named_modules()); same = tot = 0
for n, x, o in uc:
    g = cspec.matmul(x.reshape(-1, x.shape[-1]).contiguous().cuda(), W[n].weight.detach().contiguous().cuda()); tot += g.numel(); same += int((B(g) == B(o).view(g.shape)).sum())
print(f"UNIT same inputs, CPU against GPU: outputs compared {tot} / expected {sum(o.numel() for _, _, o in uc)} / different {tot - same}, layers {len(uc)}")
D = lambda a, b: int((B(a) != B(b)).sum())
def first(a, b):
    for (n, x, o), (_, y, p) in zip(a, b):
        if D(x, y) or D(o, p): return f"{n}: inputs different {D(x, y)} of {x.numel()}, outputs different {D(o, p)} of {o.numel()}"
    return "none"
print("UNIT whole model, CPU against GPU: first layer that differs:", first(uc, ug), "| final logits different", D(lc, lg), "of", lc.numel()); print("PLAIN whole model, CPU against GPU: first layer that differs:", first(pc, pg), "| final logits different", D(lp, lpg), "of", lp.numel())
import types
x0 = [(n, x) for n, x, o in uc]; dif = tot = wc = wg = 0; F = cspec._plain; del lib
E = {n: o for n, _, o in uc}
for n, x in x0:
    X = x.reshape(-1, x.shape[-1]); w = W[n].weight.detach(); a = torch.matmul(X, w.t()); b = torch.matmul(X.cuda(), w.cuda().t()).cpu(); e = E[n].reshape(a.shape); tot += a.numel(); dif += D(a, b); z = lambda t: t + 0.0; wc += int((a != e).sum()); wg += int((b != e).sum())
print(f"PLAIN same inputs: outputs {tot}, CPU against GPU different {dif}; not the exact sum rounded once: CPU {wc}, GPU {wg}")
