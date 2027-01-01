"""Every operation PyTorch really runs for one prompt and its 32 new tokens, with the types of its tensors, and who computes it.
usage: census.py MODEL_DIR OUT.txt      (the same setting as the full test: CSPEC_SAME=all CSPEC_ANY=1, and CSPEC_GENERATED=DIR or CSPEC_FAST=1)
An operation that this library takes over (linear, mean, attention, rsqrt, cos, sin, silu, pow, x ** 2) is counted once, as ours; what runs inside it is ours too and not counted again."""
import collections, sys, torch, cspec
from transformers import AutoModelForCausalLM, AutoTokenizer
from torch.utils._python_dispatch import TorchDispatchMode
_, name, out = sys.argv; lib = cspec.install(); import same
OURS = {"linear.default", "mean.dim", "scaled_dot_product_attention.default", "rsqrt.default", "cos.default", "sin.default", "exp.default", "silu.default", "sigmoid.default", "tanh.default", "pow.Scalar", "pow.Tensor_Scalar"}
N = collections.Counter(); depth = [0]
def types(a):
    t = [str(x.dtype).replace("torch.", "") for x in a if isinstance(x, torch.Tensor)]
    return ",".join(t) or "-"
class Census(TorchDispatchMode):
    def __torch_dispatch__(s, f, ty, args=(), kw=None):
        n = str(f)[5:]
        if depth[0]: return f(*args, **(kw or {}))
        r0 = f; mine = n in OURS
        if mine: depth[0] += 1
        try: r = f(*args, **(kw or {}))
        finally:
            if mine: depth[0] -= 1
        q = r[0] if isinstance(r, (tuple, list)) and len(r) else r; ot = str(q.dtype).replace("torch.", "") if isinstance(q, torch.Tensor) else "-"
        N[(("ours: " + ("generated answer.c" if n == "linear.default" and cspec.GEN else "by hand")) if mine else "PyTorch", n, types(list(args) + list((kw or {}).values())), ot)] += 1
        return r
tok = AutoTokenizer.from_pretrained(name); m = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).eval()
with torch.no_grad():
    x = tok.apply_chat_template([{"role": "user", "content": "Explain in two sentences why the sky is blue."}], add_generation_prompt=True, enable_thinking=False, return_tensors="pt", return_dict=True)["input_ids"]
    with Census(): m.generate(x, attention_mask=torch.ones_like(x), max_new_tokens=32, do_sample=False)
with open(out, "w") as o:
    for (who, n, ti, to), c in sorted(N.items(), key=lambda kv: (kv[0][0], -kv[1])): print(f"{c:7d}  {who:28s} {n:40s} in {ti:40s} out {to}", file=o)
    print(f"ALL {sum(N.values())} | ours {sum(c for k, c in N.items() if k[0] != 'PyTorch')} | PyTorch {sum(c for k, c in N.items() if k[0] == 'PyTorch')}", file=o)
print(open(out).read())
