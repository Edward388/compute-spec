"""CPU side of the layer kit (torch, stage3/fv2.py): for one model, the inputs of all seven linear layers of every decoder layer on one text (captured from the plain bf16
model; every chip gets the same inputs), and the reference: per linear layer the hash of fv2.linear's output bits and the hash of the prepared weights.
usage: layers_make.py <snapshot> <text> <tokens> <out prefix>   ->  <prefix>_x.npz, <prefix>_refs.json"""
import sys, json, hashlib, numpy as np, torch
sys.path.insert(0, __import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "..")); import fv2
from transformers import AutoModelForCausalLM, AutoTokenizer
snap, text, T, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
NAMES = ["self_attn.q_proj", "self_attn.k_proj", "self_attn.v_proj", "self_attn.o_proj", "mlp.gate_proj", "mlp.up_proj", "mlp.down_proj"]
SRC = {"self_attn.q_proj": "attn", "self_attn.k_proj": "attn", "self_attn.v_proj": "attn", "self_attn.o_proj": "o", "mlp.gate_proj": "mlp", "mlp.up_proj": "mlp", "mlp.down_proj": "down"}
def bits(t): return t.contiguous().view(torch.int16).numpy().view(np.uint16)
def whash(w):
    s, qw, bw = fv2.wscale(w); f, p = torch.frexp(s.double()); h = hashlib.sha256()
    for a in (qw.to(torch.int8).numpy(), torch.round(f * 256).to(torch.int32).numpy(), (p - 8).to(torch.int32).numpy(), bw.numpy().astype(np.uint8)): h.update(np.ascontiguousarray(a).tobytes())
    return h.hexdigest()
tok = AutoTokenizer.from_pretrained(snap); m = AutoModelForCausalLM.from_pretrained(snap, torch_dtype=torch.bfloat16).eval()
ids = tok(open(text).read(), return_tensors="pt").input_ids[:, :T]; assert ids.shape[1] == T; cap = {}
hooks = [m.model.layers[i].get_submodule(nm).register_forward_hook(lambda mod, inp, o, i=i, nm=nm: cap.__setitem__((i, SRC[nm]), inp[0].detach()[0].clone()))
         for i in range(len(m.model.layers)) for nm in ("self_attn.q_proj", "self_attn.o_proj", "mlp.gate_proj", "mlp.down_proj")]
with torch.no_grad(): m.model(ids)
for h in hooks: h.remove()
X = {f"L{i}_{s}": bits(cap[(i, s)]) for (i, s) in cap}; refs = {"model": snap.split("models--")[-1].split("/")[0], "tokens": T, "layers": len(m.model.layers), "linear": {}}
for i, L in enumerate(m.model.layers):
    for nm in NAMES:
        w = L.get_submodule(nm).weight.detach(); o = bits(fv2.linear(cap[(i, SRC[nm])], w))
        refs["linear"][f"{i}.{nm}"] = {"src": f"L{i}_{SRC[nm]}", "out": hashlib.sha256(o.tobytes()).hexdigest(), "weights": whash(w), "shape": list(o.shape)}
    print(f"layer {i} done", flush=True)
np.savez_compressed(out + "_x.npz", **X); json.dump(refs, open(out + "_refs.json", "w"), indent=0)
print("LAYERS MADE", out, "| linear layers", len(refs["linear"]), "| all:", hashlib.sha256("".join(v["out"] for v in refs["linear"].values()).encode()).hexdigest()[:16])
