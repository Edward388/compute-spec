"""Every operation of the model, one by one: the inputs that it got on the CPU are saved and given to the same operation on the GPU, and the outputs are compared bit for bit. usage: ops_check.py MODEL OUT.md     with CSPEC_SAME set: with our definitions"""
import collections, os, sys, torch, cspec
from transformers import AutoModelForCausalLM, AutoTokenizer
from torch.utils._pytree import tree_map
from torch.utils._python_dispatch import TorchDispatchMode
name = sys.argv[1]; lib = cspec.install() if os.environ.get("PLAIN") != "1" else None; R = collections.OrderedDict(); SKIP = collections.Counter(); phase = "model made"
T = lambda t, d: t.detach().to(d) if isinstance(t, torch.Tensor) else t
def bits(a, b): v = {1: torch.uint8, 2: torch.int16, 4: torch.int32, 8: torch.int64}; a, b = a.contiguous(), b.cpu().contiguous(); return int((a.view(v[a.element_size()]) != b.view(v[b.element_size()])).sum()) if a.shape == b.shape and a.dtype == b.dtype else -1
class Both(TorchDispatchMode):
    def __torch_dispatch__(s, f, types, args=(), kw=None):
        kw = kw or {}; q = [t for t in torch.utils._pytree.tree_leaves((args, kw)) if isinstance(t, torch.Tensor)]; n = str(f)[5:]
        if not q or any(t.device.type != "cpu" for t in q) or "device" in kw and "cuda" in str(kw["device"]): SKIP[n] += 1; return f(*args, **kw)
        saved = tree_map(lambda t: T(t, "cuda").clone() if isinstance(t, torch.Tensor) else t, (args, kw)); k2 = {k: (torch.device("cuda") if k == "device" and v is not None else v) for k, v in saved[1].items()}
        same_in = sum(bits(a, b) for a, b in zip(q, [t for t in torch.utils._pytree.tree_leaves(saved) if isinstance(t, torch.Tensor)]) if a.numel()); r = f(*args, **kw)
        try: g = f(*saved[0], **k2)
        except Exception as e: SKIP[n + " (" + type(e).__name__ + ")"] += 1; return r
        a, b = [[t for t in torch.utils._pytree.tree_leaves(x) if isinstance(t, torch.Tensor)] for x in (r, g)]; E = "" if "pow" not in n else f", exponent {args[1]}" if not isinstance(args[1], torch.Tensor) else f", {args[0]} to {args[1].numel()} exponents between {float(args[1].min()):.4g} and {float(args[1].max()):.4g}"; w = R.setdefault((phase, n + E, ", ".join(str(t.dtype)[6:] for t in q) + " to " + ", ".join(str(t.dtype)[6:] for t in a)), [0, 0, 0, 0]); w[0] += 1; w[1] += sum(t.numel() for t in a); w[2] += sum(bits(x, y) for x, y in zip(a, b)); w[3] += same_in; return r
tok = AutoTokenizer.from_pretrained(name)
import transformers; cfg = transformers.AutoConfig.from_pretrained(name); from transformers.modeling_rope_utils import ROPE_INIT_FUNCTIONS
with torch.no_grad(), Both(): ROPE_INIT_FUNCTIONS["default"](cfg, "cpu")          # the table of frequencies, which is computed when the model is made
phase = "one pass"; model = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).eval(); ids = tok.apply_chat_template([{"role": "user", "content": "Explain in two sentences why the sky is blue."}], add_generation_prompt=True, enable_thinking=False, return_tensors="pt", return_dict=True)
with torch.no_grad(), Both(): model(**ids)
L = ["| When | Operation | Types | Calls | Values compared | Different |", "|---|---|---|---|---|---|"] + [f"| {p} | `{n}` | {d} | {w[0]} | {w[1]} | {w[2]} |" for (p, n, d), w in R.items()]; open(sys.argv[2], "w").write("\n".join(L) + "\n")
print("\n".join(L)); print("OPS not compared (no tensor among the inputs, or refused):", dict(SKIP)); print(f"OPS operations {len(R)}, values compared {sum(w[1] for w in R.values())}, inputs that differed {sum(w[3] for w in R.values())}, operations with a different result {sum(w[2] != 0 for w in R.values())}")
