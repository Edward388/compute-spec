"""The bits of whole runs, to be compared between machines later. For each prompt: a hash of the output of every operation of one pass over the prompt, and of the scores of every step of the generation.
usage: bits.py MODEL cpu|cuda OUT.json     (CSPEC_SAME=all: ours; CSPEC_ANY=1 / CSPEC_FAST=1: other ways to the same bits; PLAIN=1: ordinary PyTorch; BITS_PROMPTS=1: only the first prompt). check_chip.py calls it.   Compare: hashes.py compare"""
import functools, hashlib, json, os, platform, sys, torch, check_chip, cspec
from transformers import AutoModelForCausalLM, AutoTokenizer
from torch.utils._python_dispatch import TorchDispatchMode
_, name, dev, out = sys.argv; plain = os.environ.get("PLAIN") == "1"; lib = None if plain else cspec.install(); H = check_chip.tensor_hash; FLIP = int(os.environ.get("BITS_FLIP", -1))
tok = AutoTokenizer.from_pretrained(name); model = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).to(dev).eval(); where = ["outside"]; ops, steps, texts = [], [], []
for n, m in model.named_modules():
    if n.count(".") == 2 or n in ("model.embed_tokens", "model.norm", "model.rotary_emb", "lm_head"): m.register_forward_pre_hook(lambda m, i, n=n: where.append(n)); m.register_forward_hook(lambda m, i, o: where.pop() and None)
class Rec(TorchDispatchMode):
    def __torch_dispatch__(s, f, types, args=(), kw=None):
        r = f(*args, **(kw or {})); n = str(f)[5:]; q = r[0] if isinstance(r, (tuple, list)) and len(r) else r
        if isinstance(q, torch.Tensor) and q.is_floating_point() and not any(w in n for w in ("empty", "_to_copy")):
            if len(ops) == FLIP: z = q.view({2: torch.int16, 4: torch.int32, 8: torch.int64}[q.element_size()]); z[(-1,) * z.dim()] ^= 1      # a test: the last bit of one number is wrong
            ops.append((f"prompt {j}: {where[-1]}", n, H(q)))
        return r
P = ["Explain in two sentences why the sky is blue.", "What is 17 times 23?", "Write one line about the sea.", "Name three metals and their symbols, and say which one is the lightest.", "서울에서 부산까지 기차로 얼마나 걸려?",
     "Write a Python function that returns the n-th Fibonacci number.", "Translate into French: The museum is closed on Mondays, but the garden stays open until sunset.",
     "A train leaves at 9:40 and arrives at 13:05. It stops for 12 minutes on the way and the distance is 287 km. How fast does it go on average while it moves? Think about the units, show the steps in order, and then give the answer rounded to one decimal place."]
chip = torch.cuda.get_device_name() if dev == "cuda" else next((l.split(":")[1].strip() for l in (open("/proc/cpuinfo") if __import__("os").path.exists("/proc/cpuinfo") else ["model name: " + __import__("subprocess").run(["sysctl", "-n", "machdep.cpu.brand_string"], capture_output=True, text=True).stdout.strip()]) if "model name" in l), platform.machine())
what = f"{'ordinary PyTorch' if plain else 'ours, ' + ('fp64 first' if cspec.FAST else 'unit for any input' if cspec.ANY else 'recommended unit')}, {chip}"
P = P[:int(os.environ.get("BITS_PROMPTS", 99))]
REPLAY = os.environ.get("BITS_REPLAY") == "1"; LOOP = os.environ.get("BITS_LOOP") == "1"      # LOOP: with the choice of the token recorded as well
if REPLAY: import replay; replay.install(model, loop=LOOP, long=int(os.environ.get("BITS_LONG", 0)))
with torch.no_grad():
    model(tok("a b", return_tensors="pt")["input_ids"].to(dev)); ops.append(("model made", "inv_freq", H(model.model.rotary_emb.inv_freq))); cspec.C.update({k: 0 for k in cspec.C})
    for j, p in enumerate(P):
        x = tok.apply_chat_template([{"role": "user", "content": p}], add_generation_prompt=True, enable_thinking=False, return_tensors="pt", return_dict=True)["input_ids"].to(dev)
        with Rec(): model(x)
        if REPLAY and LOOP: q = model.generate(x, attention_mask=torch.ones_like(x), max_new_tokens=32, do_sample=False, output_logits=True, return_dict_in_generate=True); g = q.sequences; steps += [H(z.to(torch.bfloat16)[None]) for z in q.logits]
        elif REPLAY:      # the scores the program gets back, also those of a token that was played: no hook runs then
            f = model.forward; model.forward = functools.wraps(f)(lambda *a, **k: (lambda o: (steps.append(H(o.logits)), o)[1])(f(*a, **k))); g = model.generate(x, attention_mask=torch.ones_like(x), max_new_tokens=32, do_sample=False); model.forward = f
        else: h = model.lm_head.register_forward_hook(lambda m, i, o: steps.append(H(o))); g = model.generate(x, attention_mask=torch.ones_like(x), max_new_tokens=32, do_sample=False); h.remove()
        texts.append(g[0, x.shape[1]:].tolist())
if REPLAY:
    print("BITS tokens recorded and played:", replay.SAID, "| steps", len(steps))
    if replay.SAID["played"] != len(steps) - len(P): sys.exit("BITS FAIL: not every token after the first was played")
    if LOOP and replay.SAID.get("loops", 0) != len(P): sys.exit("BITS FAIL: generate did not go through the recorded loop: this is not the code whose speed is measured")
    import joined; print(f"BITS joined kernels in all {replay.SAID.get('joined', 0)} of {replay.SAID['recorded']} recordings | launches of joined kernels while recording {joined.LAUNCHED}")
    if replay.SAID.get("joined", 0) != replay.SAID["recorded"] or not joined.LAUNCHED: sys.exit("BITS FAIL: the joined kernels were not used: this is not the code whose speed is measured")
print("BITS left over by fp64 [undecided, lists too short, most in one, not all computed]:", __import__("same").settle())      # stops if an answer was left out
S = __import__("same"); print(f"BITS computed by the new kernel {S.WAYS['one kernel']:,}, the old way {S.WAYS['long way']:,}, new kernel up to {S.ONE_M} rows")
if not plain and dev == "cuda" and S.COUNT_ONE and S.WAY["one"] and not S.WAYS["one kernel"]: sys.exit("BITS FAIL: the new kernel computed nothing")
print(f"BITS {name}, {what}, torch {torch.__version__}, threads {torch.get_num_threads()}: prompts {len(P)}, operations {len(ops)}, steps {len(steps)}, hash of everything {hashlib.sha256(json.dumps([ops, steps, texts]).encode()).hexdigest()[:16]}"); print("BITS attention", __import__("same").ATTENTION, __import__("same").A32); print("BITS counts", cspec.C)
for t in texts: print("BITS text", repr(tok.decode(t, skip_special_tokens=True))[:110])
json.dump({"setting": "ordinary PyTorch" if plain else __import__("same").setting(), "what": what, "model": name, "ops": ops, "steps": steps, "texts": texts, "counts": cspec.C}, open(out, "w"))
