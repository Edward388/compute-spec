"""The printed fast kernel on the products of a real model: every product that the kernel by hand (s_one, rounding to bf16) computes is computed again by the printed kernel from the same numbers and compared bit for bit.
Counts and names (as a hash) the places where the printed kernel asks the exact function. usage: model_fast.py FOLDER UNIT_FOLDER MODEL TEXT.txt"""
import hashlib, os, sys
here, unit = [os.path.abspath(a) for a in sys.argv[1:3]]; sys.path[:0] = [unit, here]; name, text = sys.argv[3:5]; import torch, cspec, same, hipcuda as H
from transformers import AutoModelForCausalLM, AutoTokenizer
L = H.load(H.copies(open(f"{here}/fast.{H.ext}").read())); tok = AutoTokenizer.from_pretrained(name); m = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).cuda().eval()
g = tok.apply_chat_template([{"role": "user", "content": "Explain in two sentences why the sky is blue."}], add_generation_prompt=True, enable_thinking=False, return_tensors="pt", return_dict=True)["input_ids"].cuda(); ids = tok(open(text).read()[:200000], return_tensors="pt").input_ids[0]
LIBS = cspec.install(); same.ATTENTION = "2"; same.WAY.update(one=True); same.ONE_M = 1 << 30; first = same.run; S = {}
def new(): S.update(calls=0, places=0, different=0, asked=0, hash=hashlib.sha256())
def run(k, a, n, d):
    first(k, a, n, d)
    if k != "s_one" or a[0].value & 3: return
    x, w, o = a[1:4]; M, N, K = [v.value for v in a[6:9]]; B = n // 256 // (M * N); assert B * M * N * 256 == n and x.numel() == B * M * K and w.numel() == B * N * K and o.numel() == B * M * N
    X, W, O = [v.reshape(B, *s).view(torch.int16) for v, s in ((x, (M, K)), (w, (N, K)), (o, (M, N)))]
    for b in range(B):
        z = H.start(L["fast"], X[b], W[b], M, N, K); q = (H.start(L["mark"], X[b], W[b], M, N, K) == 0x7fff).flatten().nonzero().flatten().tolist()
        S["different"] += int((H.nan(z) != H.nan(O[b])).sum()); S["places"] += M * N; S["asked"] += len(q); S["hash"].update(f"{S['calls']} {b} {q};".encode())
    S["calls"] += 1
same.run = run; bad = 0
def say(what):
    global bad
    p = S["places"]; bad += S["different"] > 0 or p == 0; print(f"MODEL {name} | {what} | products {S['calls']:,}, places compared {p:,}, different {S['different']} | asked the exact function {S['asked']:,} ({100 * S['asked'] / max(p, 1):.5f} %) | their places sha256 {S['hash'].hexdigest()}", flush=True); new()
print("MODEL CARD", torch.cuda.get_device_name(0), "| torch", torch.__version__, "|", same.setting(), flush=True)
with torch.no_grad():
    new(); o = m(g, use_cache=True); p, t = o.past_key_values, o.logits[:, -1:].argmax(-1); say("prompt")
    for _ in range(8): t = m(t, past_key_values=p, use_cache=True).logits[:, -1:].argmax(-1)
    say("8 new tokens, one at a time"); m(ids[:512][None].cuda(), use_cache=False); say("1 text of 512 tokens")
print("MODEL DONE" if not bad else "MODEL FAILED"); sys.exit(bad > 0)
