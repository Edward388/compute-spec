"""Long texts beside ordinary PyTorch, by turns in one process: 8 passes over 512 tokens each. usage: long_now.py MODEL TEXT.txt ROUNDS SEED      Per cent = time of ordinary PyTorch / ours, middle values."""
import collections, hashlib, random, statistics as st, sys, time, torch, cspec, same
from transformers import AutoModelForCausalLM, AutoTokenizer
name, text, rounds, seed = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]); wait = torch.cuda.synchronize; S = name[-4:]; same.ATTENTION = "2"; libs = []
tok = AutoTokenizer.from_pretrained(name); m = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).cuda().eval(); ids = tok(open(text).read(), return_tensors="pt").input_ids[0]; assert len(ids) >= 4096; X = [ids[i * 512:(i + 1) * 512][None].cuda() for i in range(8)]
def switch(ours):
    while libs: libs.pop()._destroy()
    if ours: q = cspec.install(); libs.extend(q if isinstance(q, tuple) else (q,))
@torch.no_grad()
def go(): wait(); a = time.perf_counter(); o = [m(input_ids=x, use_cache=False, logits_to_keep=1).logits for x in X]; wait(); return time.perf_counter() - a, hashlib.sha256(b"".join(t.float().cpu().numpy().tobytes() for t in o)).hexdigest()[:16]
R, H = collections.defaultdict(list), collections.defaultdict(set); r = random.Random(seed); W = [False, True]
for w in W: switch(w); go()
for _ in range(rounds):
    r.shuffle(W)
    for w in W: switch(w); b = cspec.C["calls"]; t, h = go(); assert (cspec.C["calls"] > b) == w; R[w].append(1000 * t); H[w].add(h)
f = lambda v: f"{st.median(v):.0f} ms ({min(v):.0f} to {max(v):.0f}), {len(v)} times"; print(f"LONG {S} | {torch.cuda.get_device_name()} | 8 texts of 512 tokens | ordinary PyTorch {f(R[False])} | ours {f(R[True])} | {100 * st.median(R[False]) / st.median(R[True]):.1f} % of ordinary | scores every time the same: ours {len(H[True]) == 1}"); sys.exit(len(H[True]) != 1)
