"""One model: ordinary PyTorch, the old way and the new kernel by turns, in ONE process on one GPU. usage: speed_new.py MODEL TEXT.txt ROUNDS SEED
new tokens: 32, one at a time. long text: 8 passes over 512 tokens. old way: fp64 matrix product, list of undecided outputs (what the AMD kit uses). new kernel: up to 16 rows (single tokens) everything in one kernel, longer inputs the old way.
new kernel for all: also the long texts. Attention versions 1 and 2. The first pass of everything is thrown away; in it the kernel counts its outputs."""
import collections, hashlib, os, random, re, statistics as st, subprocess, sys, time, torch, cspec, same
from transformers import AutoModelForCausalLM, AutoTokenizer
name, text, rounds, seed = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]); wait = torch.cuda.synchronize; S = re.search(r'Qwen3-([\d.]+B)', name)[1]
tok = AutoTokenizer.from_pretrained(name); g = tok.apply_chat_template([{"role": "user", "content": "Explain in two sentences why the sky is blue."}], add_generation_prompt=True, enable_thinking=False, return_tensors="pt", return_dict=True)["input_ids"].cuda()
ids = tok(open(text).read()[:200000], return_tensors="pt").input_ids[0]; X = [ids[i * 512:(i + 1) * 512][None].cuda() for i in range(8)]; m = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).cuda().eval()
WAYS = [("ordinary", "-")] + [(w, a) for a in "12" for w in ("old way", "new kernel", "new kernel for all")]; libs = []; FIRST = {}; R, H = collections.defaultdict(list), collections.defaultdict(set); ok = True
def switch(w, a):
    while libs: libs.pop()._destroy()
    if w == "ordinary": return
    libs.extend(cspec.install()); same.ATTENTION = a; same.WAY.update(one=w != "old way", keep=False); same.ONE_M = 1 << 30 if w == "new kernel for all" else None
@torch.no_grad()
def tokens(): wait(); t = time.perf_counter(); q = m.generate(g, attention_mask=torch.ones_like(g), max_new_tokens=32, do_sample=False, eos_token_id=-1); wait(); return time.perf_counter() - t, q[0, g.shape[1]:].tolist()
@torch.no_grad()
def long(each=lambda: None):      # each: after every text, for the counts
    wait(); t = time.perf_counter(); o = [(m(x, use_cache=False).logits, each())[0] for x in X]; wait(); t = time.perf_counter() - t; h = hashlib.sha256()
    for z in o: h.update(z.cpu().view(torch.int16).numpy().tobytes())
    return t, h.hexdigest()[:16]
def smi():      # text only, never part of a figure
    r = lambda *q: subprocess.run(q, capture_output=True, text=True).stdout.strip(); l = f"load of the machine {os.getloadavg()[0]:.0f} on {os.cpu_count()} cores"
    if torch.version.hip: return " | ".join(x.split(":", 1)[-1].strip() for x in r("rocm-smi", "--showclocks", "--showtemp", "--showpower").splitlines() if x.startswith("GPU[0]") and any(k in x for k in ("junction", "sclk", "Power (W)"))) + ", " + l
    return f"clock {r('nvidia-smi', '--query-gpu=clocks.sm', '--format=csv,noheader')}, programs on this GPU {len(r('nvidia-smi', '--query-compute-apps=pid', '--format=csv,noheader').split())} (ours is 1), {l}"
print("SPEED", S, torch.cuda.get_device_name(), "|", same.setting(), "|", smi())
for w, a in WAYS:      # thrown away; counts
    switch(w, a); same.COUNT_ONE = w != "ordinary"; c = []
    # the counter on the GPU has 32 bits and eight texts are more outputs than that: read after every text
    for f in (tokens, lambda: long(same.settle)): same.settle(); same.WAYS.clear(); f(); same.settle(); c.append((same.WAYS["one kernel"], same.WAYS["long way"]))
    same.COUNT_ONE = False; (n1, o1), (n2, o2) = c; good = {"ordinary": n1 + o1 + n2 + o2 == 0, "old way": n1 + n2 == 0 and o1 > 0 and o2 > 0, "new kernel": n1 > 0 and n2 == 0 and o2 > 0, "new kernel for all": n1 > 0 and n2 > 0 and o1 + o2 == 0}[w] and (w == "ordinary" or (n1 + o1, n2 + o2) == FIRST.setdefault(0, (n1 + o1, n2 + o2))); ok &= good      # and every way the same number in all
    print(f"SPEED {S} v{a} {w}: 32 tokens: outputs by the new kernel {n1:,}, the old way {o1:,} | long texts: new {n2:,}, old {o2:,} | {'PASS' if good else 'FAIL'}", flush=True)
r = random.Random(seed)
for q in range(rounds):
    r.shuffle(WAYS)
    for w, a in WAYS:
        switch(w, a); ours = lambda: cspec.C["calls"] + sum(same.DONE.values()); b = ours()
        for k, f in (("new tokens", tokens), ("long text", long)): t, h = f(); assert (ours() > b) == (w != "ordinary"), "wrong path"; R[k, a, w].append(t); H[k, "-" if w == "ordinary" else a, w == "ordinary"].add(str(h))
    print("SPEED round", q, "|", smi(), flush=True)
for k in ("new tokens", "long text"):
    o = st.median(R[k, "-", "ordinary"]); print(f"SPEED {S} {k}, ordinary: {o:.4f} s ({min(R[k, '-', 'ordinary']):.4f} to {max(R[k, '-', 'ordinary']):.4f})" + (f", {32 / o:.1f} tokens per second" if k == "new tokens" else ""))
    for a in "12":
        for w in ("old way", "new kernel", "new kernel for all"): x = R[k, a, w]; print(f"SPEED {S} {k}, v{a}, {w}: {100 * o / st.median(x):.1f} % of ordinary | {st.median(x):.4f} s ({min(x):.4f} to {max(x):.4f})")
same_bits = all(len(h) == 1 for h in H.values()); there = all(len(x) == rounds for x in R.values()) and len(R) == 14; print(f"SPEED {S} old way and new kernel the same tokens and the same bits in every pass: {'PASS' if same_bits else 'FAIL'} | all passes there: {'PASS' if there else 'FAIL'}"); sys.exit(not (ok and same_bits and there))
