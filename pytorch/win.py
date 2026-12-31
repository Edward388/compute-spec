"""One new token at a time beside ordinary PyTorch: notes/win_rule.md. usage: win.py MODEL ROUNDS SEED [compile]
By turns in one process on one card, the order mixed anew each round; time from the moment the CPU has the first new token to the moment it has the last one, taken by a streamer. Per cent = time of ordinary PyTorch / time of the way, middle values."""
import threading, collections, hashlib, random, statistics as st, sys, time, torch, cspec, same, replay
from transformers import AutoModelForCausalLM, AutoTokenizer, CompileConfig
name, rounds, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); N = 100; wait = torch.cuda.synchronize; S = name[-4:]; libs = []; out = None
tok = AutoTokenizer.from_pretrained(name); g = tok.apply_chat_template([{"role": "user", "content": "Explain in two sentences why the sky is blue."}], add_generation_prompt=True, enable_thinking=False, return_tensors="pt", return_dict=True)["input_ids"].cuda()
m = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).cuda().eval(); T = []
WAYS = [("ordinary PyTorch", 0, 0, {}), ("ordinary PyTorch, recorded and played", 0, 1, {}), ("ours, before", 1, 0, {}), ("ours, recorded and played", 1, 1, {}), ("ours, joined, recorded and played", 1, 2, {})]
WAYS.append(("ordinary PyTorch, cache of fixed length", 0, 0, dict(cache_implementation="static", disable_compile=True)))
if "compile" in sys.argv: WAYS += [("ordinary PyTorch, torch.compile alone (cache of fixed length)", 0, 0, dict(cache_implementation="static", compile_config=CompileConfig(mode="default"))), ("ordinary PyTorch, torch.compile as transformers does it (reduce-overhead: with CUDA graphs)", 0, 0, dict(cache_implementation="static", compile_config=CompileConfig(mode="reduce-overhead"))), ("ordinary PyTorch, torch.compile, recorded and played", 0, 3, {})]
LOOP = " + next token chosen in the recording"      # play 4: ordinary, 5: ordinary with torch.compile, 6: ours joined
WAYS += [("ours, joined, recorded and played" + LOOP, 1, 6, {}), ("ordinary PyTorch, recorded and played" + LOOP, 0, 4, {})]
if "compile" in sys.argv: WAYS.append(("ordinary PyTorch, torch.compile, recorded and played" + LOOP, 0, 5, {}))
def switch(ours, play):
    while libs: libs.pop()._destroy()
    replay.remove(m)
    if ours: q = cspec.install(); libs.extend(q if isinstance(q, tuple) else (q,)); same.ATTENTION = "2"
    if play:
        k = (ours, play); r = replay.install(m, join=play in (2, 6), comp=play in (3, 5), loop=play in (4, 5, 6), long=0)
        if k in KEEP: r.update(KEEP[k])
        KEEP[k] = r
KEEP = {}
class Clock:      # a streamer of transformers: generate hands it every new token as soon as the CPU has it. The first call is the prompt, the second the first new token
    def put(s, v): T.append(time.perf_counter())
    def end(s): pass
@torch.no_grad()
def go(kw, scores=False):
    T.clear(); q = m.generate(g, attention_mask=torch.ones_like(g), max_new_tokens=N, do_sample=False, eos_token_id=-1, pad_token_id=0, streamer=Clock(), output_logits=scores, return_dict_in_generate=scores, **kw); wait(); assert len(T) == N + 1; t = (T[-1] - T[1]) / (N - 1)
    return t, (hashlib.sha256(b"".join(z.cpu().float().numpy().tobytes() for z in q.logits)).hexdigest()[:16] if scores else str(q[0].tolist()))
if "close" in sys.argv: NEAR = ("ordinary PyTorch", "ordinary PyTorch, torch.compile, recorded and played", "ours, joined, recorded and played"); WAYS = [w for w in WAYS if w[0].replace(LOOP, "") in NEAR]; print(f"WIN {S} only the ways that were near the front on the same kind of card before: {[w[0] for w in WAYS]}")
print("WIN", S, "| card", torch.cuda.get_device_name(), "| torch", torch.__version__, "|", same.setting()); B = {}; R = collections.defaultdict(list); H = collections.defaultdict(set); order = [w[0] for w in WAYS]
for n, o, p, kw in WAYS: switch(o, p); a = time.perf_counter(); go(kw); B[n] = go(kw, True)[1]; print(f"WIN {S} warm: {n}: {time.perf_counter() - a:.1f} s for two runs, recordings and compiling included", flush=True)
r = random.Random(seed); X = collections.defaultdict(list)
import nvidia_smi_lite as smi
for q in range(rounds):
    r.shuffle(WAYS)
    for n, o, p, kw in WAYS:
        switch(o, p); b, c = cspec.C["calls"], replay.SAID["played"]; smi.start(); t, h = go(kw); X[n].append(smi.stop()); R[n].append(t); H[n].add(h); played = replay.SAID["played"] - c
        assert played == (N - 1 if p else 0), f"{n}: played {played}"; assert (cspec.C["calls"] > b) == bool(o), "wrong path"
o = st.median(R["ordinary PyTorch"])
for n in order: x = R[n]; print(f"WIN {S} {n}: {100 * o / st.median(x):.1f} % of ordinary | {1000 * st.median(x):.2f} ms for a token ({1000 * min(x):.2f} to {1000 * max(x):.2f}), {len(x)} times | clock {st.median(a for a, _ in X[n]):.0f} MHz, power {st.median(b for _, b in X[n]):.0f} W | scores {B[n]}")
f = min((n for n in order if n.startswith("ordinary")), key=lambda n: st.median(R[n]))
best = min((n for n in order if n.startswith("ours")), key=lambda n: st.median(R[n])); print(f"WIN {S} fastest ordinary way: {f} | {best}: {100 * st.median(R[f]) / st.median(R[best]):.1f} % of it")
assert replay.SAID.get("loops", 0) > 0, "the recorded loop was not used"
a, b = sorted(R[f]), sorted(R[best]); quart = lambda v: st.quantiles(v, n=4, method="inclusive"); (a1, am, a3), (b1, bm, b3) = quart(a), quart(b); swing = max(a3 - a1, b3 - b1); gap = am - bm
print(f"WIN {S} verdict by the rule written before: fastest ordinary {1000 * am:.3f} ms, middle half {1000 * a1:.3f} to {1000 * a3:.3f}; ours {1000 * bm:.3f} ms, middle half {1000 * b1:.3f} to {1000 * b3:.3f} | gap {1000 * gap:.3f} ms, swing {1000 * swing:.3f} ms, {len(b)} times each | ours quicker in {sum(y < x for x, y in zip(R[f], R[best]))} of {len(b)} rounds | {'TIE' if abs(gap) <= swing else 'WON' if gap > 0 else 'LOST'}")
for n in (f, best): print(f"WIN {S} every round, ms: {n}: " + " ".join(f"{1000 * v:.3f}" for v in R[n]))
for n in (f, best): print(f"WIN {S} clock of every round, MHz: {n}: " + " ".join(f"{a:.0f}" for a, _ in X[n]))
us = [n for n in order if n.startswith("ours")]; ok = len({B[n] for n in us}) == 1 and len(set.union(*[H[n] for n in us])) == 1 and replay.SAID.get("joined", 0) > 0
print(f"WIN {S} ours, all ways: the same scores of all {N} steps and the same tokens: {'PASS' if ok else 'FAIL'} | {replay.SAID}"); sys.exit(not ok)
