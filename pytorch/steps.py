"""What does each change bring for ONE new token? usage: steps.py MODEL ROUNDS SEED
Ordinary PyTorch, the single kernel without the changes (as in commit ab35104), that with ONE change each, all changes, and all changes but one each. One process, one GPU, by turns, 32 tokens each time, attention version 2.
Every way has to say the same tokens and give the same scores (bits)."""
import collections, hashlib, random, statistics as st, sys, time, torch, cspec, same
from transformers import AutoModelForCausalLM, AutoTokenizer
name, rounds, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); wait = torch.cuda.synchronize; S = name[-4:]; libs = []
tok = AutoTokenizer.from_pretrained(name); g = tok.apply_chat_template([{"role": "user", "content": "Explain in two sentences why the sky is blue."}], add_generation_prompt=True, enable_thinking=False, return_tensors="pt", return_dict=True)["input_ids"].cuda()
m = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).cuda().eval()
NEW = dict(zeros="no unused zero tensor", table="tables by one kernel", kept="launch arguments kept", short="linear layers straight to the kernel", size="kernel chosen by size", mean="mean by 256 threads")
WAYS = [("ordinary", None), ("none of the changes", set())] + [("only: " + t, {k}) for k, t in NEW.items()] + [("all changes", set(NEW))] + [("all but: " + t, set(NEW) - {k}) for k, t in NEW.items()]
def switch(on):
    while libs: libs.pop()._destroy()
    if on is None: return
    libs.extend(cspec.install()); same.ATTENTION = "2"; same.WAY.update(one=True, keep=False, **{k: k in on for k in ("zeros", "table", "short", "mean")}); cspec.KEPT = "kept" in on; same.ONE_M = None if "size" in on else 16
@torch.no_grad()
def go(scores=False):
    wait(); t = time.perf_counter(); q = m.generate(g, attention_mask=torch.ones_like(g), max_new_tokens=32, do_sample=False, eos_token_id=-1, output_logits=scores, return_dict_in_generate=scores); wait(); t = time.perf_counter() - t
    return t, hashlib.sha256(b"".join(z.cpu().float().numpy().tobytes() for z in q.logits)).hexdigest()[:16] if scores else str(hash(tuple((q)[0].tolist())))
print("STEPS", S, torch.cuda.get_device_name(), "|", same.setting()); H, B = collections.defaultdict(set), {}; R = collections.defaultdict(list); order = [n for n, _ in WAYS]
for n, on in WAYS: switch(on); go(); B[n] = go(True)[1]      # warm; the scores of every step
r = random.Random(seed)
for q in range(rounds):
    r.shuffle(WAYS)
    for n, on in WAYS: switch(on); b = cspec.C["calls"]; t, h = go(); assert (cspec.C["calls"] > b) == (on is not None), "wrong path"; R[n].append(t); H[on is None].add(h)
o = st.median(R["ordinary"])
for n in order: x = R[n]; print(f"STEPS {S} {n}: {100 * o / st.median(x):.1f} % of ordinary | {1000 * st.median(x) / 32:.2f} ms for a token ({1000 * min(x) / 32:.2f} to {1000 * max(x) / 32:.2f})")
ok = len({v for k, v in B.items() if k != "ordinary"}) == 1 and len(H[False]) == 1 and all(len(x) == rounds for x in R.values()) and len(R) == 3 + 2 * len(NEW)
print(f"STEPS {S} the same tokens and the same scores in all {len(R) - 1} ways: {'PASS' if ok else 'FAIL'}"); sys.exit(not ok)
