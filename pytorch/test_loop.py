"""Does the recorded loop of generate() give what generate() of transformers gives? usage: test_loop.py MODEL [ordinary]
Tokens, all scores, the whole cache, what the program gets to see, across the lengths 64, 128, 256; ends by length and by the end token (the step played ahead is thrown away); two talks by turns; a second generate; what the loop does not know has to go the old way; a spoilt loop has to be noticed."""
import sys, torch, cspec, same, replay
from transformers import AutoModelForCausalLM, AutoTokenizer
from transformers.cache_utils import DynamicCache
name = sys.argv[1]; plain = "ordinary" in sys.argv; bad = []
if not plain: lib = cspec.install(); same.ATTENTION = "2"
def say(what, n, d, differ=False): ok = n > 0 and (d > 0 if differ else d == 0); print(f"LOOP {what}: compared {n:,} different {d:,} | {'PASS' if ok else 'FAIL'}{' (has to differ)' if differ else ''}", flush=True); ok or bad.append(what)
diff = lambda a, b: int((a.view(torch.int32) != b.view(torch.int32)).sum()) if a.shape == b.shape else max(1, a.numel())
class See:
    def __init__(s): s.v, s.done = [], 0
    def put(s, v): s.v.append(v.flatten().tolist())
    def end(s): s.done += 1
tok = AutoTokenizer.from_pretrained(name); m = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).cuda().eval()
ids = lambda p: tok.apply_chat_template([{"role": "user", "content": p}], add_generation_prompt=True, enable_thinking=False, return_tensors="pt", return_dict=True)["input_ids"].cuda()
def gen(x, N, eos=None, cache=None, **k):
    s = See(); c = cache or DynamicCache(config=m.config); q = m.generate(x, attention_mask=torch.ones_like(x), max_new_tokens=N, do_sample=k.pop("do_sample", False), eos_token_id=eos, pad_token_id=0, streamer=s, past_key_values=c, output_logits=True, return_dict_in_generate=True, **k); return q.sequences[0].tolist(), torch.stack(q.logits), torch.cat([t.float().flatten() for l in c.layers for t in (l.keys, l.values)]), s, c
def same_as(what, a, b): say(what + ", tokens", len(a[0]), sum(p != q for p, q in zip(a[0], b[0])) + abs(len(a[0]) - len(b[0]))); say(what + ", scores", a[1].numel(), diff(a[1], b[1])); say(what + ", cache", a[2].numel(), diff(a[2], b[2])); say(what + ", streamer", len(a[3].v), int(a[3].v != b[3].v or a[3].done != b[3].done))
with torch.no_grad():
    # ordinary PyTorch gives other bits as soon as its cache has a fixed length (first run, December 31, 2026, 10:43: 32,923,045 of 36,464,640 scores), so what the loop does has to be compared with ordinary PyTorch that is recorded and played without the loop. Ours is compared with generate() untouched
    if plain: replay.install(m)
    A, B = ids("Why is the sky blue?"), ids("Name three metals."); a = gen(A, 240); n = A.shape[1]; new = a[0][n:]; ends = []
    for k in (1, 2, 3, 40, 41, 150):      # an end token that comes for the first time at about this place, so the text ends there
        j = next((j for j in range(k, 240) if new[j] not in new[:j]), None)
        if j is not None and j not in ends: ends.append(j)
    old = {("eos", j): gen(A, 240, new[j]) for j in ends}; old.update({("len", N): gen(A, N) for N in (1, 2, 3, 64 - n, 65 - n, 66 - n)}); b = gen(B, 100); sampled = (torch.manual_seed(3), gen(A, 20, do_sample=True))[1]
    replay.install(m, loop=True); L = lambda: replay.SAID.get("loops", 0); same_as("240 tokens", a, gen(A, 240)); runs = 1
    for (k, v), o in old.items(): same_as(f"end by {'the end token at' if k == 'eos' else 'length'} {v}", o, gen(A, v, None) if k == "len" else gen(A, 240, new[v])); runs += 1
    say("runs that went through the loop", runs, runs - L()); say("steps thrown away at an end token", len(ends), 0 if replay.SAID.get("thrown_away", 0) >= len(ends) - 1 else 1)
    a2 = gen(A, 240); keep = a2[2].clone(); b2 = gen(B, 100); same_as("another talk after it", b, b2); say("the first cache afterwards", keep.numel(), diff(keep, torch.cat([t.float().flatten() for l in a2[4].layers for t in (l.keys, l.values)])))
    q = L(); torch.manual_seed(3); same_as("sampling (the old way)", sampled, gen(A, 20, do_sample=True)); say("sampling did not use the loop", 1, L() - q)
    r = m.__dict__["_turn"].records; k = min(r); t = r[k].tok; one = r[k].g.replay
    def wrong(): one(); r[k].at.add_(1)      # spoilt: the position is one too far after every play
    r[k].g.replay = wrong; w = gen(A, 20); say("spoilt: position one too far", w[1].numel(), diff(a[1][:20], w[1]), True)      # 20: twice as far is still inside the 64 places, otherwise the card stops with an error
    print("LOOP", replay.SAID)
    if not plain: same.settle(); bad += ["not joined"] * (replay.SAID.get("joined", 0) != replay.SAID["recorded"])
print("LOOP ALL PASSED" if not bad else f"LOOP FAILED: {bad}"); sys.exit(bool(bad))
