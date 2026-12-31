"""Does recording and playing (replay.py) change a bit? usage: test_replay.py MODEL
1. attention alone: a cache with 0 to 300 unused, masked places after the used ones, beside the attention without them; numbers with -0, subnormal ones, sums that cancel. 2. 240 new tokens, across the lengths 64, 128 and 256: all scores and the whole cache. 3. two conversations by turns. 4. a spoilt mask (one unused place not masked) and an unused place holding infinity have to be noticed."""
import copy, hashlib, sys, torch, cspec, same, replay
from transformers import AutoModelForCausalLM, AutoTokenizer
from transformers.cache_utils import DynamicCache
lib = cspec.install(); same.ATTENTION = "2"; bad = []; name = sys.argv[1]; G = torch.Generator("cuda").manual_seed(7)
def say(what, n, d, want=0): ok = n > 0 and ((d == 0) if want == 0 else d > 0); print(f"REPLAY {what}: compared {n:,} different {d:,} | {'PASS' if ok else 'FAIL'}{'' if want == 0 else ' (has to differ)'}", flush=True); ok or bad.append(what)
bits = lambda t: t.contiguous().view(torch.int16 if t.element_size() == 2 else torch.int32)
diff = lambda a, b: int((bits(a) != bits(b)).sum())
def rnd(*s, kind):
    x = torch.randn(*s, device="cuda", generator=G)
    if kind == 1: x = torch.where(torch.rand(s, device="cuda", generator=G) < .5, torch.zeros_like(x), x); x = torch.where(torch.rand(s, device="cuda", generator=G) < .3, -torch.zeros_like(x), x)
    if kind == 2: x = x * 2.0 ** torch.randint(-133, -100, s, device="cuda", generator=G)
    if kind == 3: x[..., 1::2] = -x[..., ::2]
    if kind == 4: x = -torch.zeros_like(x)
    return x.to(torch.bfloat16)
F = torch.nn.functional.scaled_dot_product_attention
with torch.no_grad():
    n = d = s1 = s2 = 0
    for kind in range(5):
        for used in (1, 2, 17, 63, 64, 100):
            q, k, v = rnd(1, 16, 1, 128, kind=0 if kind == 4 else kind), rnd(1, 16, used, 128, kind=0 if kind == 4 else kind), rnd(1, 16, used, 128, kind=kind); a = F(q, k, v)
            for more in (0, 1, 7, 64, 300):
                z = lambda t: torch.cat([t, torch.zeros(1, 16, more, 128, dtype=t.dtype, device="cuda")], 2); m = torch.zeros(1, 1, 1, used + more, dtype=torch.bool, device="cuda"); m[..., :used] = True
                b = F(q, z(k), z(v), attn_mask=m); n += b.numel(); d += diff(a, b)
                if more and kind == 0:
                    w = m.clone(); w[..., used] = True; s1 += diff(a, F(q, z(k), z(v), attn_mask=w)); y = z(v); y[:, :, used] = float("inf"); s2 += diff(a, F(q, z(k), y, attn_mask=m))
    say("attention with unused masked places", n, d); say("spoilt: one unused place not masked", n, s1, 1); say("spoilt: an unused place holds infinity", n, s2, 1)
    tok = AutoTokenizer.from_pretrained(name); m = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).cuda().eval()
    ids = lambda p: tok.apply_chat_template([{"role": "user", "content": p}], add_generation_prompt=True, enable_thinking=False, return_tensors="pt", return_dict=True)["input_ids"].cuda()
    def talk(x, N):
        c = DynamicCache(config=m.config); o = m(input_ids=x, past_key_values=c, use_cache=True, logits_to_keep=1).logits; L = [o[0, -1].clone()]
        while len(L) < N: L.append(m(input_ids=L[-1].argmax()[None, None], past_key_values=c, use_cache=True).logits[0, -1].clone())
        return torch.stack(L), c
    whole = lambda c: torch.cat([t.flatten() for l in c.layers for t in (l.keys, l.values)])
    A, B = ids("Why is the sky blue?"), ids("Name three metals."); N = 240; a, ca = talk(A, N); b, cb = talk(B, 60); ha, hb = whole(ca).clone(), whole(cb).clone()
    replay.install(m); a2, ca2 = talk(A, N); say(f"{N} new tokens, scores", a.numel(), diff(a, a2)); say("the whole cache afterwards", ha.numel(), diff(ha, whole(ca2)) if ha.shape == whole(ca2).shape else 1)
    c1, c2 = [DynamicCache(config=m.config) for _ in "ab"]; x1, x2 = [m(input_ids=x, past_key_values=c, use_cache=True, logits_to_keep=1).logits[0, -1].clone() for x, c in ((A, c1), (B, c2))]; L1, L2 = [x1], [x2]
    for i in range(59):
        for L, c in ((L1, c1), (L2, c2)): L.append(m(input_ids=L[-1].argmax()[None, None], past_key_values=c, use_cache=True).logits[0, -1].clone())
    say("two conversations by turns, scores", 2 * b.numel(), diff(torch.stack(L1), a[:60]) + diff(torch.stack(L2), b)); say("the cache of the second one", hb.numel(), diff(hb, whole(c2)))
    print("REPLAY", replay.SAID); same.settle()
    if replay.SAID.get("joined", 0) != replay.SAID["recorded"]: bad.append("not joined")
    if replay.SAID["played"] != N - 1 + 118 or replay.SAID["moved_out"] < 100: bad.append("counts")
print("REPLAY ALL PASSED" if not bad else f"REPLAY FAILED: {bad}"); sys.exit(bool(bad))
