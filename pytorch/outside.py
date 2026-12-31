"""One token outside of the GPU's work: what is it, and is it the same for ordinary PyTorch played as for ours? usage: outside.py MODEL ordinary|ours|joined
All three go through the same replay.forward and the same generate of transformers. Wall time by leaving parts out, one after the other, 5 rounds by turns, middle values; and marks inside generate."""
import random, statistics as st, sys, time, torch, cspec, same, replay
from transformers import AutoModelForCausalLM, AutoTokenizer
from transformers.cache_utils import DynamicCache
name, who = sys.argv[1:3]; S = f"{name[-4:]} {who}"; pc = time.perf_counter; wait = torch.cuda.synchronize
if who != "ordinary": lib = cspec.install(); same.ATTENTION = "2"
tok = AutoTokenizer.from_pretrained(name); m = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).cuda().eval(); x = tok("Explain in two sentences why the sky is blue, please, and be kind to the reader.", return_tensors="pt")["input_ids"].cuda(); N = 64; mark = {"in": [], "out": []}
class Clock:
    def __call__(s, ids, scores, **k):
        if s.t is None: wait(); s.t = pc()
        return torch.zeros(1, dtype=torch.bool, device=ids.device)
with torch.no_grad():
    rec = replay.install(m, join=who == "joined", long=0); f = m.forward
    def full(marks=False):
        c = Clock(); c.t = None
        if marks:
            def g(*a, **k): mark["in"].append(pc()); o = f(*a, **k); mark["out"].append(pc()); return o
            import functools; m.forward = functools.wraps(f)(g)
        m.generate(x, attention_mask=torch.ones_like(x), max_new_tokens=N, do_sample=False, eos_token_id=None, pad_token_id=0, stopping_criteria=[c]); wait(); t = (pc() - c.t) / (N - 1); m.forward = f; return t
    def start(): c = DynamicCache(config=m.config); o = m(input_ids=x, past_key_values=c, use_cache=True, logits_to_keep=1).logits; return c, o[0, -1].argmax()[None, None]
    def loop(read):      # the smallest loop around the same forward: pick the token on the GPU; read: bring it to the CPU each time, as a program that looks for the end has to
        c, t = start(); wait(); a = pc()
        for _ in range(N - 1):
            t = m(input_ids=t, past_key_values=c, use_cache=True).logits[0, -1].argmax()[None, None]
            if read: t.item()
        wait(); return (pc() - a) / (N - 1)
    def nothing():      # forward without picking
        c, t = start(); wait(); a = pc()
        for _ in range(N - 1): m(input_ids=t, past_key_values=c, use_cache=True)
        wait(); return (pc() - a) / (N - 1)
    full(); full(); r = rec[128]
    def alone(): wait(); a = pc(); [r.g.replay() for _ in range(1)]; wait(); return pc() - a
    def cpu_only():      # the CPU's own time in forward, the GPU not waited for
        c, t = start(); wait(); L = []
        for _ in range(40): a = pc(); m(input_ids=t, past_key_values=c, use_cache=True); L.append(pc() - a); wait()
        return st.median(L)
    W = {"the recorded work alone": lambda: st.median(alone() for _ in range(30)), "+ inputs exchanged, scores copied": nothing, "+ next token picked on the GPU": lambda: loop(False), "+ that number read by the CPU": lambda: loop(True), "generate of transformers, everything": full, "(CPU's own time in forward, partly while the GPU works)": cpu_only}; R = {k: [] for k in W}; o = random.Random(3)
    for _ in range(5):
        for k in o.sample(list(W), len(W)): R[k].append(1000 * W[k]())
    last = 0; print(f"OUTSIDE {S} | {torch.cuda.get_device_name()}")
    for k, v in R.items(): v = st.median(v); print(f"OUTSIDE {S}: {v:6.2f} ms ({'+' if v >= last else ''}{v - last:.2f}) | {k}"); last = v
    mark["in"].clear(); mark["out"].clear(); full(True); a, b = mark["in"][2:], mark["out"][2:]; print(f"OUTSIDE {S}: in generate: from the end of forward to the next forward {1000 * st.median(q - p for p, q in zip(b, a[1:])):.2f} ms (its Python, and the waiting for the GPU at the question 'finished?'), in forward {1000 * st.median(q - p for p, q in zip(a, b)):.2f} ms")
