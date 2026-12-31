"""The GPU's own time of every joined kernel inside a played token, for 2 to 8 places in one block (JOINED_ROWS), the norms inside the next kernel or by themselves (JOINED_NORM). usage: sweep.py MODEL
One recording for each setting; 6 plays read by the profiler, middle value; and one play alone without the profiler, middle of 40."""
import collections, statistics as st, sys, time, torch, cspec, same, replay, joined
from transformers import AutoModelForCausalLM, AutoTokenizer
from torch.profiler import profile, ProfilerActivity
name = sys.argv[1]; S = name[-4:]; lib = cspec.install(); same.ATTENTION = "2"; tok = AutoTokenizer.from_pretrained(name); m = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).cuda().eval(); wait = torch.cuda.synchronize
x = tok("The museum is closed on Mondays, but the garden stays open until sunset. A train leaves at 9:40 and arrives at 13:05; it stops for 12 minutes.", return_tensors="pt")["input_ids"].cuda(); base = dict(joined.T); K0 = joined.K; W0 = "#define WIDE %d\n" % joined.WIDE; import collections as _c; assert K0.count(W0) == 1; R = {}; H = set()
def measure(tag, T, wide):
    joined.T = T; joined.K = K0.replace(W0, "#define WIDE %d\n" % wide)
    if measure.wide != wide: joined._g = None; measure.wide = wide
    rec = replay.install(m, join=True, long=0); q = m.generate(x, attention_mask=torch.ones_like(x), max_new_tokens=8, do_sample=False, eos_token_id=None, pad_token_id=0, output_logits=True, return_dict_in_generate=True); H.add(hash(b"".join(z.cpu().float().numpy().tobytes() for z in q.logits))); r = next(iter(rec.values())); t = []
    c = same.ones("joined", torch.device("cuda", 0)); c.zero_(); r.g.replay(); wait(); left = c.tolist()
    for _ in range(40): wait(); a = time.perf_counter(); r.g.replay(); wait(); t.append(time.perf_counter() - a)
    with profile(activities=[ProfilerActivity.CUDA]) as p:
        for _ in range(6): r.g.replay(); wait()
    D = collections.defaultdict(list)
    for e in p.profiler.kineto_results.events():
        k = e.name().split("(")[0]
        if k.startswith("j_"): D[k].append(e.duration_ns() / 1000)
    # j_addlin comes in two sizes, by turns
    ev = sorted((e.start_ns(), e.duration_ns() / 1000) for e in p.profiler.kineto_results.events() if e.name().startswith("j_addlin")); D.pop("j_addlin", None); D["addlin"], D["down"] = [d for _, d in ev[::2]], [d for _, d in ev[1::2]]
    R[tag] = {k: st.median(v) for k, v in D.items()}; print(f"SWEEP {S} {tag}: one play alone {1000 * st.median(t):.2f} ms | in one token: left by fp32 {left[1]:,}, by fp64 too {left[0]:,}", flush=True); replay.remove(m)
measure.wide = joined.WIDE
with torch.no_grad():
    for norm in (1, 0):
        for rows in (2, 4, 8): joined.ROWS, joined.NORM_IN = rows, norm; measure(f"norm {'inside' if norm else 'by itself'}, {rows} places a block", base, joined.WIDE)
ks = sorted({k for r in R.values() for k in r}); print(f"SWEEP {S} us for one kernel | " + " | ".join(ks))
for t, r in R.items(): print(f"SWEEP {S} {t} | " + " | ".join(f"{r.get(k, 0):.1f}" for k in ks))
print(f"SWEEP {S} card {torch.cuda.get_device_name()} | the same scores with all {len(R)} settings: {'PASS' if len(H) == 1 else 'FAIL'}"); sys.exit(len(H) != 1)
