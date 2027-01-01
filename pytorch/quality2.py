"""Quality on a standard text, window by window. usage: quality2.py MODEL TEXT.txt FIRST LAST OUT.jsonl cuda|cpu VARIANT...      rule: notes/quality_rule.md
A variant: plain, or NAMES:ATTENTION with NAMES as in CSPEC_SAME ("" = linear layers only; "-" in front = linear layers left to PyTorch)."""
import json, os, sys, time, torch, cspec, same
from transformers import AutoModelForCausalLM, AutoTokenizer
name, text, first, last, out, dev = sys.argv[1:7]; first, last = int(first), int(last); L = 512; tok = AutoTokenizer.from_pretrained(name); ids = tok(open(text).read(), return_tensors="pt").input_ids[0]; W = [ids[i * L:(i + 1) * L][None].to(dev) for i in range(first, last)]; assert len(W[-1][0]) == L
load = lambda d: AutoModelForCausalLM.from_pretrained(name, dtype=d).to(dev).eval(); wait = lambda: torch.cuda.synchronize() if dev == "cuda" else None; F = open(out, "a"); chip = torch.cuda.get_device_name() if dev == "cuda" else next(l.split(":")[1].strip() for l in (open("/proc/cpuinfo") if __import__("os").path.exists("/proc/cpuinfo") else ["model name: " + __import__("subprocess").run(["sysctl", "-n", "machdep.cpu.brand_string"], capture_output=True, text=True).stdout.strip()]) if "model name" in l)
@torch.no_grad()
def run(m, x): return m(x, use_cache=False).logits[0].float()
def nll(l, x): return torch.nn.functional.cross_entropy(l[:-1].double(), x[0, 1:], reduction="none")
def put(v, i, l, ref, x, t): a, b = ref.double().log_softmax(-1), l.double().log_softmax(-1); F.write(json.dumps(dict(model=name, chip=chip, variant=v, window=i, n=L - 1, nll=float(nll(l, x).sum()), kl=float((a.exp() * (a - b)).sum(-1)[:-1].sum()), top=int((a.argmax(-1) == b.argmax(-1))[:-1].sum()), hit=int((b[:-1].argmax(-1) == x[0, 1:]).sum()), seconds=round(t, 3))) + "\n"); F.flush()
m = load(torch.float32); run(m, W[0]); R = []
for i, x in enumerate(W): wait(); t = time.time(); l = run(m, x); wait(); t = time.time() - t; put("fp32", first + i, l, l, x, t); R.append(l.cpu())
del m
for v in sys.argv[7:]:
    lib = []
    if v != "plain":
        names, att = v.split(":"); same.ATTENTION = att or "1"; own = not names.startswith("-"); names = names.lstrip("-")
        if own: l_ = torch.library.Library("aten", "IMPL"); [l_.impl("linear", cspec.linear, k) for k in ("CPU", "CUDA")]; lib.append(l_)
        if names: lib.append(same.install(names))
    m = load(torch.bfloat16); run(m, W[0]); same.DONE.clear()                                  # one round to warm up, not counted
    for i, x in enumerate(W): wait(); t = time.time(); l = run(m, x); wait(); t = time.time() - t; put(v, first + i, l, R[i].to(dev), x, t)
    print("Q2", name, dev, v, "windows", len(W), "own operations", dict(same.DONE), "left to PyTorch", dict(same.LEFT), flush=True); same.LEFT.clear(); [l._destroy() for l in lib]; del m
print("Q2_DONE", same.A32)
