"""Applies notes/quality_rule.md to the records of quality2.py. usage: quality_eval.py DIR [bits=same|different]      every line must hold windows 0..199 once, 511 predictions each"""
import collections, glob, json, math, sys
D = sys.argv[1]; bits = "bits=same" in sys.argv; T = 2.093; NAME = {"plain": "ordinary PyTorch", "all:1": "v1 (published)", "all:2": "v2", "all:3": "v3", ":1": "only linear layers", "-pow:1": "only pow", "-cos,sin:1": "only cos, sin", "-rsqrt:1": "only rsqrt", "-mean:1": "only mean", "-silu:1": "only silu", "-attention:1": "only attention 1", "-attention:2": "only attention 2", "-attention:3": "only attention 3"}
ok = True; S = {}
for tag in ("q06", "q17"):
    r = collections.defaultdict(dict)
    for f in sorted(glob.glob(f"{D}/{tag}_*.jsonl")):
        for l in open(f): q = json.loads(l); k = ("cpu" if "_cpu_" in f else "gpu", q["variant"]); assert q["window"] not in r[k], (f, k); r[k][q["window"]] = q
    want = [("gpu", v) for v in ["fp32", *NAME]] + [("cpu", "fp32"), ("cpu", "plain")]; miss = [(k, len(r[k])) for k in want if sorted(r[k]) != list(range(200)) or any(q["n"] != 511 for q in r[k].values())]
    if miss: ok = False; print(tag, "not complete:", miss); continue
    base = r["gpu", "plain"]
    def diff(a, b):      # mean over 20 bundles of 10 windows, half of the 95 % interval; per token
        d = [sum(a[w]["nll"] - b[w]["nll"] for w in range(i, i + 10)) / 5110 for i in range(0, 200, 10)]; m = sum(d) / 20; return m, T * math.sqrt(sum((x - m) ** 2 for x in d) / 19 / 20)
    m, h = diff(r["cpu", "plain"], base); U = max(abs(m - h), abs(m + h)); s = lambda k, c: sum(q[c] for q in r[k].values()); print(f"\n{tag}: 200 windows, 102,200 predictions, {len(want)} lines complete | U = {U:.5f}")
    print(f"  {'line':24}{'NLL':>9}{'D':>10}{'95% interval':>22}{'KL from fp32':>14}{'same next':>11}{'seconds':>9}")
    for k in want:
        m, h = diff(r[k], base); n = ("Xeon: " if k[0] == "cpu" else "") + NAME.get(k[1], k[1]); w = "" if k in (("gpu", "plain"), ("gpu", "fp32"), ("cpu", "fp32")) else "cannot be told apart" if abs(m) <= U else ("worse" if m > 0 else "better")
        print(f"  {n:24}{s(k, 'nll') / 102200:9.5f}{m:+10.5f}   [{m - h:+.5f}, {m + h:+.5f}]{s(k, 'kl') / 102200:14.6f}{s(k, 'top') / 1022:10.2f}%{s(k, 'seconds'):9.1f}  {w}")
    m, h = diff(r["gpu", "all:2"], r["gpu", "all:3"]); same = abs(m) <= U; print(f"  v2 minus v3: {m:+.5f} [{m - h:+.5f}, {m + h:+.5f}] {'cannot be told apart' if same else 'can be told apart'}")
    S[tag] = dict(same=same, sec={v: s(("gpu", f"all:{v}"), "seconds") for v in "23"}, kl={v: s(("gpu", f"all:{v}"), "kl") for v in "123"})
if len(S) == 2:
    if all(x["same"] for x in S.values()): why, c = "not told apart with both models: fewer seconds", min("23", key=lambda v: sum(x["sec"][v] for x in S.values()))
    else: why, c = "told apart: smaller KL over both models", min("23", key=lambda v: sum(x["kl"][v] for x in S.values()))
    rep = all(x["kl"][c] <= x["kl"]["1"] for x in S.values()); print(f"\nCHOICE v{c} ({why}); its KL is {'not larger than' if rep else 'LARGER than'} that of v1 with {'both models' if rep else 'one of them'}: {'v' + c + ' replaces v1' if rep else 'v1 stays'}" + ("" if bits else ", once the bits are shown to be the same on CPU and A100"))
print("EVAL", "COMPLETE" if ok and len(S) == 2 else "NOT COMPLETE"); sys.exit(not ok)
