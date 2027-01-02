"""The figures of the web entry on equal bits, each taken again from the raw record and rounded once. usage: python page_numbers.py PAGE.html [README.md ...]      exit code 0 only if every figure is found where it belongs"""
import html, os, re, sys
R = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results/bits_2026-12-30.txt")).read(); page = open(sys.argv[1]).read(); i = page.index('id="d2026-12-30-bits"'); E = page[i:page.find("<h3 id=", i) if page.find("<h3 id=", i) > 0 else None]
clean = lambda s: " ".join(html.unescape(re.sub(r"<[^>]*>", "", s)).split()); rows = {}
for t in re.findall(r"<tr>(.*?)</tr>", E, re.S): c = [clean(x) for x in re.findall(r"<t[dh][^>]*>(.*?)</t[dh]>", t, re.S)]; rows.setdefault(c[0], c[1:])
text = clean(E); bad = n = 0
def eq(what, got, want):
    global bad, n; n += 1
    if got != want: bad += 1; print("WRONG", what, "| page:", got, "| raw:", want)
def has(what, s): eq(what, s if s in text else "not found", s)
pair = {}
for m in re.finditer(r"PAIR (\S+) (\S+)\n.*?operations (\d+)\nHASH .*?compared (\d+) / expected (\d+) and (\d+) / different (\d+) \| first difference: (.*?) \| steps of the generation equal (\d+) of (\d+) and (\d+)", R): pair[m[1], m[2]] = [int(m[k]) for k in (4, 5, 6, 7, 9, 10, 11)] + [m[8]]
texts = {(m[1], m[2]): m.groups()[2:] for m in re.finditer(r"TEXTS (\S+) (\S+): prompts (\d+) \| new tokens (\d+) and (\d+) \| texts the same (\d+)", R)}; f = lambda v: f"{int(v):,}"
ways, speed = {}, {}
for blk in re.split(r"(?=^RUN )", R, flags=re.M)[1:]:
    mod = re.search(r"Qwen3-([\d.]+B)", blk)[1]
    for m in re.finditer(r"WAY (.*?) \| (.*?): scores compared (\d+), different (\d+)", blk): ways.setdefault((mod, m[1].split(",")[0].replace("ours", "ours"), m[1].split(", ")[-1], m[2]), set()).add((int(m[3]), int(m[4])))
    for m in re.finditer(r"SPEED (.*?): ([\d.]+) tokens", blk): speed.setdefault((mod, ", ".join(m[1].split(", ")[:-1]), m[1].split(", ")[-1]), []).append(float(m[2]))
A, X, Y = "NVIDIA A100-PCIE-40GB", "Intel(R) Xeon(R) 6760P", "Intel(R) Xeon(R) Gold 6238R CPU @ 2.20GHz"
for c, (a, k) in enumerate((("q06", "ours"), ("q06", "plain"), ("q17", "ours"), ("q17", "plain"))):
    p = pair[f"{a}_{k}_cpu_1", f"{a}_{k}_a100_1"]; t = texts[a, k]; star = " (*)" * (k == "plain"); g = lambda key: next(v for r, v in rows.items() if r.startswith(key))[c]
    eq("prompts", g("Prompts"), t[0]); eq("tokens", g("New tokens"), f(t[1])); eq("tokens on both", t[1], t[2]); eq("operations", g("Operations compared"), f"{f(p[0])} of {f(p[1])}" if k == "ours" else f(p[0]) + star); eq("different", g("Operations that differ"), f(p[3]) + star)
    eq("first", g("First that differs"), "none" if p[7] == "none" else re.search(r"(\w+)\.default /", p[7])[1]); eq("steps", g("Steps with"), f"{p[4]} of {p[5]}"); eq("texts", g("Texts the same"), f"{t[3]} of {t[0]}")
rng = lambda v: f"{min(v)}" if min(v) == max(v) else f"{min(v)} to {max(v)}"; s = lambda *k: rng(speed[k])
eq("speed A100", rows["Tokens per second, A100"], [s("0.6B", "ours, fp64 first", A) + f" (unit: {s('0.6B', 'ours, unit', A)})", s("0.6B", "ordinary PyTorch", A), s("1.7B", "ours, fp64 first", A), s("1.7B", "ordinary PyTorch", A)])
eq("speed CPU", rows["Tokens per second, Xeon 6760P, 16 threads"][:2], [s("0.6B", "ours, fp64 first", X) + f" (unit: {s('0.6B', 'ours, unit', X)})", s("0.6B", "ordinary PyTorch", X)])
q = [max(speed[m, "ordinary PyTorch", d]) / min(speed[m, "ours, fp64 first", d]) for m, d in (("0.6B", A), ("1.7B", A), ("0.6B", X))]; has("factor", f"on the A100 {q[0]:.1f} times as long as ordinary PyTorch with the 0.6B model and {q[1]:.1f} times with 1.7B, on the Xeon {q[2]:.1f} times")
u = [max(speed["0.6B", "ordinary PyTorch", d]) / max(speed["0.6B", "ours, unit", d]) for d in (A, X)] + [max(speed["0.6B", "ordinary PyTorch", A]) / min(speed["0.6B", "ours, unit", A])]; has("factor of the unit", f"{u[0]:.0f} to {u[2]:.0f} times on the A100, {u[1]:.0f} times on the Xeon")
for r, w in (("One token at a time", "one token at a time"), ("Batch of 2 equal texts", "batch of 2 equal texts"), ("Batch of 3", "batch of 3 equal texts"), ("Batch of 8", "batch of 8 equal texts"), ("Batch of 4 different texts, filled up on the left", "batch of 4 different texts, filled up on the left")):
    o = {v for (m, k, d, z), S in ways.items() if k == "ours" and z == w for v in S}; eq(r, rows[r], [f(next(iter(o))[0]), f(max(v[1] for v in o)), *[f(v[1]) for d in (X, A) for v in sorted(ways["0.6B", "ordinary PyTorch", d, w])]])
for t in ("1", "5", "16"): eq("threads " + t, [sorted(ways["0.6B", k, X, t + " threads"])[0][1] for k in ("ours", "ordinary PyTorch")], [0, 0])
has("old Xeon", f"{f(next(iter(ways['0.6B', 'ordinary PyTorch', Y, '1 threads']))[1])} of {f(next(iter(ways['0.6B', 'ordinary PyTorch', Y, '1 threads']))[0])} scores"); eq("every way of ours", max(v[1] for (m, k, d, z), S in ways.items() if k == "ours" for v in S), 0)
z = re.search(r"'outputs': (\d+).*'exactly_again': (\d+)", R); has("exactly again", f"{f(z[2])} of {f(z[1])} outputs"); has("operation lists", f"{f(pair['q06_plain_cpu_1', 'q06_plain_a100_1'][1])} on the CPU, {f(pair['q06_plain_cpu_1', 'q06_plain_a100_1'][2])} on the GPU")
z = re.search(r"RUN 8 .*?TIME .*?attention\.default [\d.]+ ms \((\d+) %.*?linear\.default [\d.]+ ms \((\d+) %.*?mean\.dim [\d.]+ ms \((\d+) %", R, re.S); has("three slowest", f"the attention took {z[1]} % of the time, the linear layers {z[2]} %, the mean in the normalization {z[3]} %")
Q = re.findall(r"QUALITY Qwen/Qwen3-0.6B: texts (\d+), positions (\d+).*?fp32 ([\d.]+), ordinary bf16 ([\d.]+), ours ([\d.]+)\n.*?difference ([\d.]+), largest ([\d.]+), same next token (\d+) of (\d+).*?\n.*?difference ([\d.]+), largest ([\d.]+), same next token (\d+) of (\d+).*?\n.*?difference ([\d.]+), largest ([\d.]+),.*?\n.*?: (\d+) of (\d+)", R)
eq("two equal quality runs", (len(Q), len(set(Q))), (2, 1)); v = Q[0]; has("quality size", f"{v[0]} texts, {f(v[1])} positions"); eq("likelihood", rows[f"Mean negative log-likelihood per token (fp32: {v[2]})"], [v[3], v[4]]); eq("next token", rows["Same most likely next token as fp32"], [f"{f(v[7])} of {f(v[8])}", f"{f(v[11])} of {f(v[12])}"])
eq("mean distance", rows["Mean distance of the scores from fp32"], [v[5], v[9]]); eq("largest", rows["Largest distance from fp32"], [v[6], v[10]]); has("against ordinary", f"mean distance {v[13]}, largest {v[14]}; {v[15]} of {v[16]} sentences")
TODAY = "Today: two small language models, code unchanged, give the same bits on an Intel CPU and on NVIDIA and AMD GPUs, for the 8 prompts we tried. Both also give them on an Apple M4 CPU and an AWS Graviton4 CPU, and read them with the same bits on a Google TPU, an AI chip, where each also wrote 32 words for one prompt. For one operation, C, CUDA and HIP code now comes from one definition, with a proof up to the letters of the code. A fast GPU kernel now comes from it too, with a proof that covers its error bound. On a CPU and on an NVIDIA A40, every floating-point operation of both models now runs as code printed from its definition (C, and CUDA from the same programs), proved up to the letters of the code, sine and cosine included; this is about 1.7 to 2.5 times slower than ordinary PyTorch on the A40 and 4 to 6 times on a CPU. One new token at a time, on an NVIDIA A100 and on an AMD MI300X, it is a little faster than the fastest ordinary PyTorch we could set up on each. Long texts are slower: 11.1 to 30.1 % of the speed of that fastest PyTorch, and 33.7 to 117.1 % of the speed of ordinary PyTorch. No chip has been built."
S = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results/speed_2026-12-30.txt")).read(); J = {}      # three jobs, ours and ordinary PyTorch by turns
for m, o, v, p, w in re.findall(r"SPEED (\S+) tokens per second: ordinary ([\d.]+), v1 ([\d.]+),.*?32 tokens: v1 ([\d.]+),.*?whole model: v1 ([\d.]+),", S): J.setdefault(m, []).append((o, v, p, w))
span = lambda m, k: "{} to {}".format(*(f(j[k] for j in J[m]) for f in (lambda x: min(x, key=float), lambda x: max(x, key=float)))); i = page.index('id="d2026-12-30-speed"'); SE = clean(page[i:page.index("<h3 id=", i)])
eq("speed: three jobs for each model", [len(J["0.6B"]), len(J["1.7B"])], [3, 3]); eq("speed: table, single tokens", f"32 new tokens, one at a time{span('0.6B', 2)}{span('1.7B', 2)}" in SE, True); eq("speed: table, whole text", f"One whole text at once{span('0.6B', 3)}{span('1.7B', 3)}" in SE, True)
calls = re.findall(r"change: (\d+), and the CPU", S); eq("speed: calls to the GPU for one token", (len(calls) == 2, f"{int(calls[1]):,} calls where it made {calls[0]} before" in SE), (True, True))
top = clean(page[:page.index('id="log"')]); say = f"{span('0.6B', 2)} % of ordinary PyTorch"; both = f"({span('0.6B', 1)} against {span('0.6B', 0)} tokens per second)"
eq("top: today", top.count(TODAY), 1); eq("top: two speed rows", (top.count(say), top.count(both)), (2, 2)); eq("top: slower than SamePath, said so", "slower than the 55 %" in top, True); eq("top: links to the entry", page[:page.index('id="log"')].count("#d2026-12-30-bits") >= 6, True)
eq("top: the figure before stays, with its date, in both rows", top.count("from two different jobs (December 30, 2026): about 22 % (6.9 against 30.8)"), 2)
eq("the README gives the new range", all(span("0.6B", 2) + " %" in open(f_).read() for f_ in sys.argv[2:] if f_.endswith(".md")), True)
for f_ in sys.argv[2:]: eq("same sentence in " + os.path.basename(f_), clean(open(f_).read()).replace("**", "").replace('" "', "").count(TODAY), 1)
EXPECTED = 66 + len(sys.argv[2:]); print(f"figures compared {n} / expected {EXPECTED} / wrong {bad} | {'PASS' if n == EXPECTED and not bad else 'FAIL'}"); sys.exit(bool(bad) or n != EXPECTED)
