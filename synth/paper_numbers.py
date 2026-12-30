"""Every number of paper version 1.1 that is rounded or computed: from which raw value, how, and does it come out the same? Reads the raw files of this repository; stops with an error if one number does not agree.
It also reads the tables and sentences of README.md, synth/UNITS_V11.md, synth/RESULTS.md and measure/ORDERS.md, and of a web page if one is given, and compares them with the same raw values.
usage: python3 synth/paper_numbers.py [PAPER.tex] [PAGE.html] [FORM.txt ...]     with a paper: also checks that each printed number occurs in it, and its abstract; .txt and .md files (record form, release text) are read like the abstract. A value is always rounded once, from the raw value, to the digits that the text prints. Output: synth/PAPER_NUMBERS.md"""
import json, os, re, sys
R = os.path.dirname(os.path.dirname(os.path.abspath(__file__))) + "/"; rd = lambda f: open(R + f).read()
P = {}
def points(f, tag=""):
    for l in rd(f).splitlines():
        m = re.search(r"SYN3 (\S+) S (\d) cuts (\S+) target (\S+) recipe (\w).*delay ([\d.]*\d) area (\d+)", l)
        if m and float(m[6]) > 0: k = (tag + m[1], int(m[2])); P[k] = min(P.get(k, (9e9,)), (float(m[6]) * int(m[7]) / 1000, float(m[6]), int(m[7])))
points("synth/POINTS_2026-12-30.txt", "v10:"); points("synth/POINTS_V11_2026-12-30.txt", "v11:"); points("synth/POINTS_FIXED_2026-12-30.txt"); points("synth/CHECK_POINTS_2026-12-30.txt")
at = lambda n, S: P[n, S][0]
old = lambda n, S: min(P[t + n, S][0] for t in ("v10:", "v11:") if (t + n, S) in P)
RT = {}
for m in re.finditer(r"ROUTE (\w+)_S(\d)_c\S+ \| exit 0 1 .* at ([\d.]*\d) \| rule violations left: 0", rd("synth/ROUTE_POINTS_FIXED_2026-12-30.txt")): k = (m[1], int(m[2])); RT[k] = min(RT.get(k, 9e9), float(m[3]))
O = {}
for f, l in [(f, l) for f in ("", "_SELECTOR") for l in rd(f"synth/OUT_POINTS{f}_2026-12-30.txt").splitlines()]:
    m = re.search(r"OUTS (\S+) share (\d+) S (\d) .*input register bits (\d+).*delay ([\d.]*\d) area (\d+).*exit 0", l)
    if m and (m[2] == "16") == (f != ""): O.setdefault((m[1], int(m[2])), []).append((int(m[6]) - 4.522 * int(m[4]), float(m[5])))
def wo(u, o, S, n): a, d, r = P[u, S]; return (r + min(x[0] for x in O[o, n] if x[1] <= d) / n) * d / 1000        # unit with its share of the output circuit; the input registers of that circuit (4.522 um2 each) belong to the unit
W = {}
for m in re.finditer(r"PART (\w+) (\S+) seed (\d) line \d (\w+) w (\d+) outputs (\d+) undecided (\d+) wrong (\d+) outside \d+ flag \d+ passes (\{.*?\}) ", rd("measure/orders_2026-12-30.txt")):
    a = W.setdefault((m[4], int(m[5]), m[1]), {}).setdefault((m[2], m[3]), [0, 0, 0, {}]); a[0] += int(m[6]); a[1] += int(m[7]); a[2] += int(m[8])
    for k, v in json.loads(m[9]).items(): a[3][int(k)] = a[3].get(int(k), 0) + v
rate = lambda u, w, o: 100 * max(a[1] / a[0] for a in W[u, w, o].values())
L = {}
for m in re.finditer(r"LEN (\w+) \S+ seed \d line \d (\w+) w (\d+) length (\d+) outputs (\d+) undecided (\d+)", rd("measure/orders_2026-12-30.txt")): a = L.setdefault((m[2], int(m[3]), m[1], int(m[4])), [0, 0]); a[0] += int(m[5]); a[1] += int(m[6])
T = []
def n(text, how, value, d): T.append((text, how, value, f"{value:,.{d}f}"))
N = {"pl_fix": "ordinary fp32", "plsub_fix": "ordinary fp32, reads subnormals", "up38_fix": "window 38", "up38all_fix": "window 38, any input", "flag36_fix": "version 1.0, w = 36"}
for S, V in ((3, {"pl_fix": "42.1", "plsub_fix": "42.7", "up38_fix": "50.9", "up38all_fix": "54.9", "flag36_fix": "58.8"}), (2, {"pl_fix": "59.6", "plsub_fix": "61.2", "up38_fix": "71.4", "up38all_fix": "72.3", "flag36_fix": "82.0"})):
    for u, t in V.items(): a, d, r = P[u, S]; n(t, f"{N[u]}, {S} stages: {r:,} um2 x {d:.3f} ns / 1000", a, 1)
for S, V in ((3, {"pl_fix": "43.0", "plsub_fix": "43.6", "up38_fix": "52.0", "up38all_fix": "56.1"}), (2, {"pl_fix": "61.1", "plsub_fix": "62.9", "up38_fix": "73.2", "up38all_fix": "74.1"})):
    for u, t in V.items(): n(t, f"{N[u]}, {S} stages, routed: smallest value of the runs with 0 violations", RT[u, S], 1)
def ratio(t, a, b, how, d=2): n(t, f"{how}: {a:.2f} / {b:.2f}", a / b, d)
for S, a, b, c in ((3, "1.21", "1.29", "1.40"), (2, "1.20", "1.18", "1.38")):
    ratio(a, at("up38_fix", S), at("pl_fix", S), f"window 38 to ordinary, {S} stages"); ratio(b, at("up38all_fix", S), at("plsub_fix", S), f"any input to ordinary with subnormals, {S} stages"); ratio(c, at("flag36_fix", S), at("pl_fix", S), f"version 1.0 with fixed rows to ordinary, {S} stages")
    ratio(a, RT["up38_fix", S], RT["pl_fix", S], f"window 38 to ordinary, {S} stages, routed"); ratio(b, RT["up38all_fix", S], RT["plsub_fix", S], f"any input to ordinary with subnormals, {S} stages, routed")
for S, sh, ea in ((3, "1.22", "1.29"), (2, "1.20", "1.28")):
    for t, k, q in ((sh, 16, "one output circuit for 16"), (ea, 1, "one output circuit each")): ratio(t, wo("up38_fix", "up38", S, k), wo("pl_fix", "plain24", S, k), f"window 38 to ordinary, {S} stages, {q}")
n("44.1", "ordinary fp32 of version 1.0, 3 stages", old("plain24", 3), 1); n("56.7", "ordinary fp32 of version 1.0, 2 stages", old("plain24", 2), 1); ratio("1.26", at("up38_fix", 2), old("plain24", 2), "window 38 to that cheaper ordinary unit, 2 stages")
pc = lambda t, a, b, how, d=1: n(t, f"{how}: 100 x |{a:.2f} / {b:.2f} - 1|", 100 * abs(a / b - 1), d)
pc("7.9", at("up38all_fix", 3), at("up38_fix", 3), "any input against window 38, 3 stages"); pc("1.2", at("up38all_fix", 2), at("up38_fix", 2), "the same, 2 stages"); pc("1.0", at("up38chk_fix", 3), at("up38all_fix", 3), "input check against any input, 3 stages"); pc("3.1", at("up38chk_fix", 2), at("up38all_fix", 2), "the same, 2 stages"); pc("4.7", at("pl_fix", 3), old("plain24", 3), "ordinary unit with fixed rows against that of version 1.0, 3 stages")
ratio("1.34", old("flag36", 3), at("pl_fix", 3), "version 1.0 to the better ordinary unit, 3 stages"); ratio("1.27", old("flag36", 3), old("plain24", 3), "version 1.0 to the ordinary unit of version 1.0, 3 stages")
n("2.9", "last of 16 waits 15 x S clocks, a row of 4,096 takes S x 4,096 / 8: 100 x 15 / 512", 100 * 15 / 512, 1)
tot = {}
for (u, w), V in {("up", 34): ("0.0635", "0.0564", "0.62", "13.60", "50.9", "66.5"), ("up", 36): ("0.0118", "0.0094", "0.19", "4.66", "51.9", "56.8"), ("up", 38): ("0.0024", "0.0024", "0.04", "1.45", "53.5", "55.0"), ("up", 40): ("0", "0", "0.01", "0.44", "56.5", "57.0"), ("flag", 36): ("1.32", "1.39", "2.06", "13.64", "56.2", None), ("flag", 38): ("0.24", "0.27", "0.49", "4.54", "58.6", None)}.items():
    q = {"up": "scale only up", "flag": "version 1.0"}[u]
    for o, t in zip(("model", "last", "cancel", "pair"), V): n(t, f"{q}, w = {w}, order {o}: undecided / outputs in %, worst of 4 runs", rate(u, w, o), len(t.split(".")[1]) if "." in t else 0)
    a = old(f"{u}{w}", 3); n(V[4], f"{q}, w = {w}, 3 stages, sums left to the tool", a, 1)
    if V[5]: ords = ("model", "last", "cancel", "pair"); mp = max(sum(k * v for k, v in r[3].items()) / sum(r[3].values()) for o in ords for r in W[u, w, o].values() if r[3]) if any(r[3] for o in ords for r in W[u, w, o].values()) else 0; tot[w] = a * (1 + max(rate(u, w, o) for o in ords) / 100 * mp); n(V[5], f"{q}, w = {w}: {a:.2f} x (1 + p x passes), largest rate and largest mean number of passes over the four orders: passes {mp:.2f}", tot[w], 1)
FP = {}
for l in rd("measure/ORDERS.md").splitlines():
    m = re.match(r"\| `flag`[^|]*\| (\d+) \| [\d.]+ \| ([\d.]*\d) \|", l)
    if m: FP[int(m[1])] = float(m[2])
n("75.6", "version 1.0, w = 36, total cost (measure/ORDERS.md)", FP[36], 1); n("64.9", "version 1.0, w = 38, total cost (measure/ORDERS.md)", FP[38], 1); pc("14", FP[38], FP[36], "version 1.0, window 38 against 36, total cost", 0)
for t, k in (("2.2", 1024), ("11.6", 6144)): a = L["up", 36, "pair", k]; n(t, f"scale only up, w = 36, pair, length {k:,}: 100 x {a[1]} / {a[0]}", 100 * a[1] / a[0], 1)
v = sorted(100 * a[1] / a[0] for a in W["flag", 36, "pair"].values()); n("8.7", "version 1.0, w = 36, pair: smallest of 4 runs", v[0], 1); n("13.6", "the same, largest of 4 runs", v[-1], 1)
for o, t in (("model", "1"), ("last", "1"), ("cancel", "40"), ("pair", "2,047")): n(t, f"window 38, {o}: undecided, sum of 4 runs", sum(a[1] for a in W["up", 38, o].values()), 0)
n("170,208", "outputs per order: 4 runs x 42,552", sum(a[0] for a in W["up", 38, "model"].values()), 0)
n("522", "bf16: 2 x 8 + 2 x (120 + 133)", 2 * 8 + 2 * 253, 0)
for b, t in ((49, "5,349"), (50, "10,699"), (51, "21,399")): n(t, f"largest n with n x 229376^2 < 2^{b - 1}", (2 ** (b - 1) - 1) // 229376 ** 2, 0)
n("4.3", "products in Qwen3-0.6B: 43,063,967,744 / 10^10", 43063967744 / 1e10, 1); n("6,298", "hard sums undecided at first: 28,000 - 21,702", 28000 - 21702, 0); n("1,580", "of these in exact software: 6,298 - 4,718", 6298 - 4718, 0); n("50", "register bits: 1 + 38 + 10 + 1", 1 + 38 + 10 + 1, 0); n("10", "K per step for 8 products: n + 2", 8 + 2, 0)
bad = [r for r in T if r[0] != r[3]]; tex = next((open(a).read() for a in sys.argv[1:] if a.endswith(".tex")), None)
if tex: miss = [r[0] for r in T if r[0] not in tex and r[0] not in ("522", "5,349", "10,699", "21,399")]; print("not found in the paper:", miss); bad += miss
open(R + "synth/PAPER_NUMBERS.md", "w").write("# Rounded and computed numbers of paper version 1.1\n\nWritten by `synth/paper_numbers.py`, which computes every line again from the raw files and stops if one does not agree. Numbers that are only copied (counts, times, hashes) are not listed.\n\n| In the paper | From what and how | Computed |\n|---|---|---|\n" + "".join(f"| {a} | {b} | {c:.5g} |\n" for a, b, c, _ in T))
# The other texts. ROW: (document, heading before the table, words that name the row, cells that must follow each other in it). SAY: (document, pattern, values)
import html
page = next((a for a in sys.argv[1:] if a.endswith(".html")), None); DOC = {f: rd(f) for f in ("README.md", "synth/UNITS_V11.md", "synth/RESULTS.md", "measure/ORDERS.md")}
if page: DOC["web"] = open(page).read()
plain = lambda s, tags=False: re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]*>", "", s) if tags else s).replace("**", "").replace("`", "").replace("×", "x")).strip()
def rows(d, head):
    s = DOC[d]; a = s.index(head) + len(head); s = s[a:]
    if d == "web": return [[plain(c, True) for c in re.findall(r"<t[dh]>(.*?)</t[dh]>", r)] for r in re.findall(r"<tr>(.*?)</tr>", re.split(r"<h3", s)[0], re.S)]
    return [[plain(c) for c in l.strip().strip("|").split("|")] for l in re.split(r"\n#+ ", s)[0].splitlines() if l.startswith("|")]
ROW, SAY = [], []
f = lambda v, d: f"{v:,.{d}f}"
def unit(u): return [[f(P[u, S][1], 2), f(P[u, S][2], 0), f(P[u, S][0], 1), f(RT[u, S], 1) if (u, S) in RT else "-"] for S in (3, 2)]
for u, md, web in (("pl_fix", "ordinary fp32 (pl_fix)", "ordinary fp32"), ("plsub_fix", "ordinary fp32 (plsub_fix)", "ordinary fp32, reads subnormal numbers"), ("up38_fix", "window 38 (up38_fix)", "window 38, recommended"), ("up38all_fix", "window 38, any input (up38all_fix)", "window 38, any bf16 input"), ("up38chk_fix", "window 38 with input check (up38chk_fix), dropped", None), ("flag36_fix", "version 1.0, window 36 (flag36_fix)", None)):
    ROW += [("synth/UNITS_V11.md", "## The figures we lead with", md, sum(unit(u), []))]
    if web: ROW += [("web", 'id="d2026-12-30-v11"', web, sum(unit(u), []))] + [("web", 'id="d2026-12-30-v11"', web, [str(S), f(P[u, S][0], 1), "equal"]) for S in (2, 3)]
r = lambda a, b: f(a / b, 2)
ROW += [("synth/UNITS_V11.md", "## The figures we lead with", "window 38 against pl_fix", [r(at("up38_fix", S), at("pl_fix", S)) for S in (3, 2)] + [r(RT["up38_fix", S], RT["pl_fix", S]) for S in (3, 2)]), ("synth/UNITS_V11.md", "## The figures we lead with", "any input against plsub_fix", [r(at("up38all_fix", S), at("plsub_fix", S)) for S in (3, 2)] + [r(RT["up38all_fix", S], RT["plsub_fix", S]) for S in (3, 2)])]
ORD = ("model", "last", "cancel", "pair")
def cell(u, w, o):
    q = W[u, w, o].values(); ps = [r[3] for r in q if r[3]]; v = rate(u, w, o)
    if not ps: return "0" if v == 0 else f"{v:.2f} ("            # passes of version 1.0 are in another raw file: only the rate is compared
    return f"{v:.{4 if v < .1 and not (u == 'flag') else 2}f} ({max(sum(k * x for k, x in p.items()) / sum(p.values()) for p in ps):.2f}, {max(max(p) for p in ps)})"
for u in ("up", "flag"):
    for w in (34, 36, 38, 40):
        if (u, w, "model") not in W or (u, w) == ("flag", 34): continue
        a = old(f"{u}{w}", 3); c = [rate(u, w, o) for o in ORD]; mp = lambda O: max([sum(k * x for k, x in p[3].items()) / sum(p[3].values()) for o in O for p in W[u, w, o].values() if p[3]] or [0])
        for d, h in (("measure/ORDERS.md", "\n"), ("web", 'id="d2026-12-30-noharea"')): ROW += [(d, h, (u, str(w)), [cell(u, w, o) for o in ORD])]
        if u == "up": tw = a * (1 + max(c) / 100 * mp(ORD)); ROW += [(d, h, (u, str(w)), [f(a, 2), f(tw, 2), f(a * (1 + c[0] / 100 * mp(("model",))), 2)]) for d, h in (("measure/ORDERS.md", "## Which window"), ("web", 'id="d2026-12-30-noharea"'))]
A21, A20 = [r(at("up38_fix", S), at("pl_fix", S)) for S in (3, 2)]; R0, R1 = f(rate("up", 38, "model"), 3), f(rate("up", 38, "pair"), 2); OC = [r(wo("up38_fix", "up38", S, k), wo("pl_fix", "plain24", S, k)) for k in (16, 1) for S in (3, 2)]
for d in ("README.md", "web"):
    SAY += [(d, r"([\d.]*\d) times ordinary fp32 accumulation with 3 stages, ([\d.]*\d) with 2", [A21, A20]), (d, r"([\d.]*\d) % in the order of the model, ([\d.]*\d) % in an order made hard on purpose", [R0, R1])]
SAY += [("web", r"one shared by 16: ([\d.]*\d) and ([\d.]*\d); one for each: ([\d.]*\d) and ([\d.]*\d)", OC), ("synth/UNITS_V11.md", r"one per accumulator ([\d.]*\d) \(3 stages\) and ([\d.]*\d) \(2 stages\); one shared by 16: ([\d.]*\d) and ([\d.]*\d)", OC[2:] + OC[:2]),
        ("web", r"may arrange its sums \(([\d.]*\d)\)\. Against that, window 38 costs ([\d.]*\d)", [f(old("plain24", 2), 1), r(at("up38_fix", 2), old("plain24", 2))]), ("synth/UNITS_V11.md", r"window 38 costs ([\d.]*\d) with 3 stages and ([\d.]*\d) with 2", [A21, r(at("up38_fix", 2), old("plain24", 2))]),
        ("README.md", r"rises to ([\d.]*\d) to ([\d.]*\d) %", [f(v[0], 1), f(v[-1], 1)]), ("web", r"window 36 leaves ([\d.]*\d) to ([\d.]*\d) % undecided", [f(v[0], 1), f(v[-1], 1)]), ("web", r"version 1\.0 costs ([\d.]*\d) times, not ([\d.]*\d)", [r(old("flag36", 3), at("pl_fix", 3)), r(old("flag36", 3), old("plain24", 3))]), ("synth/UNITS_V11.md", r"version 1\.0 costs ([\d.]*\d) times, not ([\d.]*\d)", [r(old("flag36", 3), at("pl_fix", 3)), r(old("flag36", 3), old("plain24", 3))])]
def texts():
    e = []; k = 0
    for d, h, name, cells in ROW:
        if d not in DOC: continue
        c = [q for q in rows(d, h) if (q[0] == name if isinstance(name, str) else len(q) > 1 and re.match(rf"{name[0]}\b", q[0]) and q[1] == name[1])]; k += 1
        if not any(len(q[i:i + len(cells)]) == len(cells) and all(x == y or y[-1:] == "(" and x.startswith(y) for x, y in zip(q[i:], cells)) for q in c for i in range(len(q))): e.append((d, name, "expected", cells, "found", c))
    for d, pat, want in SAY:
        if d not in DOC: continue
        m = re.findall(pat, plain(DOC[d], d == "web")); k += 1
        if not m or any(list(x) != want for x in m): e.append((d, pat, "expected", want, "found", m))
    return k, e
# short texts: the sentences of SAY, and no other figure than these
SHORT = {a: open(a).read() for a in sys.argv[1:] if a.endswith((".txt", ".md"))}
if tex: SHORT["abstract"] = tex.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0].replace("\\,", "").replace("\\%", " %").replace("$", "").replace("\\times", "x").replace("{20}", "20")
def short(name, s):
    s = re.sub(r"(Qwen3-|and )[01]\.[67]B", "", re.sub(r"\s+", " ", s)); e = []; k = 0; i = s.find("== Description =="); s = s[i:s.index("== Licenses ==")] if i >= 0 else s
    for pat, want in ((r"([\d.]*\d) times that of ordinary fp32 accumulation with three pipeline stages and ([\d.]*\d) times with two", [A21, A20]), (r"([\d.]*\d) times ordinary fp32 with 3 stages, ([\d.]*\d) with 2", [A21, A20]), (r"at most ([\d.]*\d) % of the outputs were undecided in the order of the model, and ([\d.]*\d) % in an order", [R0, R1]), (r"([\d.]*\d) % in the order of the model, ([\d.]*\d) % in an order", [R0, R1]), (r"reaches? ([\d.]*\d) to ([\d.]*\d) %|it is ([\d.]*\d) to ([\d.]*\d) %", None), (r"version 1\.0 costs ([\d.]*\d) times, not ([\d.]*\d)", [r(old("flag36", 3), at("pl_fix", 3)), r(old("flag36", 3), old("plain24", 3))])):
        for m in re.findall(pat, s):
            k += 1; got = [x for x in m if x]; w = want or [f(v[0], 1), f(v[-1], 1)]
            if got != w: e.append((name, pat, "expected", w, "found", got))
    ok = {A21, A20, R0, R1, f(v[0], 1), f(v[-1], 1), r(old("flag36", 3), at("pl_fix", 3)), r(old("flag36", 3), old("plain24", 3)), f(2 ** 20, 0), "1.0", "1.1", "2.0", "4.0", "1.28"} | set(re.findall(r"\d+,\d{3},\d{3}", rd("pytorch/README.md")))
    for x in re.findall(r"(?<![\w./-])\d[\d,]*\.\d+(?![\w./]*\d)|(?<![\w./-])\d{1,3}(?:,\d{3})+", s):
        k += 1
        if x not in ok: e.append((name, "figure without a source", x))
    if k == 0: e.append((name, "nothing compared"))
    return k, e
for a, s in SHORT.items():
    k, e = short(a, s); bad += e; q = any(len(short(a, s.replace(R1, x, 1))[1]) > len(e) for x in (f(float(R1) + .05, 1),)); print(f"{os.path.basename(a)}: figures compared {k}, not equal {len(e)}; {R1} changed to {float(R1) + .05:.1f} on purpose:", "noticed" if q else "NOT NOTICED"); bad += [] if q else [a]
# sums left to the tool: ratios of the older table, from the same raw points
for name, u in (("version 1.0, window 36", "flag36"), ("version 1.0, window 38", "flag38"), ("largest scale kept, window 32", "peak32"), ("scale only up, window 30", "up30"), ("scale only up, window 32", "up32"), ("scale only up, window 36", "up36"), ("scale only up, window 38", "up38")):
    for d, h in (("synth/UNITS_V11.md", "# Sums left to the tool"), ("web", 'id="d2026-12-30-noharea"')):
        if d in DOC:
            q = [x for x in rows(d, h) if x[0] == name and len(x) == 10]; w = [r(old(u, 3), old("plain24", 3)), r(old(u, 2), old("plain24", 2))]
            if not q or [q[0][4], q[0][8]] != w: bad.append((d, name, "expected", w, "found", q))
# the three DOIs, letter by letter: the one for all versions (ends in 883) and that of version 1.0 (884) differ in one digit
D = {"latest": "10.5281/zenodo.25794883", "1.1": "10.5281/zenodo.25804762", "1.0": "10.5281/zenodo.25794884"}; U = {k: "https://doi.org/" + d for k, d in D.items()}; k = 0
def doi(where, s, want): global k; k += 1; got = re.findall(r"10\.5281/zenodo\.\d+", s); got == want or bad.append((where, "DOI expected", want, "found", got))
for d in DOC:
    if d not in ("README.md", "web"): continue
    s = plain(DOC[d], d == "web").replace("- ", ""); lab = [("latest", r"Paper \(latest version\): (\S+)"), ("1.1", r"v1\.1: (\S+)"), ("1.0", r"v1\.0: (\S+)")]
    for v, pat in lab: m = re.search(pat, s); doi(f"{d}, link of {v}", m[1] if m else "", [D[v]])
    x = set(re.findall(r"10\.5281/zenodo\.\d+", DOC[d])) - set(D.values()); k += 1; x and bad.append((d, "unknown DOI", x))
doi("README.md, badge", re.search(r"\[!\[DOI\].*", DOC["README.md"])[0], [D["latest"]] * 2)
q = DOC["README.md"].split("```bibtex"); doi("README.md, how to cite", q[0][q[0].index("To cite (also"):] + q[1].split("```")[0], [D["1.1"]] * 3); doi("README.md, version 1.0", q[2].split("```")[0], [D["1.0"]] * 2)
if "web" in DOC:
    if True:
        m = re.findall(r'<a href="([^"]*zenodo[^"]*)">([^<]*)</a>', DOC["web"]); k += 1; any(a != b for a, b in m) and bad.append(("web", "a link whose text is another address", [x for x in m if x[0] != x[1]]))
c = rd("CITATION.cff"); doi("CITATION.cff, doi", re.search(r"(?m)^doi: .*", c)[0], [D["1.1"]]); print("DOIs compared", k, "| all right" if not any("DOI" in str(b) or "address" in str(b) for b in bad) else "| WRONG")
k, e = texts(); print(f"tables and sentences compared {k} in {len(DOC)} texts{'' if page else ' (no web page given)'}, not equal {len(e)}"); bad += e
# does the comparison notice a wrong figure? change one digit in each text
for d, a, b in (("README.md", "1.21 times", "1.22 times"), ("synth/UNITS_V11.md", "18,931", "18,981"), ("measure/ORDERS.md", "57.05", "57.10"), ("web", "57.05", "57.10")):
    if d in DOC: s = DOC[d]; assert a in s, (d, a); DOC[d] = s.replace(a, b, 1); q = len(texts()[1]) > len(e); DOC[d] = s; print(f"changed on purpose in {d}: {a} to {b}:", "noticed" if q else "NOT NOTICED"); bad += [] if q else [d]
print(f"numbers computed again {len(T)}, not equal {len(bad)}"); [print("BAD", b) for b in bad]; sys.exit(bool(bad))
