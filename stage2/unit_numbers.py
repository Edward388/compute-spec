"""The figures of the entry about the unit, taken from the raw record. usage: unit_numbers.py RUN1.txt RUN2.txt            prints the tables as HTML
       unit_numbers.py RUN1.txt RUN2.txt PAGE.html   every row has to stand in the page exactly like this; exit code 0 only then"""
import ast, collections, re, sys
KINDS = {"polite": "As it should be: whole marks, waits for <code>room</code>", "mixed": "Two good matrices, one fault in the marks, two good matrices, reset", "wild": "Marks and valid bits anywhere", "rude": "Whole marks, but often does not wait for <code>room</code>"}
BROKEN = ["The number of steps is not delayed with its sum", "The warning never comes on", "Both of these", "The warning does not stay on", "The number of steps comes one clock after its sum", "The number of the result comes one clock late", "Matrices are not counted", "Results 0 and 1 are mixed up", "Reading begins one clock early", "The warning does not reach the printed answer", "More than the allowed number of steps is not reported", "Marks that come too early are counted as matrices"]
WHY = {(2, "polite"): "the warning is never needed", (4, "polite"): "the warning is never needed", (10, "polite"): "the warning is never needed", (12, "polite"): "no mark comes too early", (11, "wild"): "the warning is on already", (11, "mixed"): "no matrix is too long before the warning comes on"}
f = lambda n: f"{n:,}"; P = re.compile(r"UNIT (\S+) (\w+) (\d) (\w+): compared (\d+) / expected (\d+) / different (\d+) / undefined (\d+) \| first .*? \| answers: (\{.*?\}) \| (\{.*?\}) \| pieces (\d+) \| wrong (\d+) \| (.*)")
def read(p):
    t = open(p).read(); S = collections.defaultdict(collections.Counter); B = {}; n = 0
    for m in P.finditer(t):
        n += 1; k = m[2]
        if m[4] != "ok": B[int(m[4][1:]), k] = (int(m[7]) + int(m[12]), m[13]); continue
        c = S[k]; c.update({"runs": 1, "compared": int(m[5]), "expected": int(m[6]), "different": int(m[7]), "undefined": int(m[8]), "pieces": int(m[11]), "wrong": int(m[12]), "pass": m[13] == "PASS"}); c.update(ast.literal_eval(m[9])); c.update(ast.literal_eval(m[10]))
    assert n == int(re.search(r"runs expected\s+(\d+)", t)[1]) == 96 and "UNIT_DONE" in t, (p, n); assert t.count("| PASS\n") >= 52 and len(re.findall(r"NOX .* clocks 200 of 200, with x 0 \| PASS", t)) == 4, "x check"
    assert all(c["runs"] == c["pass"] == 12 for c in S.values()) and not re.search(r"\bFAIL\b", t) and not re.search(r"NOT CAUGHT \(has to be\)", t), "not all passed"; return S, B
a, b = read(sys.argv[1]), read(sys.argv[2]); assert a == b, "the two runs differ"; S, B = a; rows = []
rows.append("<tr><th>Input</th><th>Runs</th><th>Values compared, Verilog and Lean</th><th>Different</th><th>Results</th><th>Sure and right</th><th>Not sure</th><th>With the warning</th><th>Sure but wrong</th></tr>")
for k, w in KINDS.items(): c = S[k]; assert c["results"] == c["sure and right"] + c["not sure"] + c["with the warning"]; rows.append(f"<tr><td>{w}</td><td>{c['runs']}</td><td>{f(c['compared'])} of {f(c['expected'])}</td><td>{c['different']}</td><td>{f(c['results'])}</td><td>{f(c['sure and right'])}</td><td>{f(c['not sure'])}</td><td>{f(c['with the warning'])}</td><td><b>{c['wrong']}</b></td></tr>")
T = sum(S.values(), collections.Counter()); one = "</table></div>\n<p>Total: %s of %s values compared, %s different. In these runs the next matrix ended in the first clock allowed %s times, and a mark came in the very clock of the last answer, one clock too early, %s times.</p>" % (f(T["compared"]), f(T["expected"]), T["different"], f(T["the next matrix in the first clock allowed"]), f(T["a mark in the clock of the last answer"]))
t2 = ["<tr><th>Broken on purpose</th><th>As it should be</th><th>One fault</th><th>Anywhere</th><th>Does not wait</th></tr>"]
for q, w in enumerate(BROKEN, 1):
    cell = []
    for k in KINDS:
        n, word = B[q, k]; caught = word.startswith("CAUGHT")
        if not caught: assert (q, k) in WHY, (q, k, "no reason written down")
        cell.append(f"<td>noticed ({f(n)})</td>" if caught else f"<td>not noticed: {WHY[q, k]}</td>")
    t2.append(f"<tr><td>{w}</td>{''.join(cell)}</tr>")
must = sum(v[1].endswith("(has to be)") for v in B.values()); t2.append(f"</table></div>\n<p>Which circuit has to be noticed where was written down before the runs: {must} of {must} places. The number is how many values or answers were not as they should be.</p>")
out = rows + [one] + t2
if len(sys.argv) > 3:
    page = open(sys.argv[3]).read(); miss = [r for r in out if r not in page]; print(f"rows compared {len(out)} / expected {1 + 4 + 1 + 1 + 12 + 1} / not in the page {len(miss)} |", "PASS" if not miss and len(out) == 20 else "FAIL"); [print("  ", r[:200]) for r in miss]; sys.exit(bool(miss) or len(out) != 20)
w = '<div class="wide"><table>\n'; print(w + "\n".join(rows + [one]) + "\n" + w + "\n".join(t2))
