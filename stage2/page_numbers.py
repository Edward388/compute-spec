"""The figures and the Lean statement of the web entry on the tile, taken again from the raw record and from KC/Restart.lean. usage, from the repository's folder: python stage2/page_numbers.py PAGE.html"""
import html, re, sys
L = open("stage2/GRID_TEST_2026-12-30.txt").read().splitlines(); p = open(sys.argv[1]).read(); i = p.index('id="d2026-12-30-tile"'); E = p[i:p.find("<h3 id=", i)]; clean = lambda s: " ".join(html.unescape(re.sub(r"<[^>]*>", "", s)).split())
rows = [[clean(x) for x in re.findall(r"<t[dh][^>]*>(.*?)</t[dh]>", t, re.S)] for t in re.findall(r"<tr>(.*?)</tr>", E, re.S)][1:]; n = bad = 0; seen = []; num = lambda l, k: int(re.search(k + r" (\d+)", l)[1]); f = "{:,}".format
def eq(w, a, b):
    global n, bad; n += 1; seen.append(w)
    if a != b: bad += 1; print("WRONG", w, "| page:", a, "| raw:", b)
g = [l for l in L if l.startswith("GRID ") and "registers compared" in l]; ok = [l for l in g if " ok power" in l]; br = [l for l in g if " ok power" not in l]; tw = [l for l in L if l.startswith("TWIN")]; ct = [l for l in L if l.startswith("COUNT")]; ex = [l for l in L if l.startswith("EXACT") and " ok:" in l]
T = lambda S, k: sum(num(l, k) for l in S)
for k, r, S, c in (("registers", rows[0], ok, "registers compared"), ("twin", rows[1], tw, "registers compared"), ("counter", rows[2], ct, "numbers compared")): eq("table row: " + k, r[1:], [f(T(S, c)), f(T(S, "expected")), str(T(S, "different"))]); eq("nothing left out: " + k, T(S, c), T(S, "expected"))
eq("number of runs", (f"{len(ok)} runs" in rows[0][0], f"{len(tw)} runs" in rows[1][0]), (True, True)); eq("table row: exact sums", rows[3][1:], [f(T(ex, "looked at")), f(sum(T(ex, k) for k in ("exact sum", "inside the bound", "marked", "of steps"))), f"{T(ex, 'wrong')} wrong"])
eq("broken circuits", f"{len({re.search(r' (b[0-9]+) ', l)[1] for l in br})} kinds, {len(br)} runs: all {sum(num(l, 'different') > 0 for l in br)} noticed" in clean(E), True); eq("undefined registers: 0", T(ok, "undefined"), 0); eq("no FAIL line in the record", sum("FAIL" in l for l in L), 0)
t = open("KC/Restart.lean").read(); i = t.index("theorem tile_right_after_reset"); eq("the Lean statement, letter by letter", html.unescape(re.search(r"<pre[^>]*>(.*?)</pre>", E, re.S)[1]), t[i:t.index(" := by", i)])
EXPECTED = ["table row: registers", "nothing left out: registers", "table row: twin", "nothing left out: twin", "table row: counter", "nothing left out: counter",
            "number of runs", "table row: exact sums", "broken circuits", "undefined registers: 0", "no FAIL line in the record", "the Lean statement, letter by letter"]
for k, w in enumerate(seen, 1): print(f"{k:2} {w}")
good = seen == EXPECTED and not bad; print(f"figures compared {n} / expected {len(EXPECTED)} / wrong {bad} | names as listed: {seen == EXPECTED} | {'PASS' if good else 'FAIL'}"); sys.exit(not good)
