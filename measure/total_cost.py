"""Total cost of one output with recomputation, by notes/recompute_rule.md. usage: total_cost.py PASSES POINTS EXTRA"""
import re, sys, collections
P = collections.defaultdict(list)
for l in open(sys.argv[1]):
    m = re.search(r"seed (\d) w (\d+) \| outputs (\d+) undecided (\d+) = .*?passes mean ([\d.]+) max (\d+) .*?recomputed (\d+) wrong (\d+)", l)
    if m: P[int(m[2])].append((int(m[4]) / int(m[3]), int(m[4]), float(m[5]), int(m[6]), int(m[8]), l.split()[1].split("-")[1] + " s" + m[1]))
A = {}
for f in sys.argv[2:]:
    for l in open(f):
        m = re.search(r"SYN3 (plain24|flag\d+|full\w*) S (\d) .*?delay ([\d.]+) area (\d+)", l)
        if m and "acc" not in l.split("|")[0]: k = (m[1], int(m[2])); A[k] = min(A.get(k, 9e99), float(m[3]) * int(m[4]))
print("undecided outputs computed again:", sum(x[1] for v in P.values() for x in v), "wrong:", sum(x[4] for v in P.values() for x in v), "runs per window", {w: len(v) for w, v in P.items()})
for S in (3, 2, 1):
    o = A["plain24", S]; best = {}
    for w in sorted(P):
        if ("flag%d" % w, S) not in A: continue
        at = A["flag%d" % w, S] / o; r = max(P[w]); mean = sum(x[1] * x[2] for x in P[w]) / sum(x[1] for x in P[w]); worst = max(x[2] for x in P[w] if x[1]); c = [at * (1 + x[0] * x[2]) for x in P[w]]; best[w] = at * (1 + r[0] * worst)
        print(f"stages {S} w {w} | unit {at:.4f} | undecided worst {100*r[0]:.4f} % | passes mean {mean:.3f}, worst run {worst:.3f}, max {max(x[3] for x in P[w])} | R = {worst*at:.2f} | total {best[w]:.4f} (runs {min(c):.4f} to {max(c):.4f})")
    b = min(best, key=best.get); print(f"  smallest: w {b};", ", ".join(f"w {w} +{100*(v/best[b]-1):.1f} %" for w, v in best.items() if w != b))
