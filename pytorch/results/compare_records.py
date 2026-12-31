"""Every saved record against the public reference of the Xeon. usage: recs.py REFERENCE_FOLDER RECORD.json ..."""
import json, sys, hashlib
R = {}
for m in ("0.6b", "1.7b"):
    for a, s in (("1", ""), ("2", "-attention2")): R[m, a] = json.load(open(f"{sys.argv[1]}/qwen3-{m}{s}.json"))
for k, r in R.items(): print("REFERENCE", *k, "|", r["what"], "| operations", len(r["ops"]), "steps", len(r["steps"]))
for f in sys.argv[2:]:
    try: d = json.load(open(f))
    except Exception as e: print("UNREADABLE", f); continue
    n = f.split("/")[-1]; m = "0.6b" if n.startswith("q06") else "1.7b"; best = None
    for a in "12":
        r = R[m, a]; same = [sum(x == y for x, y in zip(d[k], r[k])) if len(d[k]) == len(r[k]) else -1 for k in ("ops", "steps", "texts")]
        if best is None or same[0] > best[1][0]: best = a, same, [len(r[k]) for k in ("ops", "steps", "texts")]
    a, s, w = best; print("RECORD", n, "|", d.get("what", "")[:90], "| version", a, "| the same: operations %d of %d, steps %d of %d, texts %d of %d" % (s[0], w[0], s[1], w[1], s[2], w[2]), "| ALL SAME" if s == w else "| DIFFERENT")
