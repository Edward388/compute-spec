"""Compares records of bits.py. usage: same_files.py FIRST.json OTHER.json ...
Every operation, every step of the generation, every text. The expected number is that of the first file."""
import json, sys

files = sys.argv[1:]
first = json.load(open(files[0]))
ok = len(files) > 1 and len(first["ops"]) > 1000 and len(first["steps"]) > 0
print(f"FILES reference {files[0].split('/')[-1]}: operations {len(first['ops'])}, steps {len(first['steps'])}, texts {len(first['texts'])} | {first['what']}")
for f in files[1:]:
    d = json.load(open(f))
    line = []
    good = d["model"] == first["model"]
    for k in ("ops", "steps", "texts"):
        a, b = first[k], d[k]
        n = sum(x == y for x, y in zip(a, b))
        good &= n == len(a) == len(b)
        line.append(f"{k} the same {n} of {len(a)}")
        if k == "ops" and n < len(a):
            i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
            line.append(f"first different: operation {i} {a[i][:2] if i < len(a) else ''}")
    ok &= good
    print(f"FILES {f.split('/')[-1]}: {', '.join(line)} | {d['what']} | {d.get('setting', 'setting not recorded')} | {'SAME' if good else 'DIFFERENT'}")
print("FILES", "ALL SAME" if ok else "NOT ALL SAME")
sys.exit(not ok)
