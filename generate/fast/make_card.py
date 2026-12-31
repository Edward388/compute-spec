"""Chip card, the part "which kernel at which size": made from the measured lines of choose.py, nothing entered by hand. usage: make_card.py RECORD OUT.json
Both kernels are proved to give the same answer, so a bad choice costs time and never changes a bit. "no clear difference" takes the simple kernel, which needs no fp64.
pick(card, R, C, K): the measured size nearest to the asked one, in powers of two (places, then products)."""
import hashlib, json, math, re, sys
def pick(card, R, C, K):
    if not card["fp64"]: return "simple"
    d = lambda m: (abs(math.log2(R * C / (m["rows"] * m["cols"]))) + abs(math.log2(max(K, 1) / m["products"])), m["products"])
    return min(card["measured"], key=d)["take"]
def read(text):
    L = re.findall(r"^CHOICE (\d+) (\d+) (\d+) \| fast ([\d.]+) .*?\| simple ([\d.]+) .*?\| (fast|simple|no clear difference) \| compared (\d+) different (\d+)$", text, re.M)
    assert len(L) == 24 and all(int(l[6]) == int(l[0]) * int(l[1]) and l[7] == "0" for l in L) and re.search(r"^CHOICE DONE$", text, re.M), "the record is not whole, or bits differ"
    return {"card": re.search(r"^CHOICE CARD (.*)$", text, re.M)[1], "fp64": True, "record_sha256": hashlib.sha256(text.encode()).hexdigest(),
            "measured": [{"rows": int(a), "cols": int(b), "products": int(k), "fast_ms": float(f), "simple_ms": float(s), "take": "fast" if w == "fast" else "simple"} for a, b, k, f, s, w, _, _ in L]}
if __name__ == "__main__":
    c = read(open(sys.argv[1]).read()); assert all(pick(c, m["rows"], m["cols"], m["products"]) == m["take"] for m in c["measured"]) and pick({**c, "fp64": False}, 1, 1024, 1024) == "simple"
    json.dump(c, open(sys.argv[2], "w"), indent=1); print(c["card"], "| fast at", sum(m["take"] == "fast" for m in c["measured"]), "of", len(c["measured"]), "sizes | for 64 x 6144, 2048:", pick(c, 64, 6144, 2048))
