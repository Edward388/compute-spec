"""The joined kernels with a bound made smaller, on inputs made to come near the bound (worst_joined.py), against the counts worked out beforehand without a card (worst_joined.txt). The bound of the fp32 stage and that of the fp64 stage are made smaller one at a time.
Kernels: j_lin (cell, cell64) and j_gate, which has a loop of its own. usage: JOINED_WIDE=2|3 test_worst.py"""
import collections, hashlib, sys, torch, cspec, same, joined
lib = cspec.install(); I = same.I; W = joined.WIDE; dev = "cuda"; data = open("worst_joined.txt", "rb").read(); L = data.decode().splitlines(); bad = n = 0; print("WORST way", W, "| expected counts, file", hashlib.sha256(data).hexdigest()[:16], "|", torch.cuda.get_device_name())
G = collections.defaultdict(list); X = {}
for l in L:
    q = l.split()
    if q[0] == "ROW": G[int(q[1]), int(q[2]), int(q[3])].append((int(q[4]), [tuple(map(int, p.split(":"))) for p in q[5:]]))
    elif int(q[1]) == W: X[int(q[2]), q[3], int(q[4])] = int(q[5])
i16 = lambda v: v - 65536 if v > 32767 else v; D = {}; one = torch.arange(65536, device=dev).to(torch.int16)
for (k, K, T), rows in G.items():
    w = torch.zeros(len(rows), K, dtype=torch.int16)
    for j, (_, r) in enumerate(rows): w[j, [i for i, _ in r]] = torch.tensor([i16(b) for _, b in r], dtype=torch.int16)
    x = torch.ones(1, K, dtype=torch.bfloat16, device=dev); c = torch.zeros(len(rows), K, dtype=torch.bfloat16, device=dev); c[:, 0] = 1
    D[k, K, T] = x, w.to(dev).view(torch.bfloat16).contiguous(), c, torch.tensor([i16(a) for a, _ in rows], dtype=torch.int16, device=dev)
    e = cspec.exact_all(x, D[k, K, T][1]).to(torch.int16).view(-1); bad += int((e != D[k, K, T][3]).sum())
print("WORST answers of the file against the exact routine of the card:", sum(len(r) for r in G.values()), "different", bad)
K0 = joined.K; B32, B64 = "double e = 1.01 * (double)(HOPS(K, T) + 4) * 0x1p-24", "HOPS(K, T), 1.0,"; assert K0.count(B32) == 1 and K0.count(B64) == 3      # cell64, j_gate, and its text once more in j_ngate
for (stage, f, k), want in X.items():
    joined.K = K0 if f == "1.0" else K0.replace(B32, B32.replace("1.01", f + " * 1.01")) if stage == 32 else K0.replace(B64, f"HOPS(K, T), {f},"); joined._g = None if (stage, f) != globals().get("last") else joined._g; last = stage, f; got = {"lin": 0, "gate": 0}; m = 0
    for (k2, K, T), (x, w, c, a) in D.items():
        if k2 != k: continue
        z = torch.zeros(2, dtype=torch.int32, device=dev); m += len(w)
        o = torch.zeros(len(w), dtype=torch.bfloat16, device=dev); joined.run_rows("j_lin", (x, w, o, I(K), z), len(w), T); got["lin"] += int((o.view(torch.int16) != a).sum())
        o = torch.zeros(len(w), dtype=torch.bfloat16, device=dev); joined.run_rows("j_gate", (x, w, c, one, o, I(K), z), len(w), T); got["gate"] += int((o.view(torch.int16) != a).sum())
    ok = got["lin"] == got["gate"] == want and m == 80; bad += not ok; n += 1; print(f"WORST way {W}, bound of the fp{stage} stage times {f}, inputs against fp{32 if k == 24 else 64}: wrong {got['lin']} (j_lin), {got['gate']} (j_gate) of {m}, expected {want} | {'PASS' if ok else 'FAIL'}", flush=True)
bad += n != (12 if W == 2 else 24); print("WORST", "ALL PASSED" if not bad else f"FAILED {bad}", "| lines", n); sys.exit(bad > 0)
