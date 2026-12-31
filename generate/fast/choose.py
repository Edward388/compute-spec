"""Which of the two printed kernels is the faster one at which size, measured on this card; both are proved, so the choice cannot change an answer. Bits compared at every size.
usage: choose.py FOLDER ANSWER.cu        lines: CHOICE rows cols products | fast ms | simple ms | faster"""
import os, statistics, sys, time
here, ans = [os.path.abspath(a) for a in sys.argv[1:3]]; sys.path.insert(0, here); import torch, hipcuda as H
L = H.load({"fast": open(f"{here}/fast.{H.ext}").read(), "simple": open(os.path.splitext(ans)[0] + "." + H.ext).read()}); wrong = 0; print("CHOICE CARD", torch.cuda.get_device_name(0), flush=True)
for R, C in ((1, 1024), (1, 16384), (64, 4096)):
    for K in (16, 64, 128, 256, 512, 1024, 2048, 8192):
        torch.manual_seed(1); x, y = [(torch.randn(n, K, device="cuda") * s).to(torch.bfloat16).contiguous().view(torch.int16) for n, s in ((R, 1.0), (C, 0.05))]; q = {"fast": [], "simple": []}; z = {}; n = 20 if R * C * K < 3e7 else 1
        for _ in range(6):
            for w in q:
                torch.cuda.synchronize(); a = time.perf_counter()
                for _ in range(n): z[w] = H.start(L[w], x, y, R, C, K)
                torch.cuda.synchronize(); q[w].append((time.perf_counter() - a) / n * 1e3)
        d = int((H.nan(z["fast"]) != H.nan(z["simple"])).sum()); wrong += d; v = {w: q[w][1:] for w in q}; m = {w: statistics.median(v[w]) for w in v}
        a, b = sorted(m, key=m.get); sure = max(v[a]) < min(v[b])      # one is called faster only when its slowest run beats the other's fastest
        print(f"CHOICE {R} {C} {K} | " + " | ".join(f"{w} {m[w]:.4f} ({min(v[w]):.4f} to {max(v[w]):.4f})" for w in v) + f" | {a if sure else 'no clear difference'} | compared {R * C} different {d}", flush=True)
print("CHOICE DONE" if not wrong else "CHOICE FAILED"); sys.exit(wrong > 0)
