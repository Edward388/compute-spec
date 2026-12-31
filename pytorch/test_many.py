"""Products with so many outputs that one launch cannot hold them: 256 threads for each output, and HIP counts threads in 32 bits. usage: test_many.py      needs a GPU and CSPEC_FAST=1 CSPEC_SAME=all
Every result against the way without 256 threads for an output (fp64 first, then a list)."""
import sys, torch, cspec, same
g = torch.Generator().manual_seed(8); bad = 0; same.COUNT_ONE = True; same.ONE_M = 1 << 30; border = 2 ** 24
def say(what, ok, more=""):
    global bad
    bad += not ok; print(f"MANY {what}: {more} {'PASS' if ok else 'FAIL'}", flush=True)
num = lambda *s: (torch.randn(*s, generator=g) * 3).bfloat16().cuda()
def compare(what, X, W, limit=None, flip=False):
    n = X.shape[0] * X.shape[1] * W.shape[1]
    for kind, f, v in (("bf16", same.fast, torch.int16), ("fp32", lambda a, b: same.other(a, b, "s_bb32", True), torch.int32)):
        same.settle(); same.WAYS.clear(); same.MOST = limit; same.WAY["one"] = True; o = f(X, W).view(v); same.settle(); new = same.WAYS["one kernel"]; same.MOST = None; same.WAY["one"] = False; e = f(X, W).view(v); same.settle(); same.WAY["one"] = True
        if flip: o.view(-1)[n - 1] ^= 1
        d = (o != e).view(-1); k = int(d.sum()); first = int(d.nonzero()[0]) if 0 < k < 10 ** 6 else int(d.int().argmax()) if k else None
        say(f"{what}, {kind}", new == n and k == (1 if flip else 0), f"outputs {n:,}, by the new kernel {new:,}, different {k:,}" + (f", first {first:,}" if k else "") + (" (one bit changed on purpose)" if flip else ""))
compare("a whole text at lm_head, 512 x 151,936", num(1, 512, 8), num(1, 151936, 8))
compare("one output below the border", num(1, 1, 8), num(1, border - 1, 8)); compare("two rows, just over the border together", num(1, 2, 8), num(1, border // 2, 8))
X, W = num(3, 37, 24), num(3, 41, 24)
for limit in (41, 100, 1517, 4550, 4551): compare(f"3 heads of 37 x 41, at most {limit} outputs in a launch", X, W, limit)
compare("a changed bit is noticed", X, W, 100, True)
same.MOST = 10; x = torch.randn(64, 300, generator=g).cuda(); a = same.mean(x, -1); s = same.softmax16(x); same.MOST = None; say("mean and softmax of more rows than one launch holds", torch.equal(a, same.mean(x, -1)) and torch.equal(s.view(torch.int16), same.softmax16(x).view(torch.int16)), "64 rows, limit 10")
cspec.fits(2 ** 32 - 256); t = torch.zeros(1, device="cuda")      # every program with kernels has its own way to the driver: each has to refuse
for what, f in (("cspec, linear layers", lambda n: cspec.Gpu().run("rows", (t, t, cspec.I(1)), n)), ("same, everything else", lambda n: same.run("s_fun", (cspec.I(0), t, t), n, t.device)), ("same, launched as before", lambda n: same._g.once("s_fun", (cspec.I(0), t, t), n))):
    try: f(2 ** 32 - 255); r = "no error"
    except OverflowError as e: r = str(e)
    say(f"too many threads stop with an error, {what}", "2^32" in r, r)
import glob, os, re; own = os.path.dirname(os.path.abspath(__file__)) + "/"; files = [f for f in glob.glob(own + "**/*.py", recursive=True)]; at = sorted(f[len(own):] for f in files for _ in re.findall(r"LaunchKernel\w*\(", open(f).read())); say("one place in all files starts kernels", at == ["launch.py"] and len(files) > 10, f"{len(files)} files, started from {at}")
print(f"MANY {torch.cuda.get_device_name()} {'ALL PASS' if not bad else 'FAIL'}"); sys.exit(bool(bad))
