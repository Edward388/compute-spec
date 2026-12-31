"""The ways to finish what fp64 did not decide, against the exact routine for every output, bit for bit (the sign of 0 too).
usage: test_list.py cpu|cuda
On a GPU also: lists too short on purpose (1, 10: the overflow way must do the rest); nothing undecided at all; and the overflow way switched off: the different answers
and the count of what was left out must both show it."""
import sys, torch, cspec, same

dev = torch.device(sys.argv[1])
g = torch.Generator().manual_seed(5)
ok = True
H, M, N = 6, 40, 36


def numbers(kind, *s):
    r = lambda lo, hi: torch.randint(lo, hi, s, generator=g).double()
    if kind == "small integers":          # many sums exactly in the middle, many exactly 0
        return r(-9, 10).bfloat16()
    if kind == "weights of 8 bits":       # like softmax weights: few places, very different sizes
        return (r(128, 256) * 2.0 ** -r(8, 30)).bfloat16()
    if kind == "tiny":                    # results near and below the smallest numbers of bf16, both signs
        return (r(-255, 256) * 2.0 ** -r(68, 78)).bfloat16()
    if kind == "wide":
        return (r(-255, 256) * 2.0 ** r(-40, 41)).bfloat16()
    if kind == "all zero":                # +0 and -0
        return (r(0, 2) * -0.0).bfloat16()
    x = r(-255, 256).bfloat16()           # special values here and there
    x[torch.rand(s, generator=g) < .02] = float("inf")
    x[torch.rand(s, generator=g) < .01] = float("nan")
    return x


def beside_a_tie(K):
    """1 + 2^-8 or 1 + 2^-24 (halfway between two numbers of bf16, of fp32) and 2^-70 more or less, at random places: fp64 loses the 2^-70, so its sum alone gives the wrong neighbour."""
    X, W = torch.zeros(H, M, K, dtype=torch.float64), torch.zeros(H, N, K, dtype=torch.float64)
    p = torch.randperm(K, generator=g)[:3]
    sign = lambda *s: torch.randint(0, 2, s, generator=g).double() * 2 - 1
    X[:, :, p[0]] = 1; W[:, :, p[0]] = 1
    X[:, :, p[1]] = 1; W[:, :, p[1]] = 2.0 ** (-8 - 16 * torch.randint(0, 2, (H, N), generator=g).double()) * sign(H, N)
    X[:, :, p[2]] = 2.0 ** -35 * sign(H, M); W[:, :, p[2]] = 2.0 ** -35 * sign(H, N)
    return X.bfloat16(), W.bfloat16()


def product(kernel, X, W):
    if kernel == "exact_at":
        return same.fast(X, W).view(torch.int16).cpu()
    o = same.other(X, W, kernel, kernel == "s_bb32")
    return o.view(torch.int32 if kernel == "s_bb32" else torch.int16).cpu()


def reference(kernel, X, W):
    u = torch.arange(H * M * N, device=dev)
    q = same.again(kernel, X, W, u, True).cpu()
    if kernel != "s_bb32":
        q = torch.where(q >= 32768, q - 65536, q).to(torch.int16)
    return q.view(H, M, N)


def compare(what, kernel, broken=False, kinds=("small integers", "weights of 8 bits", "tiny", "wide", "special"), Ks=(1, 3, 17, 200)):
    global ok
    n = bad = 0
    same.settle()
    same.WAYS.clear()
    same.COUNT_ONE = True
    for kind in kinds:
        for K in Ks:
            X, W = beside_a_tie(K) if kind == "beside a tie" else (numbers(kind, H, M, K), numbers("small integers" if kind == "weights of 8 bits" else kind, H, N, K))
            X = (X.float() if kernel == "s_fb16" else X).to(dev)
            W = W.to(dev)
            a, b = product(kernel, X, W), reference(kernel, X, W)
            n += a.numel()
            bad += int((a != b).sum())
    want = len(kinds) * len(Ks) * H * M * N
    s = same.settle().get(kernel, "counted on the CPU")
    new, old = same.WAYS["one kernel"], same.WAYS["long way"]
    good = n == want and (bad > 0 if broken else bad == 0) and (new, old) == ((n, 0) if what.startswith("one kernel") else (0, n))
    ok &= good
    print(f"LIST {dev} {kernel:8} {what}: compared {n} / expected {want} / different {bad} | computed by the new kernel {new}, the old way {old} | [undecided, lists too short, most in one, not all computed] {s} | {'PASS' if good else 'FAIL'}{' (caught)' if broken and bad else ''}", flush=True)
    return s


for kernel in ("exact_at", "s_bb32", "s_fb16"):
    same.WAY.update(one=False)
    for e, tg in ((0, 0), (0, 1), (1, 1)):
        same.WAY.update(exact=bool(e), together=bool(tg), list=False)
        compare(f"no list, exact {e}, together {tg}", kernel)
    if dev.type == "cpu":
        continue
    if kernel != "s_fb16":
        same.WAY.update(one=True, exact=False, list=True)
        same.ONE_M = 1000
        kinds, Ks = ("small integers", "weights of 8 bits", "tiny", "wide", "special", "all zero", "beside a tie"), (3, 17, 200, 255, 256, 257, 300, 1029)
        s = compare("one kernel", kernel, kinds=kinds, Ks=Ks)
        most = len(kinds) * len(Ks) * H * M * N
        ok &= 0 < s[0] < most
        compare("one kernel, one product or two", kernel, kinds=kinds[:-1], Ks=(1, 2))
        same.FACTOR = 1e-3
        compare("one kernel, bound 1000 times too small", kernel, broken=True, kinds=("beside a tie",), Ks=Ks)
        same.FACTOR = 2.0 ** 80
        s = compare("one kernel, bound so large that all go the exact way", kernel, kinds=kinds, Ks=Ks)
        good = s[0] == most
        ok &= good
        print(f"LIST   went the exact way: {s[0]} of {most} | {'PASS' if good else 'FAIL'}")
        same.FACTOR = 1.0
    same.WAY.update(one=False, exact=False, list=True)
    compare("list", kernel)
    same.WAY.update(exact=True)
    compare("list, exact 1", kernel)
    if kernel != "s_fb16":
        s = compare("list, nothing undecided", kernel, kinds=("small integers",))
        ok &= s[0] == 0          # there really was nothing
    same.WAY.update(exact=False)
    for cap in (1, 10):
        same.CAP = cap
        s = compare(f"list of only {cap}", kernel)
        ok &= s[1] > 0 and s[3] == 0          # it really was too short, and nothing was left out
    if kernel == "s_bb32":
        same.WAY.update(scores=False)
        compare("list of only 10, no exactness test for the scores", kernel)
        same.CAP = 4096
        compare("list, no exactness test for the scores", kernel)
        same.CAP = 10
        same.WAY.update(scores=True)
    run = same.run
    same.run = lambda k, *a: None if k == "s_over" else run(k, *a)
    same.STRICT = False
    s = compare("list of only 10, overflow way switched off", kernel, broken=True)
    same.STRICT = True
    ok &= s[3] > 0          # the count shows it too
    same.run = run
    same.CAP = 4096
print("LIST", dev, "ALL PASS" if ok else "FAILED")
sys.exit(not ok)
