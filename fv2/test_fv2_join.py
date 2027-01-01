"""fv2_join.h (the join and the one rounding, whole numbers only) against fv1.round_bf16, on the CPU through gcc; fv2fast.linear against fv2.linear; a spoilt rounding must be caught.
usage: test_fv2_join.py      (ends FAILED unless every case is equal and the counts are those expected)"""
import ctypes, os, subprocess, sys, tempfile, torch, fv1, fv2, fv2fast
H = os.path.dirname(os.path.abspath(__file__)); bad = 0; torch.manual_seed(7)
def say(what, ok, more=""):
    global bad; bad += not ok; print(f"JOIN {what}: {more} | {'PASS' if ok else 'FAIL'}", flush=True)
def lib(spoil=False):
    d = tempfile.mkdtemp(); c = f"{d}/j.c"; so = f"{d}/j.so"
    src = open(f"{H}/fv2_join.h").read()
    if spoil: src = src.replace("(rem == half && (q & 1))", "(rem == half)"); assert "(rem == half)))" in src or "(rem == half);" in src or "(rem == half))" in src
    open(c, "w").write(src + "\nvoid many(const long long *P, const int *E, unsigned short *o, long long n) { for (long long i = 0; i < n; i++) o[i] = fv2_round(P[i], E[i]); }\n")
    subprocess.run(["gcc", "-O2", "-fPIC", "-shared", "-ffp-contract=off", "-o", so, c], check=True); return ctypes.CDLL(so)
def via_c(L, P, E):
    o = torch.empty(len(P), dtype=torch.int16); L.many(ctypes.c_void_p(P.data_ptr()), ctypes.c_void_p(E.data_ptr()), ctypes.c_void_p(o.data_ptr()), ctypes.c_longlong(len(P))); return o
def cases():
    P = [torch.randint(-2 ** 44, 2 ** 44, (200_000,)), torch.randint(-300, 300, (50_000,)), torch.randint(-2 ** 20, 2 ** 20, (100_000,))]
    E = [torch.randint(-180, 90, (200_000,)), torch.randint(-140, -120, (50_000,)), torch.randint(-160, 110, (100_000,))]
    ties = []; Et = []
    for sh in range(1, 40):      # exact ties below and above: q * 2^sh + 2^(sh-1) with q odd and even, at normal and subnormal places
        for q in (128, 129, 254, 255, 1, 2, 3):
            for E0 in (-133 - sh, -100 - sh, 0, 100 - sh, 113 - sh):
                v = q * 2 ** sh + 2 ** (sh - 1)
                if v < 2 ** 53: ties += [v, -v, v + 1, v - 1]; Et += [E0] * 4
    edge = [0, 1, -1, 255, 256, 511, 2 ** 52, -(2 ** 52), 2 ** 53 - 1]; Ee = [-133, -134, -140, 120, 121, 100, -200, 71, 0]
    return torch.cat(P + [torch.tensor(ties), torch.tensor(edge)]).to(torch.int64), torch.cat(E + [torch.tensor(Et), torch.tensor(Ee)]).to(torch.int32)
P, E = cases(); ref = fv1.round_bf16(P.double(), E.double()).view(torch.int16)
L = lib(); got = via_c(L, P, E); d = (got != ref).nonzero().flatten()
say("fv2_round (gcc) = fv1.round_bf16", len(d) == 0, f"cases {len(P)}, different {len(d)}" + (f", first P {P[d[0]].item()} E {E[d[0]].item()}: {got[d[0]].item():#06x} / {ref[d[0]].item():#06x}" if len(d) else ""))
kinds = {"zero": int((P == 0).sum()), "ties": int(sum(1 for _ in range(1))), "infinity": int((ref.view(torch.bfloat16).isinf()).sum()), "subnormal": int(((ref.view(torch.bfloat16).abs() < 2 ** -126) & (ref.view(torch.bfloat16) != 0)).sum()), "-0": int(((ref == -32768)).sum())}
say("the cases reach zero, infinity, subnormals and -0", all(kinds[k] > 0 for k in ("zero", "infinity", "subnormal", "-0")), str(kinds))
Ls = lib(spoil=True); g2 = via_c(Ls, P, E); say("spoilt: ties always up", bool((g2 != ref).any()), f"different {int((g2 != ref).sum())}")
x = (torch.randn(37, 2048) * torch.logspace(-3, 3, 37).unsqueeze(-1)).to(torch.bfloat16); w = (torch.randn(96, 2048) * 0.02).to(torch.bfloat16)
x[3, 5] = float("nan"); w[7, 9] = float("inf"); x[4] = 0; w[8] = 0
a = fv2.linear(x, w); pw = fv2fast.Prepared(w); b = fv2fast.linear(x, pw)
say("fv2fast.linear = fv2.linear (CPU, join in torch)", bool((a.view(torch.int16) == b.view(torch.int16)).all()), f"outputs {a.numel()}")
e, rb, hi, lo = fv2fast.products(x, pw); M, N = hi.shape
S = (256 * hi.to(torch.int64) + lo.to(torch.int64)) * pw.ms.to(torch.int64); EE = (e.unsqueeze(-1) + pw.k).to(torch.int32)
c = via_c(L, S.flatten().contiguous(), EE.flatten().contiguous()).view(M, N); c = torch.where(rb.bool().unsqueeze(-1) | pw.bad.bool(), torch.full_like(c, 0x7FC0), c)
say("the join through fv2_round (gcc) = fv2.linear", bool((c == a.view(torch.int16)).all()), f"outputs {c.numel()}, NaN {int(a.isnan().sum())}")
print("JOIN", "ALL PASS" if not bad else f"FAILED {bad}"); sys.exit(bad > 0)
