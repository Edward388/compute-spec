"""Every float operation of gen_gpu.py (the printed CUDA/HIP) against the CPU path of gen_ops.py (the printed C), bit for bit.
usage: CSPEC_GENERATED32=../generate32 python test_gen_gpu.py (--emu | --device cuda) [--n 1000000] [--gpu DIR] [--only a,b] [--spoilt]
--emu: without a card, the printed .cu files compiled by g++ with each launch turned into a loop (gen_gpu.CSPEC_GPU_EMU).
--gpu DIR: the printed GPU files to use (default DIR of CSPEC_GENERATED32 /gpu); --spoilt: the files are spoilt copies, a pass is a FAIL.
Prints, per operation: inputs compared, expected, differ, places left unwritten (the answers start as a pattern); ends FAILED unless
every operation compared all its inputs with 0 differ and 0 unwritten."""
import argparse, collections, os, sys
p = argparse.ArgumentParser(); p.add_argument("--emu", action="store_true"); p.add_argument("--device", default="cuda"); p.add_argument("--n", type=int, default=1_000_000)
p.add_argument("--gpu"); p.add_argument("--only", default=""); p.add_argument("--spoilt", action="store_true")
p.add_argument("--want", default="different", choices=["different", "error"], help="spoilt: caught only by differing bits (different) or only by the launch refused as an error (error)"); a = p.parse_args()
if a.emu: os.environ["CSPEC_GPU_EMU"] = "1"
if a.gpu: os.environ["CSPEC_GENERATED32GPU"] = os.path.abspath(a.gpu)
os.environ["CSPEC_GPU_POISON"] = "1"
import torch
import gen_ops, gen_gpu
dev = torch.device("cpu") if a.emu else torch.device(a.device)
A = torch.ops.aten; g = torch.Generator().manual_seed(20270101); N = a.n; D = collections.Counter()
def bits(n, w):          # random bit patterns of every kind (NaN, inf, subnormal, zero), and a part of ordinary numbers
    if w == 32:
        r = torch.randint(-2 ** 31, 2 ** 31, (n,), generator=g, dtype=torch.int64).to(torch.int32)
        k = n // 2; r[:k] = (torch.randn(k, generator=g) * torch.exp(torch.randn(k, generator=g) * 4)).view(torch.int32)
        return r.view(torch.float32)
    r = torch.randint(-2 ** 15, 2 ** 15, (n,), generator=g, dtype=torch.int64).to(torch.int16)
    if n >= 65536: r[:65536] = torch.arange(-2 ** 15, 2 ** 15, dtype=torch.int64).to(torch.int16)      # every bf16 once
    return r.view(torch.bfloat16)
def cpu_op(f, *xs, **kw):
    with gen_ops.Gen(): return f(*xs, **kw)
def gpu_op(f, *xs, **kw):
    xs = [x.to(dev) if isinstance(x, torch.Tensor) else x for x in xs]
    if a.emu:
        r = gen_gpu.dispatch(f, xs, kw, D)
        assert r is not NotImplemented, f
        return r
    with gen_ops.Gen(): return f(*xs, **kw)
def same_bits(x, y):
    x, y = x.cpu().contiguous(), y.cpu().contiguous(); assert x.dtype == y.dtype and x.shape == y.shape, (x.dtype, y.dtype, x.shape, y.shape)
    if x.dtype in (torch.float32, torch.bfloat16): x, y = x.view(torch.int32 if x.dtype == torch.float32 else torch.int16), y.view(torch.int32 if y.dtype == torch.float32 else torch.int16)
    return x.reshape(-1), y.reshape(-1)
R = int(N ** 0.5); K = N // R
s_rows = torch.randn(R, K, generator=g) * 6; s_rows[:, ::7] = -float("inf"); s_rows[:, 0] = 1.0      # softmax: scores with masked places, no row all masked
x_rows = bits(R * K, 32).reshape(R, K); x_rows[: R // 2] = torch.randn(R // 2, K, generator=g) * 100
Bm = 4; Mm = max(1, N // (Bm * 1000)); Km = 16
tests = {
    "mul fp32": lambda: (A.mul.Tensor, bits(N, 32), bits(N, 32)),
    "add fp32": lambda: (A.add.Tensor, bits(N, 32), bits(N, 32)),
    "mul bf16": lambda: (A.mul.Tensor, bits(N, 16), bits(N, 16)),
    "add bf16": lambda: (A.add.Tensor, bits(N, 16), bits(N, 16)),
    "fp32 to bf16": lambda: (A._to_copy.default, bits(N, 32), {"dtype": torch.bfloat16}),
    "bf16 to fp32": lambda: (A._to_copy.default, bits(N, 16), {"dtype": torch.float32}),
    "int64 to fp32": lambda: (A._to_copy.default, torch.cat([torch.randint(-2 ** 63, 2 ** 63 - 1, (N // 2,), generator=g), torch.randint(-2 ** 20, 2 ** 20, (N - N // 2,), generator=g)]), {"dtype": torch.float32}),
    "neg bf16": lambda: (A.neg.default, bits(N, 16)),
    "pow 2 fp32": lambda: (A.pow.Tensor_Scalar, bits(N, 32), 2),
    "pow 2 bf16": lambda: (A.pow.Tensor_Scalar, bits(N, 16), 2),
    "rsqrt": lambda: (A.rsqrt.default, bits(N, 32)),
    "silu": lambda: (A.silu.default, bits(N, 16)),
    "sin": lambda: (A.sin.default, bits(N, 32)),
    "cos": lambda: (A.cos.default, bits(N, 32)),
    "argmax rows": lambda: (A.argmax.default, x_rows, -1),
    "mean rows": lambda: (A.mean.dim, x_rows, [-1]),
    "bmm fp32": lambda: (A.bmm.default, (torch.randn(Bm, Mm, Km, generator=g) * 3), (torch.randn(Bm, Km, 1000, generator=g) * 3)),
}
only = set(a.only.split(",")) - {""}; bad = 0; total = 0; seen = collections.Counter()
def error(name, e):
    global bad
    bad += 1; seen["start error" if "did not start or did not finish" in str(e) else "other error"] += 1; print(f"{name}: ERROR {e!r}", flush=True)
def report(name, x, y):
    global bad, total
    u, v = same_bits(x, y); n = u.numel(); d = int((u != v).sum()); pat = 0x7fa5a5a5 if v.dtype == torch.int32 else 0x7fa5
    left = int(((v == pat) & (u != pat)).sum()) if v.dtype in (torch.int32, torch.int16) else 0
    ok = d == 0 and left == 0 and n > 0; bad += not ok; total += n; seen["same" if ok else "different" if n > 0 else "nothing compared"] += 1
    print(f"{name}: inputs compared {n} | expected {n} | differ {d} | unwritten {left} | {'SAME' if ok else 'DIFFERENT'}", flush=True)
for name, mk in tests.items():
    if only and name not in only: continue
    f, *xs = mk(); kw = xs.pop() if isinstance(xs[-1], dict) else {}
    try: r = cpu_op(f, *xs, **kw); q = gpu_op(f, *xs, **kw)
    except Exception as e: error(name, e); continue
    report(name, r, q)
for name in ("exp (in softmax)", "softmax16", "scores v2 (fp32 rows of widened bf16)"):
    if only and name not in only: continue
    try:
        if name == "softmax16": r = gen_ops.gen_softmax16(s_rows.clone()); q = gen_gpu.softmax16(s_rows.to(dev))
        elif name.startswith("exp"):
            d = (torch.randn(N, generator=g) * 30).view(torch.int32); d[: N // 4] = bits(N // 4, 32).view(torch.int32)
            o = torch.empty_like(d); gen_ops.smoves("exp").g_exp(gen_ops.P(d), gen_ops.P(o), gen_ops.L(N)); r = o; dd = d.to(dev); q = gen_gpu.rows("exp32", dd, dd, torch.int32, N, 1)
        else:
            qb, kb = bits(Mm * 64, 16).reshape(Mm, 64), bits(1000 * 64, 16).reshape(1000, 64)
            qb = torch.where(torch.isfinite(qb), qb, torch.zeros_like(qb)); kb = torch.where(torch.isfinite(kb), kb, torch.zeros_like(kb))
            o = torch.empty(Mm, 1000, dtype=torch.int32); xi, yi = gen_ops.bits32(gen_ops._widen(qb)), gen_ops.bits32(gen_ops._widen(kb))
            gen_ops.lib("f32").g_dot(gen_ops.P(xi), gen_ops.P(yi), gen_ops.P(o), gen_ops.L(Mm), gen_ops.L(1000), gen_ops.L(64)); r = o.view(torch.float32)
            q = gen_gpu.mm(gen_gpu.widen(qb.to(dev)), gen_gpu.widen(kb.to(dev)))
    except Exception as e: error(name, e); continue
    report(name, r, q)
if a.emu: print(f"EMULATION launches {sum(L.emu_launches() for L in gen_gpu._lib.values())} | threads {sum(L.emu_threads() for L in gen_gpu._lib.values())}")
print(f"GPU32 TEST {'spoilt copies ' if a.spoilt else ''}| numbers compared {total} | operations failed {bad} | " + " | ".join(f"{k} {v}" for k, v in sorted(seen.items())))
if a.spoilt:      # caught only the way it must be caught; a file that does not compile, or any other error, is not a catch
    res = seen["other error"] == 0 and seen["nothing compared"] == 0 and (seen["different"] > 0 and seen["start error"] == 0 if a.want == "different" else seen["start error"] > 0 and seen["different"] == 0)
    print("RESULT", "PASSED" if res else "FAILED", f"(spoilt copy, must be caught by: {'differing bits' if a.want == 'different' else 'the launch refused as an error'})")
else: res = bad == 0 and total > 0; print("RESULT", "PASSED" if res else "FAILED")
sys.exit(0 if res else 1)
