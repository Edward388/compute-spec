"""Small check of the Apple GPU through PyTorch MPS: are whole-number operations exact? Compared with numpy on the CPU.
PYTORCH_ENABLE_MPS_FALLBACK stays 0, so an operation MPS cannot do raises an error instead of running on the CPU in silence; every result is also checked to live on mps."""
import os, sys, numpy as np, torch
os.environ.setdefault("PYTORCH_ENABLE_MPS_FALLBACK", "0"); assert os.environ["PYTORCH_ENABLE_MPS_FALLBACK"] == "0"
assert torch.backends.mps.is_available(), "no MPS"; M = torch.device("mps"); rng = np.random.default_rng(1)
print("DEVICE", "mps", "| torch", torch.__version__, "| fallback", os.environ["PYTORCH_ENABLE_MPS_FALLBACK"])
tot = bad = 0; res = []
def check(name, f_t, f_n, *arrs):
    global tot, bad
    try:
        ts = [torch.from_numpy(a).to(M) for a in arrs]; r = f_t(*ts)
        if r.device.type != "mps": raise RuntimeError(f"result on {r.device}")
        got = r.cpu().numpy(); want = f_n(*arrs); n = want.size; d = int((got.astype(want.dtype) != want).sum()) if got.shape == want.shape else n
        tot += n; bad += d; res.append((name, n, d, "")); print(f"{name}: compared {n}, different {d}")
    except Exception as e:
        res.append((name, 0, 0, str(e).splitlines()[0][:150])); print(f"{name}: NOT POSSIBLE on mps: {str(e).splitlines()[0][:150]}")
N = 1 << 16
i32 = lambda: rng.integers(-2**31, 2**31, N, dtype=np.int64).astype(np.int32)
i64 = lambda: rng.integers(-2**63, 2**63 - 1, N, dtype=np.int64)
a, b = i32(), i32(); c, d = i64(), i64()
with np.errstate(over="ignore"):
    check("int32 add (with overflow)", lambda x, y: x + y, lambda x, y: (x.astype(np.int64) + y).astype(np.int32), a, b)
    check("int32 multiply (with overflow)", lambda x, y: x * y, lambda x, y: (x.astype(np.int64) * y).astype(np.int32), a, b)
    check("int64 add (with overflow)", lambda x, y: x + y, lambda x, y: x + y, c, d)
    check("int64 multiply (with overflow)", lambda x, y: x * y, lambda x, y: x * y, c, d)
    s = rng.integers(0, 32, N, dtype=np.int64).astype(np.int32)
    check("int32 shift left 0..31", lambda x, k: x << k, lambda x, k: (x.astype(np.int64) << k).astype(np.int32), a, s)
    check("int32 shift right (arithmetic) 0..31", lambda x, k: x >> k, lambda x, k: x >> k, a, s)
    s6 = rng.integers(0, 64, N, dtype=np.int64)
    check("int64 shift left 0..63", lambda x, k: x << k, lambda x, k: x << k, c, s6)
    check("int64 shift right 0..63", lambda x, k: x >> k, lambda x, k: x >> k, c, s6)
    check("int32 and / or / xor", lambda x, y: (x & y) ^ (x | y), lambda x, y: (x & y) ^ (x | y), a, b)
    check("int32 compare", lambda x, y: (x < y).to(torch.int32), lambda x, y: (x < y).astype(np.int32), a, b)
    check("int64 sum of 65,536 (with overflow)", lambda x: x.sum().reshape(1), lambda x: np.array([x.sum()], dtype=np.int64), c)
    A8 = rng.integers(-128, 128, (64, 4096), dtype=np.int64).astype(np.int8); B8 = rng.integers(-128, 128, (4096, 96), dtype=np.int64).astype(np.int8)
    ref = (A8.astype(np.int64) @ B8.astype(np.int64)).astype(np.int32)
    check("int8 x int8 matmul, int32 sums (torch._int_mm)", lambda x, y: torch._int_mm(x, y), lambda x, y: ref, A8, B8)
    check("int8 -> int32 then matmul in int32", lambda x, y: x.to(torch.int32) @ y.to(torch.int32), lambda x, y: ref, A8, B8)
    check("int32 matmul, large values (wraps)", lambda x, y: x @ y, lambda x, y: (x.astype(np.int64) @ y.astype(np.int64)).astype(np.int32), rng.integers(-2**20, 2**20, (32, 512), dtype=np.int64).astype(np.int32), rng.integers(-2**20, 2**20, (512, 48), dtype=np.int64).astype(np.int32))
    check("int64 matmul", lambda x, y: x @ y, lambda x, y: x @ y, rng.integers(-2**30, 2**30, (32, 512), dtype=np.int64), rng.integers(-2**30, 2**30, (512, 48), dtype=np.int64))
    check("fp64 tensor (expected: not possible)", lambda x: x * 2, lambda x: x * 2, rng.standard_normal(8))
# spoilt: must differ
try:
    x = torch.from_numpy(a).to(M); sp = (x + 1).cpu().numpy(); d_sp = int((sp != a).sum()); print(f"spoilt (every result plus 1): different {d_sp} of {N} (must be {N}) | {'PASS' if d_sp == N else 'FAIL'}")
except Exception as e: d_sp = -1; print("spoilt: error", e)
print(f"MPS_CHECK compared {tot}, different {bad}; not possible: {sum(1 for r in res if r[3])} of {len(res)}: {', '.join(r[0] for r in res if r[3])}")
