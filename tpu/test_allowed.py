"""Every entry of moves.py on floating-point numbers and on whole numbers with the same bits: equal? And do operations that change bits get noticed? usage: test_allowed.py [OUT.md]"""
import sys, torch, numpy as np
from moves import MOVES
r = np.random.default_rng(11); S = np.array([0, 1 << 31, 1, 0x80000001, 0x7fffff, 0x800000, 0x7f7fffff, 0x7f800000, 0xff800000, 0x7fc00000, 0xffc00000, 0x7f800001, 0xff812345, 0xffffffff], np.uint32)
D = {torch.bfloat16: torch.from_numpy(np.arange(65536, dtype=np.uint16).view(np.int16).copy()), torch.float32: torch.from_numpy(np.concatenate([np.repeat(S, 1000), r.integers(0, 1 << 32, 65536 - 14000, dtype=np.uint64).astype(np.uint32)]).view(np.int32).copy())}
def count(f):
    n = d = 0
    for dt, b in D.items(): x, y = f(b.view(dt)), f(b); assert x.dtype == dt and x.shape == y.shape; n += x.numel(); d += int((x.contiguous().view(b.dtype) != y.contiguous()).sum())
    return n, d
rows = [(k, why, *count(f)) for k, (why, f) in MOVES.items()]; bad = [r for r in rows if r[3] or r[2] < 400]
for k, why, n, d in rows: print(f"ALLOWED {'keeps every bit' if not d else 'CHANGES BITS'} | {k} | compared {n:,} | different {d}")
spoil = {"x + 0": lambda x: x + 0 if x.is_floating_point() else x, "through fp32 and bf16": lambda x: x.double().to(x.dtype) if x.is_floating_point() else x, "one bit": lambda x: x if not x.is_floating_point() else torch.cat([x[:-1], -x[-1:]])}; seen = sum(count(f)[1] > 0 for f in spoil.values())
print(f"ALLOWED operations {len(rows)} / expected {len(MOVES)} | changing bits {len(bad)} | operations that do change bits, noticed {seen} of {len(spoil)} | {'PASS' if not bad and seen == len(spoil) else 'FAIL'}")
if len(sys.argv) > 1: open(sys.argv[1], "w").write("# Operations opened in the whole-number model: they only move bits\n\nWritten by tpu/test_allowed.py from tpu/moves.py. bf16: all 65,536 patterns; fp32: 65,536 patterns with zeros, subnormals, infinities and NaN of several kinds. PyTorch " + torch.__version__ + ", CPU.\nOpened only when the type of the numbers stays the same. While the hash of a result is read, also `view.dtype` to bytes.\n\n| operation | why the bits stay | compared | different |\n|---|---|---|---|\n" + "".join(f"| `{k}` | {w} | {n:,} | {d} |\n" for k, w, n, d in rows))
sys.exit(bool(bad) or seen != len(spoil))
