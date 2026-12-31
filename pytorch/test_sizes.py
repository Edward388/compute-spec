"""Sizes that do not fit into the 32-bit numbers of the kernels must stop with an error, never go on with a wrong number. No GPU: tensors of the device "meta" have a size and no memory, and the launch is replaced by one that only notes that it was reached.
usage: test_sizes.py [old]      old: with the integer type of before (cuts the size off silently), to see that this test notices it"""
import ctypes, sys, torch, cspec, same
B = 2 ** 31; OLD = len(sys.argv) > 1; reached = []
if OLD: same.I = cspec.I = ctypes.c_int; same.fits = cspec.fits = lambda n, *a: n
def note(k, args, n, dev=None): cspec.fits(n); reached.append((k, [a.value for a in args if isinstance(a, ctypes.c_int)]))
same.run = note; same.ones = lambda k, d: torch.empty(3, device="meta")
def meta(*s, t=torch.float32): return torch.empty(s, dtype=t, device="meta")
def listed(H, M, N): return lambda: same.listed("exact_at", meta(H, M, 8, t=torch.bfloat16), meta(H, N, 8, t=torch.bfloat16), meta(1, t=torch.int32), 65536)
W = same.WAY
def way(k, v, f):
    def g(): a = W[k]; W[k] = v; f(); W[k] = a
    return g
bad = [("mean of 2^31 numbers, new kernel", way("mean", True, lambda: same.mean(meta(1, B), -1))), ("mean of 2^31 numbers, old kernel", way("mean", False, lambda: same.mean(meta(1, B), -1))), ("mean of 2^31 - 1 numbers (K + 255 would not fit)", lambda: same.mean(meta(1, B - 1), -1)),
       ("mean of 2^32 + 5 numbers (5 after cutting off)", lambda: same.mean(meta(1, 2 * B + 5), -1)), ("list for 2^31 outputs", listed(1, 2 ** 16, 2 ** 15)), ("list for 46,341 x 46,341 outputs", listed(1, 46341, 46341)),
       ("a size of 2^31", lambda: cspec.I(B)), ("a size below -2^31", lambda: cspec.I(-B - 1)), ("a launch of 2^39 threads (2^31 blocks)", lambda: note("s_fun", (), 2 ** 39))]
good = [("mean of 2^31 - 256 numbers", lambda: same.mean(meta(1, B - 256), -1)), ("mean of 1,000 numbers", lambda: same.mean(meta(4, 1000), -1)), ("list for 2^31 - 2^16 outputs", listed(1, 2 ** 16, 2 ** 15 - 1)), ("a launch over all 2^32 numbers of fp32", lambda: note("s_fun", (), 2 ** 32))]
wrong = 0
for want, L in (("refused", bad), ("accepted", good)):
    for name, f in L:
        n = len(reached)
        try: f(); got = "accepted"
        except (OverflowError, AssertionError) as e: got = "refused"
        ok = got == want and (got == "refused") == (len(reached) == n or name.startswith("a size")) or (name.startswith("a size") and got == want); wrong += not ok; print(f"SIZES {'ok  ' if ok else 'BAD '} {name}: {got}, expected {want}; launches reached {len(reached) - n}")
print(f"SIZES {'old type' if OLD else 'now'}: compared {len(bad) + len(good)}, expected 13, mismatches {wrong}: {'PASS' if not wrong and len(bad) + len(good) == 13 else 'FAIL'}"); sys.exit(wrong != 0)
