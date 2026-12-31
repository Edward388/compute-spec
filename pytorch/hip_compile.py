"""Compile every kernel for AMD cards, without a card. usage: hip_compile.py [gfx942 gfx90a ...]     needs libhiprtc (ROCm). The program itself is not run: this says that the text compiles, not that it gives the same bits."""
import os, sys, torch, cspec, hip, same, joined, whole
H = os.path.dirname(os.path.abspath(same.__file__)); A = sys.argv[1:] or ["gfx90a", "gfx942"]; bad = 0; R = lambda f: open(f"{H}/{f}").read()
for a in A:
    for what, text, heads, names, d in (("cspec", cspec.KERNELS, {"unit.h": R("unit.h")}, ("first", "again", "exact", "exact_at", "rows"), []), ("cspec, any input", cspec.KERNELS, {"unit.h": R("unit.h")}, ("first", "again", "exact", "exact_at", "rows"), [b"-DUNIT_ALL"]), ("same", same.K, {os.path.basename(f): R(f) for f in same.FILES}, same.KERNELS, [b"-DWIN=" + same.WINDOW.encode()]), ("joined", joined.K, {os.path.basename(f): R(f) for f in same.FILES}, joined.NAMES, [b"-DWIN=" + same.WINDOW.encode()]), ("whole", whole.K, {os.path.basename(f): R(f) for f in same.FILES}, whole.NAMES, [b"-DWIN=" + same.WINDOW.encode()])):
        try: b = hip.translate(text, heads, a, d).raw; miss = [k for k in names if k.encode() + b".kd" not in b]; open(f"{os.environ.get('OUT', '/tmp')}/{a}_{what.replace(', ', '_').replace(' ', '_')}.co", "wb").write(b); print(f"HIP {a} {what}: {len(b)} bytes, kernels {len(names) - len(miss)} of {len(names)}", "PASS" if not miss else f"FAIL {miss}"); bad += bool(miss)
        except RuntimeError as e: bad += 1; print(f"HIP {a} {what}: FAIL\n{e}")
sys.exit(bad > 0)
