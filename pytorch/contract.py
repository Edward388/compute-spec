"""Are a*b+c left apart and subnormal numbers kept, in the options and in the machine code that this compiler makes? No card needed. usage (in pytorch/ of the kit, inside AMD's image): contract.py gfx942
Every kernel says in its descriptor how the card has to treat subnormal numbers (two bits for fp32, two for fp64; 3 = keep all). A small kernel a*b+c must become a product and a sum. Both questions are also asked with the wrong options, and must then find the fault."""
import ctypes, os, re, struct, subprocess, sys, tempfile, torch, cspec, hip, same
H = os.path.dirname(os.path.abspath(same.__file__)); R = lambda f: open(f"{H}/{f}").read(); arch = sys.argv[1]; bad = []
DUMP = next(p for p in ("/opt/rocm/llvm/bin/llvm-objdump", "/opt/rocm/lib/llvm/bin/llvm-objdump") if os.path.exists(p))
src = R("hip.py"); opts = [o for o in ("-ffp-contract=off", "-fno-fast-math", "-fno-gpu-flush-denormals-to-zero") if f'b"{o}"' in src]; print("CONTRACT options in hip.py:", *opts, "|", "PASS" if len(opts) == 3 else "FAIL"); bad += [1] * (len(opts) != 3)
v = ctypes.c_int(); v2 = ctypes.c_int(); hip.library("hiprtc").hiprtcVersion(ctypes.byref(v), ctypes.byref(v2)); print("CONTRACT compiler: hiprtc", v.value, v2.value, "| ROCm", open("/opt/rocm/.info/version").read().strip())
def elf(b):
    """every kernel descriptor (symbol NAME.kd, 64 bytes): the bits that say what happens to subnormal numbers"""
    off, = struct.unpack_from("<Q", b, 40); es, n, _ = struct.unpack_from("<HHH", b, 58); S = [struct.unpack_from("<IIQQQQIIQQ", b, off + i * es) for i in range(n)]; out = {}
    for s in S:
        if s[1] not in (2, 11): continue
        names = S[s[6]]
        for i in range(s[5] // 24):
            nm, info, oth, sec, val, size = struct.unpack_from("<IBBHQQ", b, s[4] + 24 * i); a = names[4] + nm; name = b[a:b.index(b"\0", a)].decode()
            if name.endswith(".kd"): t = S[sec]; r1, = struct.unpack_from("<I", b, t[4] + val - t[3] + 48); out[name[:-3]] = (r1 >> 16 & 3, r1 >> 18 & 3)
    return out
def code(b):
    with tempfile.NamedTemporaryFile(suffix=".co") as f: f.write(b); f.flush(); t = subprocess.run([DUMP, "-d", f.name], capture_output=True, text=True, check=True).stdout
    return re.findall(r"^\s+([vs]_[a-z0-9_]+)(.*?)(?://|$)", t, re.M)
FMA = lambda c, w: sum(bool(re.match(rf"v_(fma|fmac|fmaak|fmamk|mad|mac|madak|madmk)[a-z0-9_]*_f{w}", i)) for i, _ in c)
MODE = lambda c: [i + a.rstrip() for i, a in c if i.startswith("s_denorm_mode") or i.startswith("s_setreg") and "MODE" in a]
SMALL = """extern "C" __global__ void f32(float *o, const float *a) { o[0] = a[0] * a[1] + a[2]; } extern "C" __global__ void f64(double *o, const double *a) { o[0] = a[0] * a[1] + a[2]; }
extern "C" __global__ void w32(float *o, const float *a) { o[0] = fmaf(a[0], a[1], a[2]); } extern "C" __global__ void w64(double *o, const double *a) { o[0] = fma(a[0], a[1], a[2]); }"""
def small(more): b = hip.translate(SMALL, {}, arch, (), more).raw; c = code(b); return FMA(c, 32), FMA(c, 64), elf(b)
a, z, d = small(()); ok = (a, z) == (1, 1) and len(d) == 4 and set(d.values()) == {(3, 3)}; print(f"CONTRACT small kernels, our options: joined operations fp32 {a}, fp64 {z} (expected 1 and 1: only the fma that is written), subnormal numbers kept in {sum(x == (3, 3) for x in d.values())} of 4 |", "PASS" if ok else "FAIL"); bad += [1] * (not ok)
a, z, _ = small([b"-ffp-contract=fast"]); ok = a == z == 2; print(f"CONTRACT with -ffp-contract=fast on purpose: joined fp32 {a}, fp64 {z} (expected 2 and 2) |", "NOTICED, PASS" if ok else "FAIL"); bad += [1] * (not ok)
_, _, d = small([b"-fgpu-flush-denormals-to-zero"]); ok = len(d) == 4 and all(x[0] != 3 for x in d.values()); print(f"CONTRACT with -fgpu-flush-denormals-to-zero on purpose: fp32 not kept in {sum(x[0] != 3 for x in d.values())} of 4 |", "NOTICED, PASS" if ok else "FAIL"); bad += [1] * (not ok)
for what, text, heads, names, df in (("cspec", cspec.KERNELS, {"unit.h": R("unit.h")}, 5, []), ("cspec, any input", cspec.KERNELS, {"unit.h": R("unit.h")}, 5, [b"-DUNIT_ALL"]), ("same", same.K, {os.path.basename(f): R(f) for f in same.FILES}, len(same.KERNELS), [b"-DWIN=" + same.WINDOW.encode()])):
    b = hip.translate(text, heads, arch, df).raw; d = elf(b); c = code(b); j = code(hip.translate(text, heads, arch, df, [b"-ffp-contract=fast"]).raw); m = MODE(c); keep = sum(x == (3, 3) for x in d.values()); ok = len(d) == names == keep and not m
    print(f"CONTRACT {what}: {len(d)} kernels of {names}, subnormal numbers kept in {keep}, places that change this while running {len(m)}, {len(c)} instructions, joined fp32 {FMA(c, 32)} fp64 {FMA(c, 64)}; if joining were allowed {FMA(j, 32)} and {FMA(j, 64)} |", "PASS" if ok else "FAIL", *m[:3]); bad += [1] * (not ok)
print("CONTRACT", "ALL PASS" if not bad else "FAIL"); sys.exit(bool(bad))
