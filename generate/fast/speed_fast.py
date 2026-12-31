"""Speed of five kernels on one card, same numbers, in turn: the printed fast and simple one, the fast (s_one) and simple one by hand, and the fp64 matrix product of the maker with exact repair; the first round is thrown away, then five;
middle, smallest, largest. Bits compared. How often each fast kernel asked its exact routine. usage: speed_fast.py FOLDER_WITH_fast.cu ANSWER.cu UNIT_FOLDER"""
import ctypes, hashlib, os, statistics, subprocess, sys, threading, time
here, ans, unit = [os.path.abspath(a) for a in sys.argv[1:4]]; sys.path[:0] = [unit, here]; import torch, cspec, same, hipcuda as H
I = ctypes.c_int; L = H.load({**H.copies(open(f"{here}/fast.{H.ext}").read()), "simple": open(os.path.splitext(ans)[0] + "." + H.ext).read()}); nan = H.nan
print("CARD", torch.cuda.get_device_name(0), "| torch", torch.__version__, "| CUDA", torch.version.cuda, "| HIP", torch.version.hip, flush=True); wrong = 0
def run(l, x, y, R, C, K): return H.start(L[l], x, y, R, C, K)
def hand(x, y, R, C, K, count=False):
    o = torch.empty(R, C, dtype=torch.bfloat16, device="cuda"); c = torch.zeros(2, dtype=torch.int32, device="cuda")
    same.run("s_one", (I(4 if count else 0), x, y, o, c, ctypes.c_double(1.0), I(R), I(C), I(K)), 256 * R * C, x.device); return (o.view(torch.int16), c.tolist()) if count else o.view(torch.int16)
def maker(x, y, R, C, K): n = R * C; return same.longer(x[None], y[None], torch.empty(n, dtype=torch.int32, device="cuda"), False, n, 1, R, C, K, cspec.C).reshape(R, C).view(torch.int16)      # assumes that this library adds the K products in some order; not covered by the proof
HAND = """#include <GG_runtime.h>
#define FN static __device__ inline
#include "unit.h"
extern "C" __global__ void hand(const u16 *x, const u16 *y, u16 *z, long N, int K, long n) { long c = (long)blockIdx.x * blockDim.x + threadIdx.x; if (c < n) z[c] = cell_exact(x + c / N * K, y + c % N * K, K); }
extern "C" int start_hand(const u16 *x, const u16 *y, u16 *z, long R, long C, int K) { hand<<<(unsigned)((R * C + 127) / 128), 128>>>(x, y, z, C, K, R * C); return GGGetLastError() != GGSuccess || GGDeviceSynchronize() != GGSuccess; }
"""; H.CC.append("-I" + unit); LH = H.load({"hand": HAND.replace("GG_runtime.h", "hip/hip_runtime.h" if H.hip else "cuda_runtime.h").replace("GG", "hip" if H.hip else "cuda")})["hand"]
def simple(x, y, R, C, K): z = torch.empty(R, C, dtype=torch.int16, device="cuda"); assert LH.start_hand(*[ctypes.c_void_p(v.data_ptr()) for v in (x, y, z)], *[ctypes.c_uint64(v) for v in (R, C, K)]) == 0; return z
class Watch(threading.Thread):      # reads the clock and the power every 10 ms while a kernel is timed; NVIDIA only
    def __init__(s):
        super().__init__(daemon=True); s.on, s.v, s.busy = False, [], False; s.n = n = ctypes.CDLL("libnvidia-ml.so.1"); s.h = ctypes.c_void_p(); u = str(torch.cuda.get_device_properties(0).uuid); u = u if u.startswith("GPU-") else "GPU-" + u
        assert n.nvmlInit_v2() == 0 and n.nvmlDeviceGetHandleByUUID(u.encode(), ctypes.byref(s.h)) == 0; m = ctypes.c_uint(); assert n.nvmlDeviceGetMaxClockInfo(s.h, 1, ctypes.byref(m)) == 0; s.most = m.value; s.start()
    def run(s):
        a, b, c = ctypes.c_uint(), ctypes.c_uint(), ctypes.c_ulonglong()
        while True:
            if s.on and s.n.nvmlDeviceGetClockInfo(s.h, 1, ctypes.byref(a)) == 0 and s.n.nvmlDeviceGetPowerUsage(s.h, ctypes.byref(b)) == 0 and s.n.nvmlDeviceGetCurrentClocksThrottleReasons(s.h, ctypes.byref(c)) == 0: s.v.append((s.on, a.value, b.value / 1000, c.value))
            time.sleep(0.01)
    def say(s, w):
        v = [q for q in s.v if q[0] == w]; f = lambda k: f"{min(q[k] for q in v):.0f} / {statistics.median(q[k] for q in v):.0f} / {max(q[k] for q in v):.0f}"
        return f"clock {f(1)} MHz of at most {s.most}, power {f(2)} W (smallest / middle / largest of {len(v)} readings), reasons for a lower clock {sorted(set(hex(q[3]) for q in v))}" if v else "clock and power: no reading"
WATCH = None if H.hip else Watch()
def parts(x, y, R, C, K):      # where the time of the maker's way goes: each part alone, waited for; the sum can be larger than the whole
    X, W = x[None], y[None]; n = R * C; o = torch.empty(n, dtype=torch.int32, device="cuda"); a, b = X.double(), W.double(); s = torch.bmm(a, b.transpose(1, 2)).contiguous(); g = (same.lengths(X, a), same.lengths(W, b)); u = same.places(X, W, same.WAY["exact"])
    f = {"bf16 to fp64": lambda: (X.double(), W.double()), "fp64 product of the maker": lambda: torch.bmm(a, b.transpose(1, 2)), "lengths for the bound": lambda: (same.lengths(X, a), same.lengths(W, b), same.places(X, W, same.WAY["exact"])), "deciding": lambda: same.run("s_dec", (s, *g, *u, o, I(R), I(C), I(K)), n, X.device), "the rest, exactly": lambda: same.listed("exact_at", X, W, o, 65536)}; r = {}
    for w, h in f.items():
        q = []
        for _ in range(12): torch.cuda.synchronize(); t = time.perf_counter(); h(); torch.cuda.synchronize(); q.append(time.perf_counter() - t)
        r[w] = statistics.median(q[2:]) * 1e3
    print(f"PARTS {R} x {C}, {K} products | the maker's way, ms: " + ", ".join(f"{w} {v:.4f}" for w, v in r.items()) + f" | together {sum(r.values()):.4f}")
def clock(): return "not read" if H.hip else subprocess.run(["nvidia-smi", "--query-gpu=clocks.sm,clocks.mem,temperature.gpu,utilization.gpu", "--format=csv,noheader"], capture_output=True, text=True).stdout.strip()
for R, C, K in ((1, 3072, 1024), (1, 151936, 1024), (1, 6144, 2048), (128, 2048, 2048), (64, 6144, 2048)):
    torch.manual_seed(1); x, y = [(torch.randn(n, K, device="cuda") * s).to(torch.bfloat16).contiguous() for n, s in ((R, 1.0), (C, 0.05))]; X, Y = x.view(torch.int16), y.view(torch.int16)
    ways = {"printed, fast": lambda: run("fast", X, Y, R, C, K), "by hand, fast (s_one)": lambda: hand(x, y, R, C, K), "printed, simple": lambda: run("simple", X, Y, R, C, K), "by hand, simple": lambda: simple(X, Y, R, C, K), "by hand, fp64 matrix product of the maker (torch.bmm: cuBLAS or rocBLAS), then exact": lambda: maker(x, y, R, C, K)}; q = {w: [] for w in ways}; out = {}; many = {}
    for k in range(6):
        for w, f in ways.items():
            torch.cuda.synchronize(); a = time.perf_counter()
            if w not in many: f(); torch.cuda.synchronize(); a = time.perf_counter(); f(); torch.cuda.synchronize(); many[w] = max(1, int(0.12 / (time.perf_counter() - a))); a = time.perf_counter()      # about 0.12 s a time, so that the clock can be read
            n = many[w]
            if WATCH and k: WATCH.on = w
            for _ in range(n): out[w] = f()
            torch.cuda.synchronize(); q[w].append((time.perf_counter() - a) / n)
            if WATCH: WATCH.on = False
    a = nan(out["printed, fast"])
    for w in ways: v = q[w][1:]; e = int((nan(out[w]) != a).sum()); wrong += e; print(f"SPEED {R} x {C}, {K} products | {w} | {statistics.median(v) * 1e3:.4f} ms ({min(v) * 1e3:.4f} to {max(v) * 1e3:.4f}) | places compared {R * C} different {e} | {many[w]} times in a row | {WATCH.say(w) if WATCH else 'clock not read'}")
    if WATCH: WATCH.v.clear()
    parts(x, y, R, C, K)
    b = H.asked(L["count"]); z = run("count", X, Y, R, C, K); c = H.asked(L["count"]) - b; h, hc = hand(x, y, R, C, K, True); wrong += int((z != out["printed, fast"]).sum()) + (hc[1] != R * C)
    m = (run("mark", X, Y, R, C, K) == 0x7fff).flatten().nonzero().flatten().tolist(); wrong += len(m) != c
    print(f"EXACT {R} x {C}, {K} products | the printed kernel asked the exact function for {c} of {R * C} places, the one by hand for {hc[0]} of {hc[1]} | their places {m if len(m) < 9 else len(m)} sha256 {hashlib.sha256(repr(m).encode()).hexdigest()[:16]} | clock, memory clock, temperature, use: {clock()}", flush=True)
print("SPEED DONE" if not wrong else "SPEED FAILED"); sys.exit(wrong > 0)
