"""Compiles a printed file for the card that is there and loads it; used by speed_fast.py, choose.py and model_fast.py."""
import ctypes, os, subprocess, tempfile, torch
hip = bool(torch.version.hip); ext = "hip" if hip else "cu"; D = tempfile.mkdtemp()
CC = [os.environ.get("HIPCC", "hipcc"), "-x", "hip", "--offload-arch=" + os.environ.get("ARCH", "gfx942"), "-fPIC", "-ffp-contract=off", "-fno-gpu-flush-denormals-to-zero"] if hip else [os.environ.get("NVCC", "nvcc"), "-x", "cu", "-Xcompiler", "-fPIC", "-fmad=false", "-ftz=false", "-prec-div=true", "-prec-sqrt=true"]
ASK = ": answer ( xr , yr , n )"
def copies(text):      # the kernel, one that counts how often it asks the exact function, one that marks these places instead of asking
    assert text.count(ASK) == 1; g = "hip" if hip else "cuda"
    c = text.replace(ASK, ": (atomicAdd(&LONGWAY, 1ull), answer) ( xr , yr , n )").replace('extern "C" __global__', '__device__ unsigned long long LONGWAY = 0;\nextern "C" __global__', 1) + f'\nextern "C" int longway(unsigned long long *q) {{ return (int){g}MemcpyFromSymbol(q, {"HIP_SYMBOL(LONGWAY)" if hip else "LONGWAY"}, 8); }}\n'
    return {"fast": text, "count": c, "mark": text.replace(ASK, ": (uint16_t)0x7fff")}
def load(texts):
    ps = []
    for n, t in texts.items(): open(f"{D}/{n}.{ext}", "w").write(t); ps.append(subprocess.Popen(CC + ["-std=c++17", "-O3", "-w", "-shared", "-o", f"{D}/{n}.so", f"{D}/{n}.{ext}"]))
    assert [p.wait() for p in ps] == [0] * len(ps); return {n: ctypes.CDLL(f"{D}/{n}.so") for n in texts}
def start(lib, x, y, R, C, K): z = torch.empty(R, C, dtype=torch.int16, device="cuda"); assert lib.start_all(*[ctypes.c_void_p(v.data_ptr()) for v in (x, y, z)], *[ctypes.c_uint64(v) for v in (R, C, K)]) == 0; return z
def nan(t): t = t.int(); return torch.where((t & 0x7fff) > 0x7f80, 0x7fc0, torch.where(t == -32768, 0, t & 0xffff))      # any NaN is one NaN, -0 is 0
def asked(lib): q = ctypes.c_uint64(0); assert lib.longway(ctypes.byref(q)) == 0; return q.value
