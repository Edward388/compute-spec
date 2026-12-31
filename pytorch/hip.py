"""AMD cards, through ROCm. NOT RUN YET on a card: we have had none. All kernels are compiled for AMD cards by HIP's own run-time compiler (hip_compile.py), which needs no card.
The same text as for the CPU and for NVIDIA. What has to be so for the bits to be the same: no fast-math, a*b+c never joined, subnormal numbers kept."""
import ctypes, glob, os, torch
V, C, N = ctypes.c_void_p, ctypes.c_char_p, ctypes.c_size_t
def library(name):
    """the copy that PyTorch itself has loaded, if there is one (a second copy would not know PyTorch's streams and memory); else the one beside PyTorch; else the system's"""
    try: seen = sorted({l.split()[-1] for l in open("/proc/self/maps") if f"/lib{name}.so" in l})
    except OSError: seen = []
    return ctypes.CDLL((seen + sorted(glob.glob(os.path.join(os.path.dirname(torch.__file__), "lib", f"lib{name}.so*"))) + [f"lib{name}.so"])[0])
class Names:
    """the three driver calls cspec.py uses, under the names of HIP"""
    def __init__(s): h = library("amdhip64"); s.cuModuleLoadData, s.cuModuleGetFunction, s.cuLaunchKernel = h.hipModuleLoadData, h.hipModuleGetFunction, h.hipModuleLaunchKernel
def translate(text, heads, arch, define=(), more=()):
    """text: the kernels. heads: {name: text}. Gives the code for one kind of card, for example gfx942 (MI300X)."""
    rt = library("hiprtc"); pr, n = V(), N(); k = len(heads); o = [b"--offload-arch=" + arch.encode(), b"-O3", b"-std=c++20", b"-ffp-contract=off", b"-fno-fast-math", b"-fno-gpu-flush-denormals-to-zero", *define, *more]
    def ok(r, what):
        if r: raise RuntimeError(f"HIP compiler: {what}, error {r}")
    ok(rt.hiprtcCreateProgram(ctypes.byref(pr), text.encode(), b"cspec.cu", k, (C * k)(*[v.encode() for v in heads.values()]), (C * k)(*[v.encode() for v in heads])), "program"); r = rt.hiprtcCompileProgram(pr, len(o), (C * len(o))(*o))
    if r: rt.hiprtcGetProgramLogSize(pr, ctypes.byref(n)); b = ctypes.create_string_buffer(n.value + 1); rt.hiprtcGetProgramLog(pr, b); raise RuntimeError(f"HIP compiler, {arch}, error {r}\n" + b.value.decode()[:4000])
    ok(rt.hiprtcGetCodeSize(pr, ctypes.byref(n)), "code"); b = ctypes.create_string_buffer(n.value); ok(rt.hiprtcGetCode(pr, b), "code"); return b
def load(g, text, heads, names, define=()):
    """compile, load, and fill g.cu and g.f"""
    torch.zeros(1, device="cuda"); arch = getattr(torch.cuda.get_device_properties(0), "gcnArchName", None)
    if not arch: raise RuntimeError("PyTorch does not tell the kind of this AMD card (gcnArchName)")
    b = translate(text, heads, arch, define); g.cu = Names(); m = V(); r = g.cu.cuModuleLoadData(ctypes.byref(m), b); g.f = {}; g.keep = b
    if r: raise RuntimeError(f"HIP: load, error {r}")
    for z in names:
        f = V(); r = g.cu.cuModuleGetFunction(ctypes.byref(f), m, z.encode()); g.f[z] = f
        if r: raise RuntimeError(f"HIP: kernel {z}, error {r}")
