"""AMD cards, through ROCm. NOT RUN YET: we have had no such card. Written from the documentation of HIP; it may need changes. If you try it, please tell us either way.
The same text as for the CPU and for NVIDIA is compiled by HIP's run-time compiler. What has to be so for the bits to be the same: no fast-math, a*b+c never joined, subnormal numbers kept."""
import ctypes, torch
class Names:
    """the three driver calls cspec.py uses, under the names of HIP"""
    def __init__(s): h = ctypes.CDLL("libamdhip64.so"); s.cuModuleLoadData, s.cuModuleGetFunction, s.cuLaunchKernel = h.hipModuleLoadData, h.hipModuleGetFunction, h.hipModuleLaunchKernel
def load(g, text, heads, names, define=()):
    """text: the kernels. heads: {name: text}. Fills g.cu and g.f."""
    rt = ctypes.CDLL("libhiprtc.so"); V, C = ctypes.c_void_p, ctypes.c_char_p; pr, m, n = V(), V(), ctypes.c_size_t(); k = len(heads); g.cu = Names(); torch.zeros(1, device="cuda")
    o = [b"--offload-arch=" + torch.cuda.get_device_properties(0).gcnArchName.encode() if hasattr(torch.cuda.get_device_properties(0), "gcnArchName") else b"-O3", b"-O3", b"-std=c++20", b"-ffp-contract=off", b"-fno-fast-math", b"-fno-gpu-flush-denormals-to-zero", *define]
    def ok(r, what):
        if r: raise RuntimeError(f"HIP: {what}, error {r}")
    ok(rt.hiprtcCreateProgram(ctypes.byref(pr), text.encode(), b"cspec.cu", k, (C * k)(*[v.encode() for v in heads.values()]), (C * k)(*[v.encode() for v in heads])), "program"); r = rt.hiprtcCompileProgram(pr, len(o), (C * len(o))(*o))
    if r: rt.hiprtcGetProgramLogSize(pr, ctypes.byref(n)); b = ctypes.create_string_buffer(n.value); rt.hiprtcGetProgramLog(pr, b); raise RuntimeError(b.value.decode()[:3000])
    ok(rt.hiprtcGetCodeSize(pr, ctypes.byref(n)), "code"); b = ctypes.create_string_buffer(n.value); ok(rt.hiprtcGetCode(pr, b), "code"); ok(g.cu.cuModuleLoadData(ctypes.byref(m), b), "load"); g.f = {}
    for z in names: f = V(); ok(g.cu.cuModuleGetFunction(ctypes.byref(f), m, z.encode()), z); g.f[z] = f
