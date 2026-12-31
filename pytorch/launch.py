"""The ONLY place from which a kernel is started, on every card. test_many.py fails if another file starts one by itself."""
import ctypes, torch
def fits(n, b=256):
    """HIP counts the threads of a launch in 32 bits: beyond 2^32 an MI300X ran n mod 2^32 of them and reported success (measured December 30, 2026, HIP 7.2.53211). CUDA would take more; the limit is the same on every card."""
    if not 0 <= (n + b - 1) // b * b < 2 ** 32: raise OverflowError(f"{n} threads are too many for one launch: fewer than 2^32")
def launch(cu, f, q, n, b=256):
    """n threads in blocks of b; cu: the driver, f: the kernel, q: pointers to its arguments."""
    fits(n, b); r = cu.cuLaunchKernel(f, ctypes.c_uint((n + b - 1) // b), 1, 1, b, 1, 1, 0, ctypes.c_void_p(torch.cuda.current_stream().cuda_stream), q, None)
    if r: raise RuntimeError(f"the driver refused a launch of {n} threads: error {r}")
