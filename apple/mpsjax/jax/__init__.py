"""A small stand-in for the part of JAX that tpu/whole.py and tpu/int_model.py use, computed with PyTorch on the Apple GPU (MPS).
whole.py and int_model.py stay unchanged; only `import jax` finds this folder first (JAXSITE). Whole numbers only, as on the TPU.
No silent CPU: PYTORCH_ENABLE_MPS_FALLBACK must be 0 (an operation MPS cannot do raises), and every result of an operation on our arrays is checked to be on MPS;
a result on the CPU is counted in CPU_RESULTS and the run prints it. Moving bits between the host and the GPU (np.asarray, jnp.asarray) is not computing and is not counted."""
import os, contextlib, numpy as _np, torch
assert os.environ.get("PYTORCH_ENABLE_MPS_FALLBACK", "0") == "0", "PYTORCH_ENABLE_MPS_FALLBACK must be 0"
os.environ["PYTORCH_ENABLE_MPS_FALLBACK"] = "0"; assert torch.backends.mps.is_available(), "no MPS"
DEV = torch.device("mps"); CPU_RESULTS = [0]; _HOST = [False]; __version__ = "mps-standin"
class DT:
    def __init__(self, t, name): self.t, self.name = t, name
    def __call__(self, v): return asarray(v, self)
    def __repr__(self): return self.name
int32, uint32, int8, int64, bool_ = DT(torch.int32, "int32"), DT(torch.int64, "uint32 (held in int64)"), DT(torch.int8, "int8"), DT(torch.int64, "int64"), DT(torch.bool, "bool")
def tdt(d):
    if d is None or isinstance(d, torch.dtype): return d
    if isinstance(d, DT): return d.t
    return {_np.dtype("int32"): torch.int32, _np.dtype("int8"): torch.int8, _np.dtype("int64"): torch.int64, _np.dtype("bool"): torch.bool, _np.dtype("uint32"): torch.int64}[_np.dtype(d)]
def _out(r):
    if isinstance(r, torch.Tensor):
        if r.device.type != "mps" and not _HOST[0]: CPU_RESULTS[0] += 1
    elif isinstance(r, (tuple, list)):
        for x in r: _out(x)
    return r
class At:
    def __init__(s, a, i): s.a, s.i = a, _idx(i)
    def add(s, v): b = s.a.clone(); b[s.i] = b[s.i] + v; return b
    def set(s, v): b = s.a.clone(); b[s.i] = v; return b
class _AtMaker:
    def __init__(s, a): s.a = a
    def __getitem__(s, i): return At(s.a, i)
def _idx(i):
    if isinstance(i, tuple): return tuple(_idx(j) for j in i)
    if isinstance(i, torch.Tensor):
        if i.dim() == 0 and i.dtype != torch.bool: return int(i)
        if i.dtype in (torch.int32, torch.int16, torch.int8): return i.long()
    if isinstance(i, slice) and i.step is not None and i.step < 0: raise IndexError("negative step")
    return i
class A(torch.Tensor):
    @classmethod
    def __torch_function__(cls, func, types, args=(), kwargs=None):
        r = super().__torch_function__(func, types, args, kwargs or {}); return _out(r) if func not in _MOVES_OUT else r
    @property
    def at(self): return _AtMaker(self)
    @property
    def size(self):      # numpy reads .size as the number of elements (JAX too); PyTorch calls .size(): this is both
        s = torch.Tensor.size(self); return _Size(s.numel(), s)
    def astype(self, d):
        if d is uint32: return (self.to(torch.int64) & 0xffffffff) if self.dtype in (torch.int32, torch.int64) else self.to(torch.int64)
        return self.to(tdt(d))
    def max(self, axis=None, keepdims=False):
        return torch.amax(self, dim=axis, keepdim=keepdims) if axis is not None else torch.amax(self)
    def min(self, axis=None, keepdims=False):
        return torch.amin(self, dim=axis, keepdim=keepdims) if axis is not None else torch.amin(self)
    def sum(self, axis=None, dtype=None, keepdims=False):
        return torch.sum(self, dim=axis, dtype=tdt(dtype), keepdim=keepdims) if axis is not None else torch.sum(self, dtype=tdt(dtype))
    def any(self, axis=None, keepdims=False):
        return torch.any(self, dim=axis, keepdim=keepdims) if axis is not None else torch.any(self)
    def __getitem__(self, i):
        if isinstance(i, slice) and i.step is not None and i.step < 0:
            assert i == slice(None, None, -1), i; return torch.flip(self, (0,))
        return super().__getitem__(_idx(i))
    def __array__(self, dtype=None, copy=None):
        _HOST[0] = True
        try: a = torch.Tensor.cpu(self).numpy()
        finally: _HOST[0] = False
        return a.astype(dtype) if dtype is not None else a
_U = [False]
class _Size(int):
    def __new__(c, n, s): o = int.__new__(c, n); o.s = s; return o
    def __call__(self, d=None): return self.s if d is None else self.s[d]
_MOVES_OUT = {torch.Tensor.cpu, torch.Tensor.numpy}
def asarray(v, dtype=None):
    d = tdt(dtype)
    if isinstance(v, torch.Tensor): t = v if v.device.type == "mps" else v.to(DEV); t = t.to(d) if d is not None else t
    else:
        a = _np.asarray(v)
        if d is None: d = {"i": torch.int32 if a.dtype.itemsize <= 4 else torch.int64, "u": torch.int64 if a.dtype.itemsize >= 4 else torch.int32, "b": torch.bool}.get(a.dtype.kind)
        assert d is not None, f"not a whole number: {a.dtype}"
        if a.dtype.kind in "iu" and d == torch.int32 and a.size and (a.min() < -2**31 or a.max() >= 2**31): a = a.astype(_np.int64).astype(_np.uint32).view(_np.int32)
        t = torch.as_tensor(_np.ascontiguousarray(a)).to(d).to(DEV)
    return t.as_subclass(A) if not isinstance(t, A) else t
class _Dev:
    def __init__(s, kind, platform): s.device_kind, s.platform = kind, platform
    def __repr__(s): return f"{s.platform}:{s.device_kind}"
_GPU = _Dev(os.environ.get("MPS_NAME", "Apple GPU (MPS)"), "mps"); _CPU = _Dev("cpu", "cpu")
def devices(backend=None): return [_CPU] if backend == "cpu" else [_GPU]
def local_devices(backend=None): return devices(backend)
@contextlib.contextmanager
def default_device(d):
    if d is _CPU: raise RuntimeError("asked to compute on the CPU: not allowed in the Apple GPU run")
    yield
def jit(f=None, **kw): return f if f is not None else (lambda g: g)
class _Mon:
    @staticmethod
    def register_event_duration_secs_listener(f): pass
monitoring = _Mon()
from . import numpy, lax      # noqa: E402
