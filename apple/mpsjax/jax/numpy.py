"""jax.numpy, the part whole.py and int_model.py use, on MPS (see __init__)."""
import torch, numpy as _np
from . import A, DEV, DT, asarray, tdt, int32, uint32, int8, int64, bool_, _U
def _t(x, like=None):
    if isinstance(x, torch.Tensor): return x if isinstance(x, A) else x.to(DEV).as_subclass(A)
    d = like.dtype if isinstance(like, torch.Tensor) and not isinstance(x, bool) else None; return asarray(x, d)
def where(c, a, b):
    c = _t(c); ref = next((x for x in (a, b) if isinstance(x, torch.Tensor)), None)
    if ref is None: a, b = asarray(a, int32), asarray(b, int32)
    else: a, b = (_t(x, ref) for x in (a, b))
    return torch.where(c, a, b)
def maximum(a, b): ref = a if isinstance(a, torch.Tensor) else b; return torch.maximum(_t(a, ref), _t(b, ref))
def minimum(a, b): ref = a if isinstance(a, torch.Tensor) else b; return torch.minimum(_t(a, ref), _t(b, ref))
def clip(x, lo, hi): x = _t(x); return torch.minimum(torch.maximum(x, _t(lo, x)), _t(hi, x))
def zeros_like(x): return torch.zeros_like(_t(x))
def ones_like(x): return torch.ones_like(_t(x))
def zeros(shape, dtype=None): return torch.zeros(tuple(shape), dtype=tdt(dtype) or torch.int32, device=DEV).as_subclass(A)
def arange(*a, dtype=None): return torch.arange(*a, dtype=tdt(dtype) or torch.int32, device=DEV).as_subclass(A)
def broadcast_to(x, shape): return torch.broadcast_to(_t(x), tuple(shape)).contiguous()
def broadcast_shapes(*s): return tuple(torch.broadcast_shapes(*s))
def concatenate(xs, axis=0): return torch.cat([_t(x) for x in xs], axis)
def stack(xs, axis=0): return torch.stack([_t(x) for x in xs], axis)
def take_along_axis(a, idx, axis): a = _t(a); idx = _t(idx); return torch.gather(a, axis, idx.long().expand(*[s if k != axis else idx.shape[k] for k, s in enumerate(a.shape)]))
