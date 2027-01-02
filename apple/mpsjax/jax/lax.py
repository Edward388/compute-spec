"""jax.lax, the part whole.py and int_model.py use, on MPS (see __init__). Shifts follow lax: a shift of the full width or more gives 0 (left, logical) or the sign (arithmetic)."""
import torch
from . import A, DEV, tdt
from .numpy import _t, where, stack
def _bits(x): return 32 if x.dtype == torch.int32 else 64
def shift_left(x, s):
    x = _t(x); s = _t(s, x); w = _bits(x); ok = (s >= 0) & (s < w); return torch.where(ok, x << torch.clamp(s, 0, w - 1), torch.zeros_like(x))
def shift_right_logical(x, s):
    x = _t(x); s = _t(s, x); w = _bits(x); ok = (s >= 0) & (s < w); sc = torch.clamp(s, 0, w - 1)
    if w == 32: r = ((x.to(torch.int64) & 0xffffffff) >> sc.to(torch.int64)).to(torch.int32)
    else: assert bool((x >= 0).all()), "logical shift of a negative 64-bit number"; r = x >> sc
    return torch.where(ok, r, torch.zeros_like(x))
def shift_right_arithmetic(x, s):
    x = _t(x); s = _t(s, x); w = _bits(x); return x >> torch.clamp(s, 0, w - 1)
def clz(x):
    x = _t(x); assert x.dtype == torch.int32; u = x.to(torch.int64) & 0xffffffff; n = torch.zeros_like(u)
    for k in (16, 8, 4, 2, 1):
        m = u < (1 << (32 - k)); n = n + torch.where(m, k, 0); u = torch.where(m, u << k, u)
    n = n + (u < (1 << 31)).to(torch.int64); return n.to(torch.int32)      # 32 for 0
def scan(f, init, xs, reverse=False):
    c = init; ys = []; n = len(xs) if not isinstance(xs, (tuple, list)) else len(xs[0]); order = range(n - 1, -1, -1) if reverse else range(n)
    for i in order:
        c, y = f(c, xs[i] if not isinstance(xs, (tuple, list)) else tuple(x[i] for x in xs)); ys.append(y)
    if reverse: ys = ys[::-1]
    if not ys or ys[0] is None: return c, None
    if isinstance(ys[0], tuple): return c, tuple(torch.stack(list(z)) for z in zip(*ys))
    return c, torch.stack(ys)
def map(f, xs): return torch.stack([_t(f(xs[i])) for i in range(len(xs))])
def dot_general(x, w, dims, preferred_element_type=None):
    assert dims == (((1,), (1,)), ((), ())) and tdt(preferred_element_type) == torch.int32; x, w = _t(x), _t(w)
    return (x.to(torch.int32) @ w.to(torch.int32).T)      # int32 products and sums on the GPU; exact here: |products| <= 127^2 and the callers keep the sums inside int32
