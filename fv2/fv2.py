"""fv2 (notes/fast_version_quality_rule.md, fv2 part): a definition of its own for the seven linear layers of each decoder layer; nothing else changes.
Weights, row by row: s_w = the smallest bf16 number >= max|row| / 127 (so the whole range up to 127 is used); q_w = w / s_w rounded to the nearest whole number, ties to even (|q_w| <= 127).
Input, row by row: 2^e, e the smallest whole number with max|row| <= 32639 * 2^e; q_x = x / 2^e rounded to the nearest, ties to even (|q_x| <= 32639 = 127 * 256 + 127, so q_x = 256 * hi + lo with hi, lo in -127..127 or -128..127: two int8 products).
S = sum of q_x * q_w exactly; output S * 2^e * s_w rounded once to bf16 (ties to even, subnormals, infinity beyond the largest). A row all zero: q = 0 (s_w = 1). A row with an infinity or NaN: its outputs NaN.
Also two lines only for finding the cause (not definitions, one rounding in fp64 then bf16): w8 (weights as above, input bf16 as it is) and a8 (input row by row to int8 the same way, weights bf16)."""
import torch, fv1
QX = 32639
LAYERS = fv1.LAYERS

def up_bf16(r):
    """the smallest bf16 number >= r (r > 0, fp64). r = max/127 rounded once to fp64 cannot cross a bf16 number (denominator 127), so this is exact."""
    c = r.to(torch.bfloat16); low = c.double() < r
    nxt = (c.view(torch.int16) + 1).view(torch.bfloat16)                  # positive bf16: the next number up
    return torch.where(low, nxt, c)

def _ceil_div(a, b): return -torch.div(-a, b, rounding_mode="floor")      # whole numbers (int64): exact on every device
def sw_of(m):
    """the smallest bf16 number >= m / 127, for m >= 0 a bf16 value (the row maximum), without a division in floating point
    (on the card fp64 m / 127 is m * (1/127), which differs from the CPU in the last bit; the bf16 result did not, but the record saw it).
    m = mm * 2^(p-8), mm whole (8 bits). s = ms * 2^k on the grid of bf16: k = p-15 (ms = ceil(128 mm / 127), 129..258), or k = p-14 if that passes 255;
    below the normal range the grid is 2^-133. 127 * ms * 2^k >= m exactly, and ms - 1 would not reach."""
    f, p = torch.frexp(torch.where(m > 0, m, torch.ones_like(m))); mm = f * 256; fv1.check(mm == torch.round(mm), "a row maximum that is not a bf16 value")
    mm = mm.to(torch.int64); p = p.to(torch.int64); k = p - 15; ms = _ceil_div(mm * 128, 127)
    big = ms > 255; k = torch.where(big, p - 14, k); ms = torch.where(big, _ceil_div(mm * 64, 127), ms)
    sub = k < -133; k = torch.where(sub, torch.full_like(k, -133), k); sh = torch.where(sub, p - 8 + 133, torch.zeros_like(p))      # m * 2^133 = mm * 2^sh is whole (m is a multiple of 2^-133); sh may be below 0 for subnormal m
    ms = torch.where(sub, _ceil_div(torch.where(sh >= 0, torch.bitwise_left_shift(mm, sh.clamp(min=0)), torch.bitwise_right_shift(mm, (-sh).clamp(min=0))), 127), ms)
    s = (ms.double() * fv1.two(k)).to(torch.bfloat16); fv1.check(s.double() == ms.double() * fv1.two(k), "a scale that bf16 cannot hold")
    return torch.where(m > 0, s, torch.ones_like(s))
def wscale(w):
    """w (N, K) bf16 -> s_w (N,) bf16, q_w (N, K) fp64 whole numbers, bad rows"""
    d = w.double(); bad = ~torch.isfinite(d).all(-1); m = torch.where(bad.unsqueeze(-1), 0, d).abs().amax(-1)
    s = sw_of(m)
    q = torch.round(torch.where(bad.unsqueeze(-1), 0, d) / s.double().unsqueeze(-1))      # exact: w / s_w rounded once to fp64 cannot cross a half (both have 8 significant bits)
    fv1.check(q.abs() <= 127, "a weight above 127")
    return s, q, bad

def xscale(x, top=None):
    """x (..., K) -> e (...), q_x whole numbers, bad rows; e the smallest whole number with max <= top * 2^e"""
    top = QX if top is None else top      # read at each call (a default argument would be fixed once)
    d = x.double(); bad = ~torch.isfinite(d).all(-1); m = torch.where(bad.unsqueeze(-1), 0, d).abs().amax(-1)
    _, p = torch.frexp(torch.where(m > 0, m, torch.ones_like(m)))      # m = f * 2^p, 1/2 <= f < 1: exact on every device (no division, no log2)
    e = p.double() - int(top).bit_length()                               # 2^(p-1) <= m < 2^p and 2^(k-1) <= top < 2^k: top * 2^(p-k) < 2^p, top * 2^(p-k-1) < 2^(p-1) <= m
    e = torch.where(m > top * fv1.two(e), e + 1, e)                      # so e = p-k or p-k+1, decided exactly (top * 2^e is exact in fp64)
    e = torch.where(m > 0, e, torch.zeros_like(e))
    q = torch.round(fv1.ldexp(torch.where(bad.unsqueeze(-1), 0, d), -e.unsqueeze(-1)))
    fv1.check(q.abs() <= top, "an input above the range")
    return e, q, bad

def linear(x, w):
    """fv2 for y = x w^T: exact, the same bits on every device"""
    K = x.shape[-1]; assert w.shape[1] == K and K <= 16384
    e, qx, bx = xscale(x); s, qw, bw = wscale(w)
    S = qx @ qw.T                                                          # |S| <= 32639 * 127 * K < 2^36 for K <= 16384: exact in fp64
    f, p = torch.frexp(s.double()); ms = torch.round(f * 256); k = p.double() - 8      # s_w = ms * 2^k, ms whole (8 significant bits)
    o = fv1.round_bf16(S * ms, e.unsqueeze(-1) + k)                        # |S * ms| < 2^44: exact
    return torch.where(bx.unsqueeze(-1) | bw, torch.full_like(o, float("nan")), o)

def split(q):
    """q_x = 256 * hi + lo, both fit in int8"""
    lo = torch.remainder(q + 128, 256) - 128; hi = (q - lo) / 256
    fv1.check(hi.abs() <= 127, "a high part above 127"); fv1.check(lo.abs() <= 128, "a low part above 128"); return hi, lo

def linear_two(x, w):
    """the same answer by two int8 products, as a kernel would do it (used by the tests)"""
    e, qx, bx = xscale(x); s, qw, bw = wscale(w); hi, lo = split(qx)
    S = 256 * (hi @ qw.T) + lo @ qw.T
    f, p = torch.frexp(s.double()); o = fv1.round_bf16(S * torch.round(f * 256), e.unsqueeze(-1) + p.double() - 8)
    return torch.where(bx.unsqueeze(-1) | bw, torch.full_like(o, float("nan")), o)

def linear_w8(x, w):
    s, qw, _ = wscale(w); return (x.double() @ (qw * s.double().unsqueeze(-1)).T).to(torch.bfloat16)

def linear_a8(x, w):
    d = x.double(); m = d.abs().amax(-1); s = torch.where(m > 0, up_bf16(torch.where(m > 0, m / 127, 1.0)), torch.ones_like(m, dtype=torch.bfloat16)).double().unsqueeze(-1)
    return ((torch.round(d / s) * s) @ w.double().T).to(torch.bfloat16)

KINDS = {"fv2": linear, "w8": linear_w8, "a8": linear_a8}

def install(model, kind="fv2"):
    f = KINDS[kind]; n = 0
    for name, mod in model.named_modules():
        if isinstance(mod, torch.nn.Linear) and name.split(".")[-1] in LAYERS:
            assert mod.bias is None; mod.forward = (lambda m: (lambda x: f(x, m.weight)))(mod); n += 1
    return n
