"""fv1, the fast version (notes/fast_version_quality_rule.md): a definition of its own for the seven linear layers of each decoder layer; nothing else changes.
Every row of the input and of the weights: one scale 2^e, e the smallest whole number with max|row| <= 127 * 2^e; q = row / 2^e rounded to the nearest whole number, ties to even (|q| <= 127);
S = sum of q_x * q_w exactly (int32 suffices for K <= 133,144); output S * 2^(e_x + e_w) rounded once to bf16, ties to even, with subnormals; beyond the largest bf16: infinity.
A row that is all zero: e = 0. A row of the input with an infinity or NaN: all its outputs NaN (a row of weights likewise: its column NaN). An exact zero sum gives +0.
Here S is computed with fp64 products and sums, which are exact because every partial sum is a whole number below 127 * 127 * K < 2^53."""
import torch
KMAX = 133_144
BF16_MAX = (2 - 2 ** -7) * 2.0 ** 127
def check(ok, why):
    """A check on the values: while a CUDA/HIP graph is being recorded it cannot ask the card (that would break the recording), so it is left out there; the recorded results are compared bit for bit with the same computation outside a recording (fv2_long.py)."""
    if torch.cuda.is_available() and torch.cuda.is_current_stream_capturing(): return
    assert bool(ok.all()), why
def two(E):
    """2^E exactly, as fp64, from its bits (no pow: our definition replaces aten pow, and torch.ldexp calls it). -1022 <= E <= 1023."""
    E = E.to(torch.int64); check((E >= -1022) & (E <= 1023), "a power of two outside the normal fp64 range")
    return torch.bitwise_left_shift(E + 1023, 52).view(torch.float64)
def ldexp(x, E): return x * two(E)      # exact while the result is a normal fp64 number (always here)
LAYERS = ("q_proj", "k_proj", "v_proj", "o_proj", "gate_proj", "up_proj", "down_proj")

def scales(r):
    """r: rows (..., K) as fp64. Returns (e, q, bad): e whole numbers (fp64), q the rounded whole numbers (fp64), bad rows with an infinity or NaN."""
    a = r.abs(); bad = ~torch.isfinite(r).all(-1); m = torch.where(bad.unsqueeze(-1), 0, a).amax(-1)
    f, p = torch.frexp(m)                                               # m = f * 2^p, 0.5 <= f < 1 (f = 0 for m = 0)
    e = torch.where(f > 127 / 128, p - 6, p - 7).double()             # 127 * 2^(p-7) >= m  <=>  f <= 127/128; p-8 never suffices, since f >= 1/2 > 127/256
    e = torch.where(m == 0, torch.zeros_like(e), e)
    q = torch.round(ldexp(torch.where(bad.unsqueeze(-1), 0, r), -e.unsqueeze(-1)))   # exact division by a power of two, then ties to even
    check(q.abs() <= 127, "a whole number above 127")
    return e, q, bad

def round_bf16(S, E):
    """S: whole numbers (fp64, |S| < 2^53), E: exponents (fp64, whole). S * 2^E rounded once to bf16, ties to even; -0 for a negative value that rounds to zero, +0 for S = 0."""
    a = S.abs().to(torch.int64); neg = S < 0
    _, n = torch.frexp(S.abs())                                         # bit length of |S| (0 for S = 0)
    t = E.to(torch.int64) + n.to(torch.int64) - 1                       # place of the leading bit
    L = torch.clamp(t - 7, min=-133)                                    # place of the last bit kept: 8 bits, or the subnormal grid 2^-133
    sh = L - E.to(torch.int64)
    up = torch.clamp(sh, min=0, max=62)
    q = torch.bitwise_right_shift(a, up); rem = a - torch.bitwise_left_shift(q, up)
    half = torch.where(up > 0, torch.bitwise_left_shift(torch.ones_like(up), torch.clamp(up - 1, min=0)), torch.zeros_like(up))
    rq = q + ((rem > half) | ((rem == half) & (up > 0) & (q % 2 == 1))).to(torch.int64)
    big = sh > 62                                                        # then |S| < 2^53 < half: rounds to zero
    rq = torch.where(big, torch.zeros_like(rq), rq)
    keep = sh <= 0                                                       # exact already
    v = torch.where(keep, ldexp(a.double(), E), ldexp(rq.double(), torch.where(keep, E, L.double())))
    v = torch.where(v > BF16_MAX, torch.full_like(v, float("inf")), v)
    v = torch.where(neg, -v, v)
    v = torch.where(S == 0, torch.zeros_like(v), v)
    out = v.to(torch.bfloat16)
    check((out.double() == v) | torch.isnan(v), "a value that bf16 cannot hold")      # v is on the bf16 grid, so this cast does not round
    return out

def linear(x, w):
    """fv1 for y = x w^T, x (..., K) bf16, w (N, K) bf16, no bias. The answer does not depend on the device."""
    K = x.shape[-1]; assert K <= KMAX and w.shape[1] == K and x.dtype == w.dtype == torch.bfloat16
    ex, qx, bx = scales(x.double()); ew, qw, bw = scales(w.double())
    S = qx @ qw.T                                                        # exact (see the head of this file)
    o = round_bf16(S, ex.unsqueeze(-1) + ew)
    nan = bx.unsqueeze(-1) | bw
    return torch.where(nan, torch.full_like(o, float("nan")), o)

def install(model):
    """Gives the seven linear layers of every decoder layer the fv1 product; lm_head, embedding and everything else stay. Returns how many layers changed."""
    n = 0
    for name, mod in model.named_modules():
        if isinstance(mod, torch.nn.Linear) and name.split(".")[-1] in LAYERS:
            assert mod.bias is None
            mod.forward = (lambda m: (lambda x: linear(x, m.weight)))(mod); n += 1
    return n
