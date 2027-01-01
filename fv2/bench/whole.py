"""A whole text of a Qwen3 model in about 24 GPU programs a layer in place of about 320. WRITTEN BY HAND, NOT PRINTED FROM A DEFINITION AND NOT PROVED: tested for equal bits, nothing more.
The six large products of a layer stay with the maker's fp64 matrix product (assumed, as in same.py: it adds the K products in some order, every addition rounded as IEEE 754 says). Everything between two of them is one kernel:
  norm, prep, gate, heads, soft: rows in bf16, the same rows in fp64, and their lengths
  dec: the bound of same.py; decided places are finished at once, the others go into a list with room for ALL of them, so nothing can be left out
  again: the places in the list, each by TA threads: fp64 with the tighter bound of joined.py, else the exact routine; then finished in the same way
Weights: fp64 copies with their lengths, those with the same input side by side (Q, K, V; gate, up). ONE look at all weights at the start of the text, inside the recording; nothing else runs on the card between that look and the end of the text.
Used by replay.py while it records a whole text, only for the shape of model that joined.fits_model() checks. Off: CSPEC_WHOLE=0. The answers have to equal those of the single operations: test_text.py, test_whole.py."""
import ctypes, os, torch, cspec, same, joined
from launch import launch
I, L, f64, bf = same.I, ctypes.c_long, torch.float64, torch.bfloat16; ON = os.environ.get("CSPEC_WHOLE") != "0"; FACTOR = 1.0; LOOK = None      # FACTOR: other values only for tests, the first bound times this. LOOK(layer, name, tensors): tests
NAMES = ("w_norm", "w_prep", "w_dec", "w_again", "w_heads", "w_sdec", "w_sagain", "w_soft", "w_gate", "w_see", "w_new", "w_fill", "w_len"); AGAIN = int(os.environ.get("WHOLE_AGAIN", "1024")); TA = int(os.environ.get("WHOLE_TA", "32")); CHUNK = 65536      # AGAIN: blocks that work through a list. CHUNK: weights that one block looks at
K = joined.K + "\n#define TA %d\n" % TA + r"""
typedef unsigned long long ull;
FN void row_out(const u16 *X, double *d, double *len, double *S, int K, int t, int T) { double s = 0; for (int k = t; k < K; k += T) { double y = (double)bf(X[k]); d[k] = y; y *= y; s += y; } S[t] = s; __syncthreads(); tree(S, t, T); if (!t) *len = sqrt(S[0]); }
extern "C" __global__ void w_norm(const u16 *x, const u16 *w, u16 *o, double *d, double *len, float eps, int K, int *cnt) { __shared__ double S[256]; __shared__ float R; HEAD; norm_here(x + j * K, w, o + j * K, eps, K, S, &R, cnt); row_out(o + j * K, d + j * K, len + j, S, K, t, T); }
extern "C" __global__ void w_prep(const u16 *x, double *d, double *len, int K) { __shared__ double S[256]; HEAD; row_out(x + j * K, d + j * K, len + j, S, K, t, T); }
// products rounded to bf16. place j = a * N + c: row a of the input, column c. how 0: the answer goes to o[j]. 1: + add[j] first. 2: rows a = head h * M + row r of the text, in groups of Mg rows that share N columns; the answer goes to row r, head h
FN long where_to(long a, long c, long j, int how, int N, int M, int HD) { return how == 2 ? a % M * HD + a / M * N + c : j; }
FN u16 finish(u16 v, long j, int how, const u16 *add) { return how == 1 ? rb(bf(add[j]) + bf(v)) : v; }
extern "C" __global__ void w_dec(const double *s, const double *xl, const double *wl, u16 *o, int how, const u16 *add, int *list, int *count, double f, int N, int K, int Mg, int M, int HD, long n) { const long j = (long)blockIdx.x * blockDim.x + threadIdx.x; if (j >= n) return; const long a = j / N, c = j % N;
  unsigned v = decide(s[j], xl[a] * f, wl[a / Mg * N + c], 0.0, K); if (v == 0x10000u) list[atomicAdd(count, 1)] = (int)j; else o[where_to(a, c, j, how, N, M, HD)] = finish((u16)v, j, how, add); }
// all threads of a block pass the same barriers: 256 / TA places at a time; a place past the end computes the last one once more and does not write
#define LIST(step) const int g = threadIdx.x / TA, t = threadIdx.x % TA, off = g * TA, all = *count; const long per_ = blockDim.x / TA; for (long b_ = blockIdx.x * per_; b_ < all; b_ += (long)gridDim.x * per_)
#define PLACE const int real = b_ + g < all && !t; const long j = list[b_ + g < all ? b_ + g : all - 1]
extern "C" __global__ void w_again(const u16 *x, const u16 *w0, const u16 *w1, const u16 *w2, int n0, int n1, u16 *o, int how, const u16 *add, const int *list, const int *count, int N, int K, int Mg, int M, int HD, int *cnt) { __shared__ double S[256], A[256]; LIST() { PLACE; const long a = j / N, c = j % N;
  const u16 *w = how == 2 ? w0 + (a / Mg * N + c) * K : c < n0 ? w0 + c * K : c < n0 + n1 ? w1 + (c - n0) * K : w2 + (c - n0 - n1) * K; unsigned v = cell64(x + a * K, w, K, 0, t, TA, S + off, A + off, cnt); __syncthreads(); if (real) o[where_to(a, c, j, how, N, M, HD)] = finish((u16)v, j, how, add); __syncthreads(); } }
// Q, K, V of one row of the text: norm of queries and keys, rotation. One block of D = 128 threads for one row of one head. Also in fp64, with length and with a power of two that divides all numbers of the row; values turned round (Vt), for the product with the weights
extern "C" __global__ void w_heads(const u16 *p, const u16 *wq, const u16 *wk, const u16 *co, const u16 *si, u16 *q, double *qd, double *ql, double *qg, u16 *k_, double *kd, double *kl, double *kg, u16 *v_, u16 *Vt, float eps, int H, int G, int D, int M, int *cnt) { __shared__ double S[256]; __shared__ float R; __shared__ u16 Y[256]; HEAD; if (T != D) return; const long r = j / (H + G), h = j % (H + G); const u16 *y = p + r * (H + 2 * G) * D, *x = y + h * D, *w = h < H ? wq : wk; co += r * D; si += r * D;
  float f = bf(x[t]) * bf(x[t]); S[t] = (double)f; __syncthreads(); tree(S, t, T); if (!t) R = over_root(S[0], x, D, T, eps, cnt); __syncthreads();
  Y[t] = rb(bf(w[t]) * bf(rb(bf(x[t]) * R))); __syncthreads(); u16 e = t < D / 2 ? (u16)(Y[t + D / 2] ^ 0x8000) : Y[t - D / 2]; u16 z = rb(bf(rb(bf(Y[t]) * bf(co[t]))) + bf(rb(bf(e) * bf(si[t])))); __syncthreads();
  const long g = h - H, at = (h < H ? h : g) * M + r; double u = (double)bf(z); if (h < H) { q[at * D + t] = z; qd[at * D + t] = u; } else { k_[at * D + t] = z; kd[at * D + t] = u; u16 v = y[(H + G + g) * D + t]; v_[at * D + t] = v; Vt[(g * D + t) * M + r] = v; }
  S[t] = u * u; __syncthreads(); tree(S, t, T); if (!t) (h < H ? ql : kl)[at] = sqrt(S[0]); __syncthreads();
  int *Z = (int *)S; Z[t] = low(z); __syncthreads(); for (int d = T / 2; d; d >>= 1) { if (t < d && Z[t + d] < Z[t]) Z[t] = Z[t + d]; __syncthreads(); } if (!t) { b64u64_u b; b.u = (u64)((Z[0] > 0 ? 0 : Z[0]) + 1023) << 52; (h < H ? qg : kg)[at] = b.f; } }
// scores: rounded once (kind 1: fp32, 0: bf16), times the scale; a place after the row's own: -infinity
FN float score(unsigned v, int kind, float scale) { b32u32_u b; b.u = v; if (!kind) b.f = bf((u16)v); return b.f * scale; }
extern "C" __global__ void w_sdec(const double *s, const double *ql, const double *kl, const double *qg, const double *kg, float *o, float scale, int kind, int *list, int *count, double f, int per, int D, int M, long n) { const long j = (long)blockIdx.x * blockDim.x + threadIdx.x; if (j >= n) return; const long a = j / M, c = j % M, b = a / M / per * M + c; if (c > a % M) { o[j] = -(1.0f / 0.0f); return; }
  const unsigned no = kind ? 0x7fffffffu : 0x10000u, v = kind ? decide32(s[j], ql[a] * f, kl[b], qg[a] * kg[b], D) : decide(s[j], ql[a] * f, kl[b], qg[a] * kg[b], D); if (v == no) list[atomicAdd(count, 1)] = (int)j; else o[j] = score(v, kind, scale); }
extern "C" __global__ void w_sagain(const u16 *q, const u16 *k_, float *o, float scale, int kind, const int *list, const int *count, int per, int D, int M, int *cnt) { __shared__ double S[256], A[256]; LIST() { PLACE; const long a = j / M, c = j % M; unsigned v = cell64(q + a * D, k_ + (a / M / per * M + c) * D, D, kind, t, TA, S + off, A + off, cnt); __syncthreads(); if (real) o[j] = score(v, kind, scale); __syncthreads(); } }
// softmax of one row, only the places up to its own: s_soft1 of same.py; the places after it get weight 0. Also in fp64, with length
extern "C" __global__ void w_soft(const float *x, u16 *o, double *d, double *len, double f, int M, int *cnt) { __shared__ double S[256]; __shared__ float X[256]; __shared__ int left[2]; HEAD; const float *a = x + j * M; u16 *w = o + j * M; const int n = (int)(j % M) + 1;
  float m = -(1.0f / 0.0f); int odd = 0; for (int k = t; k < n; k += T) { if (a[k] != a[k]) odd = 1; if (a[k] > m) m = a[k]; } if (odd) m = 1.0f / 0.0f; X[t] = m; if (!t) left[0] = 0; __syncthreads(); for (int i = T / 2; i; i >>= 1) { if (t < i && X[t + i] > X[t]) X[t] = X[t + i]; __syncthreads(); } m = X[0]; int bad = m - m != 0.0f;
  double s = 0; if (!bad) for (int k = t; k < n; k += T) s += (double)cr_exp(a[k] - m); S[t] = s; __syncthreads(); tree(S, t, T); double e = f * (1.01 * (double)((n + T - 1) / T + 12) * 0x1p-53), lo = S[0] * (1.0 - e), hi = S[0] * (1.0 + e); if (!(e < 0.5)) bad = 1;
  if (!bad) for (int k = t; k < n; k += T) { double y = (double)cr_exp(a[k] - m); u16 p = d2b(y / hi), q = d2b(y / lo); w[k] = p; if (p != q) bad = 1; } if (bad) atomicAdd(left, 1); __syncthreads();
  if (!t && left[0]) { softmax_row(a, w, n); atomicAdd(cnt, 1); } __syncthreads(); for (int k = t; k < M; k += T) if (k >= n) w[k] = 0; __syncthreads(); row_out(w, d + j * M, len + j, S, M, t, T); }
// silu(gate) * up, one row
extern "C" __global__ void w_gate(const u16 *y, const u16 *silu, u16 *o, double *d, double *len, int F) { __shared__ double S[256]; HEAD; const u16 *a = y + j * 2 * F, *b = a + F; o += j * F; for (int k = t; k < F; k += T) o[k] = rb(bf(silu[a[k]]) * bf(b[k])); __syncthreads(); row_out(o, d + j * F, len + j, S, F, t, T); }
// the look at the weights, for all matrices together: as s_see, s_new, s_fill, s_lens of same.py. table, for matrix i: address, numbers, address of the fp64 copy, of the lengths, first block, first row, columns, -. The last line: only first block and first row
FN int line_of(const ull *tab, int m, ull v, int f) { int a = 0, b = m; while (b - a > 1) { int c = (a + b) / 2; if (tab[c * 8 + f] <= v) a = c; else b = c; } return a; }
extern "C" __global__ void w_see(const ull *tab, ull *st, int m, int C) { __shared__ ull S[256]; HEAD; const int i = line_of(tab, m, (ull)j, 4); const ull *q = tab + i * 8, *w = (const ull *)q[0]; const long g0 = (j - (long)q[4]) * (C / 4), g1 = (long)(q[1] / 4), e = g0 + C / 4 < g1 ? g0 + C / 4 : g1; ull s = 0; for (long g = g0 + t; g < e; g += T) s += w[g] * odd_of(g); S[t] = s; __syncthreads();
  for (int d = T / 2; d; d >>= 1) { if (t < d) S[t] += S[t + d]; __syncthreads(); } if (!t) atomicAdd(st + i * 4 + 1, S[0]); }
extern "C" __global__ void w_new(ull *st, int *any, int m) { const int i = blockIdx.x * blockDim.x + threadIdx.x; if (i >= m) return; st += i * 4; st[2] = st[0] != st[1] || !st[3]; if (st[2]) { st[0] = st[1]; st[3]++; atomicAdd(any, 1); } st[1] = 0; }
extern "C" __global__ void w_fill(const ull *tab, const ull *st, const int *any, int m, int C) { HEAD; if (!*any) return; const int i = line_of(tab, m, (ull)j, 4); if (!st[i * 4 + 2]) return; const ull *q = tab + i * 8; const u16 *w = (const u16 *)q[0]; double *d = (double *)q[2]; const long g0 = (j - (long)q[4]) * C, e = g0 + C < (long)q[1] ? g0 + C : (long)q[1]; for (long g = g0 + t; g < e; g += T) d[g] = (double)bf(w[g]); }
extern "C" __global__ void w_len(const ull *tab, const ull *st, const int *any, int m) { __shared__ double S[256]; HEAD; if (!*any) return; const long all = (long)tab[m * 8 + 5]; for (long r = j; r < all; r += gridDim.x) { const int i = line_of(tab, m, (ull)r, 5); if (!st[i * 4 + 2]) continue; const ull *q = tab + i * 8; const long c = r - (long)q[5]; const int K = (int)q[6]; const double *d = (const double *)q[2] + c * K; double s = 0; for (int k = t; k < K; k += T) { double y = d[k] * d[k]; s += y; } S[t] = s; __syncthreads(); tree(S, t, T); if (!t) ((double *)q[3])[c] = sqrt(S[0]); __syncthreads(); } }
"""
_g = None; LAUNCHED = 0
class Gpu(same.Gpu):
    def __init__(s):
        a, b = same.K, same.KERNELS; same.K, same.KERNELS = K, NAMES
        try: super().__init__()
        finally: same.K, same.KERNELS = a, b
def run(k, args, blocks, T=256):
    global _g, LAUNCHED
    if _g is None: _g = Gpu()
    LAUNCHED += 1; v = [ctypes.c_void_p(a.data_ptr()) if isinstance(a, torch.Tensor) else ctypes.c_void_p(0) if a is None else a for a in args]; q = (ctypes.c_void_p * len(v))(*[ctypes.cast(ctypes.byref(a), ctypes.c_void_p) for a in v]); launch(_g.cu, _g.f[k], q, blocks * T, T)
class Weights:
    """fp64 copies of all matrices of the layers, with their lengths, and the look at them. For layer i: s.at[i] = [(copy, lengths, the bf16 matrices side by side)] for Q K V, output, gate up, down."""
    def __init__(s, m):
        s.m, s.names = m, s.key(m); s.at, rows, dev = [], [], m.lm_head.weight.device; b = r = 0
        for l in m.model.layers:
            a, p, e = l.self_attn, l.mlp, []
            for W in ([a.q_proj.weight, a.k_proj.weight, a.v_proj.weight], [a.o_proj.weight], [p.gate_proj.weight, p.up_proj.weight], [p.down_proj.weight]):
                k = W[0].shape[1]; n = sum(w.shape[0] for w in W); d, u = torch.empty(n, k, dtype=f64, device=dev), torch.empty(n, dtype=f64, device=dev); c = 0
                for w in W: rows.append((w, d[c:c + w.shape[0]], u[c:c + w.shape[0]], b, r)); c += w.shape[0]; b += (w.numel() + CHUNK - 1) // CHUNK; r += w.shape[0]
                e.append((d, u, W))
            s.at.append(e)
        s.n, s.blocks, s.rows = len(rows), b, r; s.st = torch.zeros(s.n, 4, dtype=torch.int64, device=dev); s.tab = torch.tensor([[w.data_ptr(), w.numel(), d.data_ptr(), u.data_ptr(), b_, r_, w.shape[1], 0] for w, d, u, b_, r_ in rows] + [[0, 0, 0, 0, b, r, 0, 0]], dtype=torch.int64, device=dev)
        for i, (w, d, u, _, _) in enumerate(rows): same.KEPT["whole", w.data_ptr(), i] = (d, u, s.st[i])
    @staticmethod
    def key(m): return tuple((w.data_ptr(), tuple(w.shape)) for l in m.model.layers for w in (l.self_attn.q_proj.weight, l.self_attn.k_proj.weight, l.self_attn.v_proj.weight, l.self_attn.o_proj.weight, l.mlp.gate_proj.weight, l.mlp.up_proj.weight, l.mlp.down_proj.weight))
    def look(s, any_): n = I(s.n); run("w_see", (s.tab, s.st, n, I(CHUNK)), s.blocks); run("w_new", (s.st, any_, n), 1); run("w_fill", (s.tab, s.st, any_, n, I(CHUNK)), s.blocks); run("w_len", (s.tab, s.st, any_, n), min(4096, s.rows))
_w = None
def weights(m):
    """The copies of this model; made once, used by the recordings of all lengths. None: no room"""
    global _w
    if _w is None or _w.names != Weights.key(m) or not any(k[0] == "whole" for k in same.KEPT):
        _w = None
        try: _w = Weights(m)
        except torch.OutOfMemoryError: _w = None
    return _w
FV2 = None      # {data_ptr of the fp64 copy of a group: fv2fast.Prepared of the same bf16 matrices side by side}; None: today's definition
def use_fv2(m, w):
    """fv2 on the seven linear layers of the long-text path. Per-row scales of the weights do not depend on which matrices stand side by side, so one Prepared per group gives the same as one per layer."""
    global FV2, fv2fast
    import fv2fast; fv2fast.load_kernel() if fv2fast.KERNEL is None else None
    FV2 = {d.data_ptr(): fv2fast.Prepared(torch.cat([x.data for x in W])) for e in w.at for d, u, W in e}
MFMA = False      # True (AMD): the fv2 products by fv2_mfma (one kernel: both pieces, joining, rounding) in place of torch._int_mm + fv2fast's join; the same bits (both exact)
def fv2_product(x2, W):
    """W: a group of w.at (fp64 copy, lengths, bf16 matrices); FV2 is keyed by the address of the fp64 copy, as in text()"""
    pw = FV2[W[0].data_ptr()]
    if MFMA:
        import fv2_mfma; return fv2_mfma.linear(x2, pw)
    return fv2fast.linear(x2, pw)
def use_fv2_mfma(m, w):
    """as use_fv2, with fv2_mfma.Prepared (the weights also in the shape of the AMD instruction)"""
    global FV2, fv2fast, MFMA
    import fv2fast, fv2_mfma; fv2fast.load_kernel() if fv2fast.KERNEL is None else None; fv2_mfma.load_kernel() if fv2_mfma.KERNEL is None else None
    FV2 = {d.data_ptr(): fv2_mfma.Prepared(torch.cat([x.data for x in W])) for e in w.at for d, u, W in e}; MFMA = True
def textb(m, ids, w):
    """B texts of the same length M in one pass, fv2 on the linear layers only (FV2 set): the linear layers, norms and gate on all B x M rows at once, attention text by text.
    Returns the scores of the last place of each text, B x 1 x N. Every kernel works on rows or on one text, so each text gets the bits of text(m, ids[b:b+1], 1, w, False) (test_textb in bench_r.py)."""
    assert FV2 is not None, "textb is for fv2 only"
    c = m.config; dev = ids.device; B, M = ids.shape; BM = B * M; H, G, D, E, F = c.num_attention_heads, c.num_key_value_heads, 128, c.hidden_size, m.model.layers[0].mlp.up_proj.weight.shape[0]; e = lambda *s, t=bf: torch.empty(*s, dtype=t, device=dev); cnt = same.ones("whole", dev); f = ctypes.c_float; per = H // G; kind = 1 if same.ATTENTION == "2" else 0; fa = ctypes.c_double(FACTOR); silu = same.table("silu", dev)
    if max(H * M * M, BM * 2 * F, BM * (H + 2 * G) * D) >= 2 ** 31: raise OverflowError("a list of places holds numbers below 2^31")
    Y = len(m.model.layers); count = torch.zeros((2 * B + 6) * Y + 1, dtype=torch.int32, device=dev); w.look(count[-1:]); h = m.model.embed_tokens(ids).reshape(BM, E); co, si = [t.contiguous() for t in m.model.rotary_emb(h[None, :M], torch.arange(M, device=dev)[None])]; h = h.contiguous(); slot = 0
    def lin(x, W, add, N, K, Mg):
        r_ = fv2_product(x.view(Mg, K), W); return r_ if add is None else r_ + add.view(Mg, N)
    for i, l in enumerate(m.model.layers):
        a, p = l.self_attn, l.mlp; WQ, WO, WG, WD = w.at[i]; P = (H + 2 * G) * D
        x, xd, xl = e(BM, E), e(BM, E, t=f64), e(BM, t=f64); run("w_norm", (h, l.input_layernorm.weight, x, xd, xl, f(l.input_layernorm.variance_epsilon), I(E), cnt), BM)
        o = lin(x, WQ, None, P, E, BM).contiguous(); yall = e(BM, H * D)
        for b in range(B):
            ob = o[b * M:(b + 1) * M]
            q, qd, ql, qg, k, kd, kl, kg, v, Vt = e(H, M, D), e(H, M, D, t=f64), e(H, M, t=f64), e(H, M, t=f64), e(G, M, D), e(G, M, D, t=f64), e(G, M, t=f64), e(G, M, t=f64), e(G, M, D), e(G, D, M)
            run("w_heads", (ob, a.q_norm.weight, a.k_norm.weight, co, si, q, qd, ql, qg, k, kd, kl, kg, v, Vt, f(a.q_norm.variance_epsilon), I(H), I(G), I(D), I(M), cnt), M * (H + G), D)
            s = torch.bmm(qd.view(G, per * M, D), kd.transpose(1, 2)).contiguous(); n = s.numel(); z, at, u = e(H, M, M, t=torch.float32), e(n, t=torch.int32), count[slot:slot + 1]; slot += 1
            run("w_sdec", (s, ql, kl, qg, kg, z, f(a.scaling), I(kind), at, u, fa, I(per), I(D), I(M), L(n)), (n + 255) // 256); run("w_sagain", (q, k, z, f(a.scaling), I(kind), at, u, I(per), I(D), I(M), cnt), AGAIN)
            g, gd, gl, Vd, Vl = e(H, M, M), e(H, M, M, t=f64), e(H, M, t=f64), e(G, D, M, t=f64), e(G, D, t=f64); run("w_soft", (z, g, gd, gl, ctypes.c_double(same.FACTOR), I(M), cnt), H * M); run("w_prep", (Vt, Vd, Vl, I(M)), G * D)
            yb = yall[b * M:(b + 1) * M]; Mg, N, K = per * M, D, M
            s = torch.bmm(gd.view(-1, Mg, K), Vd.view(-1, N, K).transpose(1, 2)).contiguous(); n = s.numel(); at = e(n, t=torch.int32); qq = count[slot:slot + 1]; slot += 1
            run("w_dec", (s, gl, Vl, yb, I(2), None, at, qq, fa, I(N), I(K), I(Mg), I(M), I(H * D), L(n)), (n + 255) // 256); run("w_again", (g, Vt, None, None, I(0), I(0), yb, I(2), None, at, qq, I(N), I(K), I(Mg), I(M), I(H * D), cnt), AGAIN)
        r = lin(yall, WO, h, E, H * D, BM).contiguous()
        run("w_norm", (r, l.post_attention_layernorm.weight, x, xd, xl, f(l.post_attention_layernorm.variance_epsilon), I(E), cnt), BM)
        o = lin(x, WG, None, 2 * F, E, BM).contiguous(); y, yd, yl = e(BM, F), e(BM, F, t=f64), e(BM, t=f64); run("w_gate", (o, silu, y, yd, yl, I(F)), BM)
        h = lin(y, WD, r, E, F, BM).contiguous()
    hl = h.view(B, M, E)[:, -1].contiguous(); x = e(B, E); joined.run("j_norm", (hl, m.model.norm.weight, x, f(m.model.norm.variance_epsilon), I(E), cnt), B, joined.T["norm"])
    N = m.lm_head.weight.shape[0]; o = e(B, 1, N)
    for b in range(B): joined.run_rows("j_lin", (x[b:b + 1], m.lm_head.weight, o[b], I(E), cnt), N, joined.threads("lin", E))
    return o
def fits(m): c = m.config; return ON and joined.fits_model(m) and all(w.numel() % 4 == 0 and w.data_ptr() % 8 == 0 for l in m.model.layers for w in l.parameters() if w.dim() == 2) and c.num_attention_heads % c.num_key_value_heads == 0
def text(m, ids, last, w, keep):
    """ids: 1 x M. The scores of the last `last` places (0: all) and, if asked for, keys and values: [(1 x G x M x D, the same)]"""
    c = m.config; dev = ids.device; M = ids.shape[1]; H, G, D, E, F = c.num_attention_heads, c.num_key_value_heads, 128, c.hidden_size, m.model.layers[0].mlp.up_proj.weight.shape[0]; e = lambda *s, t=bf: torch.empty(*s, dtype=t, device=dev); cnt = same.ones("whole", dev); f = ctypes.c_float; per = H // G; kind = 1 if same.ATTENTION == "2" else 0; fa = ctypes.c_double(FACTOR); look = LOOK or (lambda *a: None); silu = same.table("silu", dev)
    if max(H * M * M, M * 2 * F, M * (H + 2 * G) * D) >= 2 ** 31: raise OverflowError("a list of places holds numbers below 2^31")
    Y = len(m.model.layers); count = torch.zeros(6 * Y + 1, dtype=torch.int32, device=dev); w.look(count[-1:]); h = m.model.embed_tokens(ids); co, si = [t.contiguous() for t in m.model.rotary_emb(h, torch.arange(M, device=dev)[None])]; h = h.contiguous(); slot = 0; out = []
    def product(x, xd, xl, W, how, add, N, K, Mg, o):      # how: see w_dec
        nonlocal slot
        if FV2 is not None and how != 2:      # fv2 on the linear layers (notes/fast_version_quality_rule.md): its own product, then the residual added in bf16 as the model does it
            pw = FV2[W[0].data_ptr()]; r_ = fv2fast.linear(x.view(Mg, K), pw)
            o.copy_(r_ if add is None else r_ + add.view(Mg, N)); return o
        d, l, B = W; s = torch.bmm(xd.view(-1, Mg, K), d.view(-1, N, K).transpose(1, 2)); n = s.numel(); at = e(n, t=torch.int32); q = count[slot:slot + 1]; slot += 1; s = s.contiguous(); B = B + [None] * (3 - len(B)); nn = [I(b.shape[0]) if b is not None and how != 2 else I(0) for b in B]
        run("w_dec", (s, xl, l, o, I(how), add, at, q, fa, I(N), I(K), I(Mg), I(M), I(H * D), L(n)), (n + 255) // 256); run("w_again", (x, *B, nn[0], nn[1], o, I(how), add, at, q, I(N), I(K), I(Mg), I(M), I(H * D), cnt), AGAIN); return o
    for i, l in enumerate(m.model.layers):
        a, p = l.self_attn, l.mlp; WQ, WO, WG, WD = w.at[i]; P = (H + 2 * G) * D
        x, xd, xl = e(M, E), e(M, E, t=f64), e(M, t=f64); run("w_norm", (h, l.input_layernorm.weight, x, xd, xl, f(l.input_layernorm.variance_epsilon), I(E), cnt), M); look(i, "1 norm", x)
        o = product(x, xd, xl, WQ, 0, None, P, E, M, e(M, P)); look(i, "2 Q, K, V", o)
        q, qd, ql, qg, k, kd, kl, kg, v, Vt = e(H, M, D), e(H, M, D, t=f64), e(H, M, t=f64), e(H, M, t=f64), e(G, M, D), e(G, M, D, t=f64), e(G, M, t=f64), e(G, M, t=f64), e(G, M, D), e(G, D, M)
        run("w_heads", (o, a.q_norm.weight, a.k_norm.weight, co, si, q, qd, ql, qg, k, kd, kl, kg, v, Vt, f(a.q_norm.variance_epsilon), I(H), I(G), I(D), I(M), cnt), M * (H + G), D); look(i, "3 norms, rotation", q, k, v)
        s = torch.bmm(qd.view(G, per * M, D), kd.transpose(1, 2)).contiguous(); n = s.numel(); z, at, u = e(H, M, M, t=torch.float32), e(n, t=torch.int32), count[slot:slot + 1]; slot += 1
        run("w_sdec", (s, ql, kl, qg, kg, z, f(a.scaling), I(kind), at, u, fa, I(per), I(D), I(M), L(n)), (n + 255) // 256); run("w_sagain", (q, k, z, f(a.scaling), I(kind), at, u, I(per), I(D), I(M), cnt), AGAIN); look(i, "4 scores", z)
        g, gd, gl, Vd, Vl = e(H, M, M), e(H, M, M, t=f64), e(H, M, t=f64), e(G, D, M, t=f64), e(G, D, t=f64); run("w_soft", (z, g, gd, gl, ctypes.c_double(same.FACTOR), I(M), cnt), H * M); look(i, "5 softmax", g); run("w_prep", (Vt, Vd, Vl, I(M)), G * D)
        y = product(g, gd, gl, (Vd, Vl, [Vt]), 2, None, D, M, per * M, e(M, H * D)); look(i, "6 softmax x V", y); del s, z, at, g, gd, qd, kd, Vd
        yd, yl = e(M, H * D, t=f64), e(M, t=f64); run("w_prep", (y, yd, yl, I(H * D)), M); r = product(y, yd, yl, WO, 1, h, E, H * D, M, e(M, E)); look(i, "7 output layer, add", r)
        run("w_norm", (r, l.post_attention_layernorm.weight, x, xd, xl, f(l.post_attention_layernorm.variance_epsilon), I(E), cnt), M); look(i, "8 norm", x)
        o = product(x, xd, xl, WG, 0, None, 2 * F, E, M, e(M, 2 * F)); y, yd, yl = e(M, F), e(M, F, t=f64), e(M, t=f64); run("w_gate", (o, silu, y, yd, yl, I(F)), M); look(i, "9 gate, up, silu, product", y)
        h = product(y, yd, yl, WD, 1, r, E, F, M, e(M, E)); look(i, "10 down, add", h)
        if keep: out.append((k[None], v[None]))
    h = h[-last:] if last else h; R = h.shape[0]; h = h.contiguous(); x = e(R, E); joined.run("j_norm", (h, m.model.norm.weight, x, f(m.model.norm.variance_epsilon), I(E), cnt), R, joined.T["norm"]); look(-1, "last norm", x)
    if R > 1: return m.lm_head(x[None]), out
    N = m.lm_head.weight.shape[0]; o = e(1, 1, N); joined.run_rows("j_lin", (x, m.lm_head.weight, o, I(E), cnt), N, joined.threads("lin", E)); return o, out      # one place: the kernel for single tokens, tested there
