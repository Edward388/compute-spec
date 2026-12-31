"""One new token of a Qwen3 model in 10 kernels a layer in place of about 60. WRITTEN BY HAND, NOT PRINTED FROM A DEFINITION AND NOT PROVED: these kernels are tested for equal bits, nothing more. "Proved" is said only of the printed kernels (generate/).
Every step is still rounded as the rule says, one after the other, inside the same kernel; only the launches and the reading and writing in between go away.
Used by replay.py while it records (JOIN). Only for the shape of model that is checked in fits_model(); everything else is recorded as before. The answers have to equal those of the single operations: test_joined.py, and the 14,777 records.
Sums of products: fp64 with the bound of decide_abs (any tree of additions, at most h in a row), else exactly. Weights of the softmax: exp and the exact sum in whole numbers, by many threads; whole numbers do not depend on the order, so this needs no bound."""
import ctypes, os, torch, cspec, same
from launch import launch
I = same.I; NAMES = ("j_norm", "j_three", "j_qk", "j_scores", "j_soft", "j_values", "j_addlin", "j_gate", "j_lin", "j_nthree", "j_ngate"); T = dict(norm=256, three=32, qk=128, scores=32, soft=64, values=32, addlin=64, gate=32, down=64, lin=32)      # threads for one place, measured inside a played token by sweep.py on an A100 SXM on December 31, 2026, with 16 bytes read at a time. Changes only the time
def threads(k, K): v = T[k]; return v if isinstance(v, int) else v[K > 1024]
WIDE = int(os.environ.get("JOINED_WIDE", "2"))      # 2: products in fp32, where they are exact (8 + 8 bits) unless too small or too large, added in fp64; the sum of the sizes in fp32: BOUND 2. 3: bf16 results are tried in fp32 first, only the undecided places are added up in fp64: BOUND 3. The bits are the same
LOAD = int(os.environ.get("JOINED_LOAD", "8"))      # bf16 numbers that a thread reads at once: 8 (16 bytes) or 1. More bytes are on the way at the same time, so the memory is used better. Changes only the order of the additions, which the bound allows
COUNT1 = int(os.environ.get("JOINED_COUNT", "0"))      # 1 (tests): count[1] = places that fp32 left undecided
K = same.K + "\n#define WIDE %d\n#define COUNT1 %d\n#define LOAD %d\n" % (WIDE, COUNT1, LOAD) + r"""
FN float bf(u16 h) { b32u32_u p; p.u = (unsigned)h << 16; return p.f; }
FN u16 rb(float f) { return d2b((double)f); }
FN int lg(int T) { int r = 0; while ((1 << r) < T) r++; return r; }
FN void tree(double *S, int t, int T) { for (int d = T / 2; d; d >>= 1) { if (t < d) S[t] += S[t + d]; __syncthreads(); } }
FN void tree2(double *S, double *A, int t, int T) { for (int d = T / 2; d; d >>= 1) { if (t < d) { S[t] += S[t + d]; A[t] += A[t + d]; } __syncthreads(); } }
/* BOUND 2 (on paper, tested, not proved in Lean). p = x * y in fp32 has at most 16 bits, so it is exact if it is 0 or 2^-126 <= |p| < 2^128. Smaller: off by at most 2^-150. Larger: infinite, then the sum is not finite and nothing is decided here.
   z, the sum of |p| in fp32 with at most h <= 1000 additions in a row, is off by less than a part 1000 / 2^24 < 2^-13 of the true sum; so z * (1 + 2^-12) is not below the sum of the computed |p|. K * 2^-90 more: decide_abs multiplies by at least 4 * 2^-53, that is K * 2^-141, more than the K * 2^-150 that all small products together can be off.
   So with SIZE(z) in place of a, the bound of decide_abs holds. */
#define SIZE(z, K) ((double)(z) * (1.0 + 0x1p-12) + (double)(K) * 0x1p-90)
// DO(p, q) for every pair of numbers of this thread. In groups of 8 where both rows start at a multiple of 16 bytes; what is left over, and rows that do not, one by one. A thread gets at most K / T + 9 pairs
#define HOPS(K, T) ((K) / (T) + 9 + lg(T))
#define UP(w, i) up_((&(w).x)[(i) >> 1], (i) & 1)
FN float up_(unsigned v, int high) { b32u32_u p; p.u = high ? v & 0xffff0000u : v << 16; return p.f; }
#define EACH(a, b, K, DO) { const int G_ = LOAD == 8 && !(((size_t)(a) | (size_t)(b)) & 15) ? (K) / 8 : 0; for (int g = t; g < G_; g += T) { const uint4 v_ = ((const uint4 *)(a))[g], w_ = ((const uint4 *)(b))[g]; DO(UP(v_, 0), UP(w_, 0)) DO(UP(v_, 1), UP(w_, 1)) DO(UP(v_, 2), UP(w_, 2)) DO(UP(v_, 3), UP(w_, 3)) DO(UP(v_, 4), UP(w_, 4)) DO(UP(v_, 5), UP(w_, 5)) DO(UP(v_, 6), UP(w_, 6)) DO(UP(v_, 7), UP(w_, 7)) } \
  for (int k = G_ * 8 + t; k < (K); k += T) DO(bf((a)[k]), bf((b)[k])) }
#define ADD64(p, q) { float y_ = (p) * (q); s += (double)y_; z += fabsf(y_); }
#define ADD32(p, q) { float y_ = (p) * (q); s += y_; z += fabsf(y_); }
FN int low(u16 h) { int e = (h >> 7) & 255, m = h & 127; if (e) m |= 128; else e = 1; return m ? e - 135 + __ffs(m) : 100000; }      // the last place of a bf16 number that is not 0: it is a multiple of 2^low
// one place in fp64 by all threads of the block; the answer is known to thread 0. Not decided by the bound: all products are multiples of 2^m; if the sum of the sizes stays below 2^(m + 53), every addition in fp64 was exact and s itself is rounded (that settles the sums in the very middle, and 0); else the exact routine
FN unsigned cell64(const u16 *a, const u16 *b, int K, int kind, int t, int T, double *S, double *A, int *count) { const unsigned no = kind ? 0x7fffffffu : 0x10000u; double s = 0; float z = 0; EACH(a, b, K, ADD64) S[t] = s; A[t] = SIZE(z, 9 + K / T); __syncthreads(); tree2(S, A, t, T);
  const double s0 = S[0], a0 = A[0]; __syncthreads(); if (!t) ((unsigned *)S)[0] = decide_abs(s0, a0, HOPS(K, T), 1.0, kind); __syncthreads(); unsigned v = ((unsigned *)S)[0]; if (!__syncthreads_or(v == no)) return v;      // asked for the whole block: with several places in one block all threads have to pass the same barriers
  int m = 200000, *Z = (int *)A; for (int k = t; k < K; k += T) { int l = low(a[k]) + low(b[k]); if (l < m) m = l; } Z[t] = m; __syncthreads(); for (int d = T / 2; d; d >>= 1) { if (t < d && Z[t + d] < Z[t]) Z[t] = Z[t + d]; __syncthreads(); }
  if (t || v != no) return v; m = Z[0]; b64u64_u g; g.u = (u64)((m > 900 ? 900 : m) + 53 + 1023) << 52; if (s0 - s0 == 0.0 && 1.01 * a0 < g.f) { if (s0 == 0.0) return 0; if (!kind) return (unsigned)d2b(s0); b32u32_u f; f.f = (float)s0; return f.u; }
  atomicAdd(count, 1); return kind ? (unsigned)dot_to<268, 24>(a, b, K) : (unsigned)cell_exact(a, b, K); }
#if WIDE == 3
/* BOUND 3 (on paper, tested, not proved in Lean). s: the products of BOUND 2 added up in fp32 in a tree with at most h additions in a row; so s is off by at most (h / (1 - h / 2^24)) 2^-24 times the sum of the |p|, and by the K * 2^-150 of the small products. 1.01 * (h + 4) * 2^-24 * SIZE is more than that for h <= 1000 */
FN unsigned decide1(float s, float z, int K, int T) { double e = 1.01 * (double)(HOPS(K, T) + 4) * 0x1p-24 * SIZE(z, K), d = (double)s; if (!(e < 1e30) || s - s != 0.0f) return 0x10000u; b16 l = d2b(d - e), h = d2b(d + e); return l == h && (l & 0x7fff) ? (unsigned)l : 0x10000u; }
FN void tree1(float *S, float *A, int t, int T) { for (int d = T / 2; d; d >>= 1) { if (t < d) { S[t] += S[t + d]; A[t] += A[t + d]; } __syncthreads(); } }
FN unsigned cell(const u16 *a, const u16 *b, int K, int kind, int t, int T, double *S, double *A, int *count) { if (kind) return cell64(a, b, K, kind, t, T, S, A, count);
  float *P = (float *)S, *Q = (float *)A, s = 0, z = 0; EACH(a, b, K, ADD32) P[t] = s; Q[t] = z; __syncthreads(); tree1(P, Q, t, T);
  if (!t) ((unsigned *)Q)[0] = decide1(P[0], Q[0], K, T); __syncthreads(); unsigned v = ((unsigned *)Q)[0]; if (!__syncthreads_or(v == 0x10000u)) return v; if (COUNT1 && !t && v == 0x10000u) atomicAdd(count + 1, 1); unsigned w = cell64(a, b, K, kind, t, T, S, A, count); return v == 0x10000u ? w : v; }
#else
#define cell cell64
#endif
#define HEAD const int t = threadIdx.x, T = blockDim.x; const long j = blockIdx.x
// several places in one block, T threads for each: far fewer blocks to start. A place past the end (the last block) computes the last one again and does not write
#define ROWS const int G = threadIdx.x / T, t = threadIdx.x % T, off = G * T; const long j0 = blockIdx.x * (long)(blockDim.x / T) + G; const int real = j0 < N && !t; const long j = j0 < N ? j0 : N - 1
FN float mean_sq(const u16 *x, int n) { u64 s[5] = {0, 0, 0, 0, 0}; double inf = 0; for (int i = 0; i < n; i++) { float q = bf(x[i]) * bf(x[i]); if (q - q == 0.0f) xadd(s, q); else inf += (double)q; } return cm_nan((float)((inf == 0 ? xval(s) : inf) / (double)n)); }
FN float over_root(double s, const u16 *x, int K, int T, float eps, int *count) { float v = decide_mean(s, s, (K + T - 1) / T + lg(T), 1.0, K); if (v != v) { atomicAdd(count, 1); v = mean_sq(x, K); } return cr_rsqrt(v + eps); }
// the norm: x^2, mean, + eps, 1 / sqrt, times x, to bf16, times the weight
extern "C" __global__ void j_norm(const u16 *x, const u16 *w, u16 *o, float eps, int K, int *count) { __shared__ double S[256]; __shared__ float R; HEAD; x += j * K; o += j * K;
  double s = 0; for (int k = t; k < K; k += T) { float q = bf(x[k]) * bf(x[k]); s += (double)q; } S[t] = s; __syncthreads(); tree(S, t, T);
  if (!t) R = over_root(S[0], x, K, T, eps, count); __syncthreads(); for (int k = t; k < K; k += T) o[k] = rb(bf(w[k]) * bf(rb(bf(x[k]) * R))); }
FN void norm_here(const u16 *x, const u16 *w, u16 *X, float eps, int K, double *S, float *R, int *count) { const int t = threadIdx.x, T = blockDim.x; double s = 0; for (int k = t; k < K; k += T) { float q = bf(x[k]) * bf(x[k]); s += (double)q; } S[t] = s; __syncthreads(); tree(S, t, T);
  if (!t) *R = over_root(S[0], x, K, T, eps, count); __syncthreads(); for (int k = t; k < K; k += T) X[k] = rb(bf(w[k]) * bf(rb(bf(x[k]) * *R))); __syncthreads(); }
// three linear layers with the same input, one after the other in o
extern "C" __global__ void j_three(const u16 *x, const u16 *w0, const u16 *w1, const u16 *w2, u16 *o, int N0, int N1, int K, int *count, int N, int T) { __shared__ double S[256], A[256]; ROWS; const u16 *b = j < N0 ? w0 + j * K : j < N0 + N1 ? w1 + (j - N0) * K : w2 + (j - N0 - N1) * K;
  unsigned v = cell(x, b, K, 0, t, T, S + off, A + off, count); if (real) o[j] = (u16)v; }
extern "C" __global__ void j_lin(const u16 *x, const u16 *w, u16 *o, int K, int *count, int N, int T) { __shared__ double S[256], A[256]; ROWS; const u16 *b = w + j * K; unsigned v = cell(x, b, K, 0, t, T, S + off, A + off, count); if (real) o[j] = (u16)v; }
// norm of the queries and keys, rotation, and the new keys and values into the room. One block for one row of D = 128 numbers
extern "C" __global__ void j_qk(const u16 *p, const u16 *wq, const u16 *wk, const u16 *co, const u16 *si, const long long *at, u16 *q, u16 *Kc, u16 *Vc, u16 *Vt, float eps, int H, int G, int D, int size, int *count) { __shared__ double S[256]; __shared__ float R; __shared__ u16 Y[256]; HEAD; const u16 *x = p + j * D, *w = j < H ? wq : wk; if (T != D) return;
  float f = bf(x[t]) * bf(x[t]); S[t] = (double)f; __syncthreads(); tree(S, t, T); if (!t) R = over_root(S[0], x, D, T, eps, count); __syncthreads();
  Y[t] = rb(bf(w[t]) * bf(rb(bf(x[t]) * R))); __syncthreads(); u16 r = t < D / 2 ? (u16)(Y[t + D / 2] ^ 0x8000) : Y[t - D / 2]; u16 z = rb(bf(rb(bf(Y[t]) * bf(co[t]))) + bf(rb(bf(r) * bf(si[t]))));
  if (j < H) q[j * D + t] = z; else { long g = j - H, a = *at; u16 v = p[(H + G + g) * D + t]; Kc[(g * size + a) * D + t] = z; Vc[(g * size + a) * D + t] = v; Vt[(g * D + t) * size + a] = v; } }
// scores: Q x K rounded once (kind 1: fp32, kind 0: bf16), times the scale; masked: -infinity
extern "C" __global__ void j_scores(const u16 *q, const u16 *Kc, const long long *at, const unsigned char *mask, float *s_, float scale, int kind, int per, int D, int size, int *count) { __shared__ double S[256], A[256]; HEAD; const long h = j / size, k_ = j % size; if (k_ > *at || !mask[k_]) { if (!t) s_[j] = -(1.0f / 0.0f); return; }
  const u16 *a = q + h * D, *b = Kc + (h / per * size + k_) * D; unsigned r = cell(a, b, D, kind, t, T, S, A, count); if (!t) { b32u32_u v; v.u = r; if (!kind) v.f = bf((u16)v.u); s_[j] = v.f * scale; } }
// weights of one head, only the places in use
extern "C" __global__ void j_soft(const float *s_, u16 *w_, const long long *at, int size, int *count) { __shared__ u64 E[256][5]; __shared__ float M[256], F[1024]; __shared__ double Z; HEAD; const float *a = s_ + j * size; u16 *w = w_ + j * size; const int n = (int)*at + 1;
  float m = -(1.0f / 0.0f); int odd = 0; for (int k = t; k < n; k += T) { if (a[k] != a[k]) odd = 1; if (a[k] > m) m = a[k]; } if (odd) m = 1.0f / 0.0f; M[t] = m; __syncthreads();
  for (int d = T / 2; d; d >>= 1) { if (t < d && M[t + d] > M[t]) M[t] = M[t + d]; __syncthreads(); } m = M[0]; if (m - m != 0.0f) { if (!t) { atomicAdd(count, 1); softmax_row(a, w, n); } return; }
  u64 e[5] = {0, 0, 0, 0, 0}; for (int k = t; k < n; k += T) { float y = cr_exp(a[k] - m); if (k < 1024) F[k] = y; xadd(e, y); } for (int i = 0; i < 5; i++) E[t][i] = e[i]; __syncthreads();
  for (int d = T / 2; d; d >>= 1) { if (t < d) { u64 c = 0; for (int i = 0; i < 5; i++) { u64 x = E[t][i], y = x + E[t + d][i], g = y + c; c = (y < x) | (g < y); E[t][i] = g; } } __syncthreads(); }
  if (!t) Z = xval(E[0]); __syncthreads(); for (int k = t; k < n; k += T) w[k] = d2b((double)(k < 1024 ? F[k] : cr_exp(a[k] - m)) / Z); }
extern "C" __global__ void j_values(const u16 *w_, const u16 *Vt, const long long *at, u16 *o, int per, int D, int size, int *count) { __shared__ double S[256], A[256]; HEAD; const long h = j / D; const int n = (int)*at + 1; const u16 *a = w_ + h * size, *b = Vt + (h / per * D + j % D) * size;
  unsigned v = cell(a, b, n, 0, t, T, S, A, count); if (!t) o[j] = (u16)v; }
// a linear layer, then + the numbers that went around it
extern "C" __global__ void j_addlin(const u16 *x, const u16 *w, const u16 *around, u16 *o, int K, int *count, int N, int T) { __shared__ double S[256], A[256]; ROWS; const u16 *b = w + j * K; unsigned v = cell(x, b, K, 0, t, T, S + off, A + off, count); if (real) o[j] = rb(bf(around[j]) + bf((u16)v)); }
// silu(gate) * up: both products of one place together
extern "C" __global__ void j_gate(const u16 *x, const u16 *wg, const u16 *wu, const u16 *silu, u16 *o, int K, int *count, int N, int T) { __shared__ double S_[256], A_[256], S2_[256], A2_[256]; ROWS; double *S = S_ + off, *A = A_ + off, *S2 = S2_ + off, *A2 = A2_ + off; const u16 *b = wg + j * K, *c = wu + j * K;
#if WIDE == 3
  typedef float num;
#else
  typedef double num;
#endif
  num *P = (num *)S, *P2 = (num *)S2, s = 0, s2 = 0; float *Q = (float *)A, *Q2 = (float *)A2, z = 0, z2 = 0; const int V = LOAD == 8 && !(((size_t)x | (size_t)b | (size_t)c) & 15) ? K / 8 : 0;
  for (int g = t; g < V; g += T) { const uint4 v_ = ((const uint4 *)x)[g], w_ = ((const uint4 *)b)[g], u_ = ((const uint4 *)c)[g]; for (int i = 0; i < 8; i++) { float p = UP(v_, i), y = p * UP(w_, i), v = p * UP(u_, i); s += (num)y; z += fabsf(y); s2 += (num)v; z2 += fabsf(v); } }
  for (int k = V * 8 + t; k < K; k += T) { float p = bf(x[k]), y = p * bf(b[k]), v = p * bf(c[k]); s += (num)y; z += fabsf(y); s2 += (num)v; z2 += fabsf(v); } P[t] = s; Q[t] = z; P2[t] = s2; Q2[t] = z2; __syncthreads();
  for (int d = T / 2; d; d >>= 1) { if (t < d) { P[t] += P[t + d]; Q[t] += Q[t + d]; P2[t] += P2[t + d]; Q2[t] += Q2[t + d]; } __syncthreads(); }
#if WIDE == 3
#define FIRST_(s, z) decide1(s, z, K, T)
#else
#define FIRST_(s, z) decide_abs(s, SIZE(z, K), HOPS(K, T), 1.0, 0)
#endif
  if (!t) { unsigned a_ = FIRST_(P[0], Q[0]), b_ = FIRST_(P2[0], Q2[0]); ((unsigned *)Q)[0] = a_; ((unsigned *)Q)[1] = b_; } __syncthreads(); unsigned v = ((unsigned *)Q)[0], v2 = ((unsigned *)Q)[1]; __syncthreads();
  const int m1 = v == 0x10000u, m2 = v2 == 0x10000u; if (COUNT1 && !t && m1 + m2) atomicAdd(count + 1, m1 + m2);
  if (__syncthreads_or(m1)) { unsigned y = cell64(x, b, K, 0, t, T, S, A, count); if (m1) v = y; __syncthreads(); } if (__syncthreads_or(m2)) { unsigned y = cell64(x, c, K, 0, t, T, S, A, count); if (m2) v2 = y; }
  if (real) o[j] = rb(bf(silu[(u16)v]) * bf((u16)v2)); }
"""
# the same two kernels with the norm before them inside: every block works out the normed input for itself, all its threads together, and keeps it in its own memory. That costs a little arithmetic and saves a launch. The text of the kernels is taken over, so there is one body to test
def _with_norm(name, new):
    i = K.index(f'extern "C" __global__ void {name}('); b = K[i:K.index("\n", K.index("if (real) o[j]", i)) + 1]
    for a, c in ((name + "(const u16 *x,", new + "(const u16 *h, const u16 *wn, float eps,"), (" ROWS;", " ROWS; __shared__ __align__(16) u16 X[2048]; __shared__ float Rn; norm_here(h, wn, X, eps, K, %s, &Rn, count); const u16 *x = X;" % ("S_" if "S_[256]" in b else "S"))): assert b.count(a) == 1, (name, a); b = b.replace(a, c)
    return b
K += _with_norm("j_three", "j_nthree") + _with_norm("j_gate", "j_ngate"); NORM_IN = int(os.environ.get("JOINED_NORM", "1"))
_g = None; LAUNCHED = 0
class Gpu(same.Gpu):
    def __init__(s):
        a, b = same.K, same.KERNELS; same.K, same.KERNELS = K, NAMES
        try: super().__init__()
        finally: same.K, same.KERNELS = a, b
def run(k, args, blocks, threads):
    global _g, LAUNCHED
    LAUNCHED += 1
    if _g is None: _g = Gpu()
    v = [ctypes.c_void_p(a.data_ptr()) if isinstance(a, torch.Tensor) else a for a in args]; q = (ctypes.c_void_p * len(v))(*[ctypes.cast(ctypes.byref(a), ctypes.c_void_p) for a in v]); launch(_g.cu, _g.f[k], q, blocks * threads, threads)
ROWS = int(os.environ.get("JOINED_ROWS", "0"))      # places in one block, as far as 256 threads reach. 0: 8 with a norm inside (it is computed once for each block), else 2; measured by sweep.py on an A100 SXM on December 31, 2026. Changes only the time
def run_rows(k, args, N, T): R = max(1, min(ROWS or (8 if k in ("j_nthree", "j_ngate") else 2), 256 // T)); run(k, (*args, I(N), I(T)), (N + R - 1) // R, R * T)
def installed():
    """Are our operations in front of PyTorch's at this moment?"""
    b = cspec.C["calls"]; x = torch.ones(1, 8, dtype=torch.bfloat16, device="cuda"); torch.nn.functional.linear(x, x); return cspec.C["calls"] > b
def fits_model(m):
    """The shape of model for which token() is written: every number that it relies on"""
    c = m.config; q = getattr(getattr(m, "model", None), "layers", None)
    if type(m).__name__ != "Qwen3ForCausalLM" or not installed() or same.ATTENTION not in ("1", "2") or not cspec.FAST: return False
    a = q[0].self_attn; w = [p for p in m.parameters()]; D = a.head_dim
    return c.hidden_act == "silu" and D == 128 and all(p.dtype == torch.bfloat16 and p.is_contiguous() and p.device.type == "cuda" for p in w) and all(l.attention_type == "full_attention" and l.self_attn.q_proj.bias is None and l.self_attn.o_proj.bias is None and l.mlp.up_proj.bias is None and abs(l.self_attn.scaling - D ** -0.5) == 0 for l in q) and m.lm_head.bias is None and not m.training
LOOK = None      # tests: called with (layer, name of the kernel, its outputs) after every launch
def token(m, room, ids, pid, mask, at):
    c = m.config; d = ids.device; H, G, D, size, E = c.num_attention_heads, c.num_key_value_heads, 128, room.size, c.hidden_size; e = lambda *s, t=torch.bfloat16: torch.empty(*s, dtype=t, device=d); n = same.ones("joined", d); f = ctypes.c_float; kind = 1 if same.ATTENTION == "2" else 0
    h = m.model.embed_tokens(ids); co, si = [t.contiguous() for t in m.model.rotary_emb(h, pid)]; h = h.contiguous(); silu = same.table("silu", d); look = LOOK or (lambda *a: None)
    for i, l in enumerate(m.model.layers):
        a, p = l.self_attn, l.mlp; x, o, q, s, w, v, r, y, g, z = e(E), e((H + 2 * G) * D), e(H * D), e(H, size, t=torch.float32), e(H, size), e(H * D), e(1, 1, E), e(E), e(p.up_proj.weight.shape[0]), e(1, 1, E)
        inside = NORM_IN and E <= 2048
        if inside: run_rows("j_nthree", (h, l.input_layernorm.weight, f(l.input_layernorm.variance_epsilon), a.q_proj.weight, a.k_proj.weight, a.v_proj.weight, o, I(H * D), I(G * D), I(E), n), (H + 2 * G) * D, T["three"])
        else: run("j_norm", (h, l.input_layernorm.weight, x, f(l.input_layernorm.variance_epsilon), I(E), n), 1, T["norm"]); look(i, "1 norm", x); run_rows("j_three", (x, a.q_proj.weight, a.k_proj.weight, a.v_proj.weight, o, I(H * D), I(G * D), I(E), n), (H + 2 * G) * D, T["three"])
        look(i, "2 Q, K, V", o)
        run("j_qk", (o, a.q_norm.weight, a.k_norm.weight, co, si, at, q, room.K[i], room.V[i], room.Vt[i], f(a.q_norm.variance_epsilon), I(H), I(G), I(D), I(size), n), H + G, T["qk"]); look(i, "3 norms, rotation, cache", q, room.K[i], room.V[i], room.Vt[i])
        run("j_scores", (q, room.K[i], at, mask, s, f(a.scaling), I(kind), I(H // G), I(D), I(size), n), H * size, T["scores"]); look(i, "4 scores", s)
        run("j_soft", (s, w, at, I(size), n), H, T["soft"]); look(i, "5 softmax", w)
        run("j_values", (w, room.Vt[i], at, v, I(H // G), I(D), I(size), n), H * D, T["values"]); look(i, "6 softmax x V", v)
        run_rows("j_addlin", (v, a.o_proj.weight, h, r, I(H * D), n), E, T["addlin"]); look(i, "7 output layer, add", r)
        if inside: run_rows("j_ngate", (r, l.post_attention_layernorm.weight, f(l.post_attention_layernorm.variance_epsilon), p.gate_proj.weight, p.up_proj.weight, silu, g, I(E), n), len(g), threads("gate", E))
        else: run("j_norm", (r, l.post_attention_layernorm.weight, y, f(l.post_attention_layernorm.variance_epsilon), I(E), n), 1, T["norm"]); look(i, "8 norm", y); run_rows("j_gate", (y, p.gate_proj.weight, p.up_proj.weight, silu, g, I(E), n), len(g), threads("gate", E))
        look(i, "9 gate, up, silu, product", g)
        run_rows("j_addlin", (g, p.down_proj.weight, r, z, I(len(g)), n), E, T["down"]); look(i, "10 down, add", z); h = z
    x = e(E); run("j_norm", (h, m.model.norm.weight, x, f(m.model.norm.variance_epsilon), I(E), n), 1, T["norm"]); look(-1, "last norm", x); N = m.lm_head.weight.shape[0]; o = e(1, 1, N); run_rows("j_lin", (x, m.lm_head.weight, o, I(E), n), N, threads("lin", E)); look(-1, "last layer", o); return o
