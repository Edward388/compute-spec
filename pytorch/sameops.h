// Operations that PyTorch computes differently from chip to chip, written once for g++ and for the CUDA compiler. Only +, -, *, / of IEEE 754, integers, and the functions of crmath.h.
#ifndef CSPEC_SAMEOPS_H
#define CSPEC_SAMEOPS_H
#include "crmath.h"
typedef unsigned short b16;
// a double rounded once to bf16 (half to even): first to fp32 with "round to odd", so that nothing is rounded twice
FN b16 d2b(double d) { b32u32_u t; t.f = (float)d; double b = (double)t.f; if (b != d && d == d) { double x = d < 0 ? -d : d, y = b < 0 ? -b : b; if (y > x) t.u--; t.u |= 1u; } if ((t.u << 1) > 0xff000000u) return 0x7fc0; return (b16)((t.u + 0x7fffu + ((t.u >> 16) & 1u)) >> 16); }
// Exact sum of fp32 numbers: a 320-bit integer in units of 2^-149, so the order does not matter. Room for 2^40 numbers.
FN void xadd(u64 *s, float v) { b32u32_u t; t.f = v; int e = (t.u >> 23) & 255; u64 m = t.u & 0x7fffff; if (e) { m |= 0x800000; e--; } if (!m) return; int k = e >> 6, r = e & 63; u64 lo = m << r, hi = r ? m >> (64 - r) : 0;
  if (t.u >> 31) { u64 a = s[k]; s[k] = a - lo; u64 b = a < lo; for (int i = k + 1; i < 5; i++) { u64 h = i == k + 1 ? hi : 0, c = s[i], d = c - h, g = d - b; b = (c < h) | (d < b); s[i] = g; } }
  else { s[k] += lo; u64 b = s[k] < lo; for (int i = k + 1; i < 5; i++) { u64 h = i == k + 1 ? hi : 0, d = s[i] + h, g = d + b; b = (d < h) | (g < d); s[i] = g; } } }
// that sum rounded once to fp64, half to even
FN double xval(const u64 *s) { u64 a[5]; int neg = (int)(s[4] >> 63); u64 c = neg; for (int i = 0; i < 5; i++) { u64 x = neg ? ~s[i] : s[i]; a[i] = x + c; c = a[i] < c; } int k = 4; while (k >= 0 && !a[k]) k--; if (k < 0) return 0.0;
  int z = 0; while (!((a[k] << z) >> 63)) z++; u64 q = a[k] << z; if (z && k) q |= a[k - 1] >> (64 - z); u64 st = k ? (z ? a[k - 1] << z : a[k - 1]) : 0; for (int i = 0; i < k - 1; i++) st |= a[i];
  u64 r = q >> 11, rem = q & 2047; if (rem > 1024 || (rem == 1024 && (st || (r & 1)))) r++; int T = 64 * k + 63 - z; b64u64_u p; p.u = (u64)(T - 52 - 149 + 1023) << 52; double d = (double)r * p.f; return neg ? -d : d; }
// mean of n fp32 numbers: exact sum, rounded to fp64; divided by n in fp64; rounded to fp32
FN float mean_row(const float *x, int n) { u64 s[5] = {0, 0, 0, 0, 0}; double inf = 0; for (int i = 0; i < n; i++) if (x[i] - x[i] == 0.0f) xadd(s, x[i]); else inf += (double)x[i]; return cm_nan((float)((inf == 0 ? xval(s) : inf) / (double)n)); }
// softmax of one row, fp32 in, bf16 out. m: the largest entry. e_i = exp(s_i - m): the difference is rounded to fp32, the exponential is the exact one rounded once to fp32. t: the exact sum of the e_i, rounded to fp64. w_i = e_i / t in fp64, then rounded to bf16. -infinity: masked, gives 0
FN void softmax_row(const float *s, b16 *w, int n) {
  float m = s[0]; for (int i = 0; i < n; i++) { if (s[i] != s[i]) { for (int j = 0; j < n; j++) w[j] = 0x7fc0; return; } if (s[i] > m) m = s[i]; }
  if (m - m != 0.0f) { for (int i = 0; i < n; i++) w[i] = m < 0 ? 0 : 0x7fc0; return; }      // everything masked: 0; +infinity: NaN
  u64 a[5] = {0, 0, 0, 0, 0}; for (int i = 0; i < n; i++) xadd(a, cr_exp(s[i] - m)); double t = xval(a);
  for (int i = 0; i < n; i++) w[i] = d2b((double)cr_exp(s[i] - m) / t); }
// s: a dot product of n terms computed in fp64 in any order, with or without fma; nx, nw: the Euclidean norms of its two operands, computed in fp64.
// |s - exact| <= n u / (1 - n u) * sum |x w| <= ... * nx * nw (Cauchy-Schwarz), u = 2^-53; the 4 more terms and the 1.01 cover the rounding of the norms, of the bound and of s -+ e. bf16 products are exact in fp64 and cannot underflow or overflow there.
// Both ends round to the same bf16 number: that is the exact dot product rounded once. Otherwise 0x10000: not decided. A result of 0 is left to the exact routine too, which knows its sign
// g: as in decide32 below: if fp64 was exact, s itself is rounded; this settles the sums exactly halfway between two bf16 numbers, and 0
FN unsigned decide(double s, double nx, double nw, double g, int n) { if (1.01 * nx * nw < 0x1p53 * g) return s == 0.0 ? 0 : (unsigned)d2b(s); double e = 1.01 * (double)(n + 4) * 0x1p-53 * nx * nw; if (!(e < 1e300) || s - s != 0.0) return 0x10000u; b16 a = d2b(s - e), b = d2b(s + e); if (e == 0.0) return 0; return a == b && (a & 0x7fff) ? (unsigned)a : 0x10000u; }
// the same softmax, weights left in fp32: e_i / t in fp64, then rounded to fp32
FN void softmax_row32(const float *s, float *w, int n) { b32u32_u nan; nan.u = 0x7fc00000u;
  float m = s[0]; for (int i = 0; i < n; i++) { if (s[i] != s[i]) { for (int j = 0; j < n; j++) w[j] = nan.f; return; } if (s[i] > m) m = s[i]; }
  if (m - m != 0.0f) { for (int i = 0; i < n; i++) w[i] = m < 0 ? 0.0f : nan.f; return; }
  u64 a[5] = {0, 0, 0, 0, 0}; for (int i = 0; i < n; i++) xadd(a, cr_exp(s[i] - m)); double t = xval(a); for (int i = 0; i < n; i++) w[i] = (float)((double)cr_exp(s[i] - m) / t); }
// as decide, for a result in fp32: its bits, or 0x7fffffff: not decided. Products fp32 x bf16 are exact in fp64 too (32 bits, at least 2^-282)
// g: every product is a multiple of g, a power of two. If all partial sums stay below 2^53 g, fp64 was exact in any order and s itself is rounded; this settles the many sums that lie exactly halfway between two fp32 numbers
FN unsigned decide32(double s, double nx, double nw, double g, int n) { if (1.01 * nx * nw < 0x1p53 * g) { b32u32_u a; a.f = (float)s; return s == 0.0 ? 0 : a.u; } double e = 1.01 * (double)(n + 4) * 0x1p-53 * nx * nw; if (!(e < 1e300) || s - s != 0.0) return 0x7fffffffu; b32u32_u a, b; a.f = (float)(s - e); b.f = (float)(s + e); if (e == 0.0) return 0; return a.u == b.u && (a.u << 1) ? a.u : 0x7fffffffu; }
// as decide (kind 0) and decide32 (kind 1), with a = the sum of the |x w| in place of the lengths. s and a: both added up in fp64 in the same tree, in which no product goes through more than h additions.
// Then |s - exact| <= 1.003 h u a, u = 2^-53, for h u <= 1/1000 (Lean: KC/TreeSum.lean, error_by_computed; that a itself may come out too small is in there). notes/one_kernel_bound.md: the 4 more terms and the rest of the 1.01 cover the rounding of e, s - e and s + e.
// e = 0: all products are 0, the exact routine knows the sign. f: 1, other values only for testing
FN unsigned decide_abs(double s, double a, int h, double f, int kind) { double e = f * (1.01 * (double)(h + 4) * 0x1p-53 * a); if (!(e < 1e300) || s - s != 0.0 || e == 0.0) return kind ? 0x7fffffffu : 0x10000u;
  if (kind) { b32u32_u l, h2; l.f = (float)(s - e); h2.f = (float)(s + e); return l.u == h2.u && (l.u << 1) ? l.u : 0x7fffffffu; } b16 l = d2b(s - e), h2 = d2b(s + e); return l == h2 && (l & 0x7fff) ? (unsigned)l : 0x10000u; }
// mean of n fp32 numbers from their fp64 sum s in any order with at most h additions in a row, a the same sum of their absolute values: the bound of decide_abs. The exact sum lies between the fp64 numbers s - e and s + e, so its rounding to fp64 does too, and dividing by n and rounding to fp32 keep the order: if both ends give the same number, mean_row gives it. NaN: not decided
FN float decide_mean(double s, double a, int h, double f, int n) { b32u32_u l, r; r.u = 0x7fc00000u; double e = f * (1.01 * (double)(h + 4) * 0x1p-53 * a); if (!(e < 1e300) || s - s != 0.0 || e == 0.0) return r.f; l.f = (float)((s - e) / (double)n); b32u32_u m; m.f = (float)((s + e) / (double)n); return l.u == m.u && (l.u << 1) ? l.f : r.f; }
FN float fun(int f, float x) { return f == 0 ? cr_cos(x) : f == 1 ? cr_sin(x) : f == 2 ? cr_exp(x) : cr_rsqrt(x); }
#endif
