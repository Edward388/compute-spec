/* Exact dot products with other types than the unit takes or gives, for the attention: bf16 . bf16 -> fp32 and fp32 . bf16 -> bf16. Integers only. Needs unit.h. */
#ifndef CSPEC_ATT_H
#define CSPEC_ATT_H
FN Num op_of(u16 a, int *bad) { Num r = operand(a); *bad = r.e == 255 ? (r.m != 128 ? 2 : 1) : 0; return r; }
FN Num op_of(float x, int *bad) { union { float f; u32 u; } t; t.f = x; Num r; u32 ef = (t.u >> 23) & 255, fr = t.u & 0x7fffff; r.s = t.u >> 31; r.m = ef ? fr | 0x800000 : fr; r.e = ef ? ef : 1; *bad = ef == 255 ? (fr ? 2 : 1) : 0; return r; }
/* w is in units of 2^-BASE. Rounded once, half to even, to a format with Q significant bits and 8 exponent bits (bf16: 8, fp32: 24); subnormal results, infinity if too large. BASE 268, Q 8 is wide_round of unit.h. */
template <int BASE, int Q> FN u32 wide_to(const Wide *w) {
  u32 d[LIMBS]; i64 c = 0; int i, h = -1; u32 s; for (i = 0; i < LIMBS; i++) { c += w->v[i]; d[i] = (u32)c; c >>= 32; }
  s = c < 0; if (s) { u64 b = 1; for (i = 0; i < LIMBS; i++) { b += (u32)~d[i]; d[i] = (u32)b; b >>= 32; } }
  for (i = LIMBS - 1; i >= 0; i--) if (d[i]) { h = 32 * i + bitlen(d[i]) - 1; break; }
  if (h < 0) return 0;
  const int low = BASE - 125 - Q; int p = h - Q + 1 > low ? h - Q + 1 : low; u32 q = 0, half, rest = 0; for (i = 0; i < Q; i++) if (p + i <= h) q |= ((d[(p + i) >> 5] >> ((p + i) & 31)) & 1) << i;
  half = (d[(p - 1) >> 5] >> ((p - 1) & 31)) & 1; for (i = 0; i < (p - 1) >> 5; i++) rest |= d[i]; rest |= d[(p - 1) >> 5] & (u32)mask_low((p - 1) & 31);
  q += half & ((rest != 0) | (q & 1)); u32 f = p - low; if (q >= (1u << Q)) { q >>= 1; f++; } if (q >= (1u << (Q - 1))) f++; else f = 0;
  s <<= Q + 7; if (f >= 255) return s | 255u << (Q - 1); return s | f << (Q - 1) | (q & ((1u << (Q - 1)) - 1)); }
/* the exact dot product rounded once; infinities and NaN by the IEEE rules. BASE: 268 for two bf16 operands, 284 for fp32 and bf16 */
template <int BASE, int Q, class X, class Y> FN u32 dot_to(const X *x, const Y *y, int K) {
  Wide w; wide_zero(&w); int nan = 0, pinf = 0, ninf = 0, a, b; const u32 inf = 255u << (Q - 1);
  for (int i = 0; i < K; i++) { Num p = op_of(x[i], &a), q = op_of(y[i], &b); u32 s = p.s ^ q.s; if (a | b) { if (a == 2 || b == 2 || !p.m || !q.m) nan = 1; else if (s) ninf = 1; else pinf = 1; } else wide_add(&w, s, (u64)p.m * q.m, (int)(p.e + q.e)); }
  if (nan || (pinf && ninf)) return inf | 1u << (Q - 2); if (pinf) return inf; if (ninf) return inf | 1u << (Q + 7); return wide_to<BASE, Q>(&w); }
/* What the unit (window 38) says if its output is rounded to Q bits instead of 8: the register and its bound, both ends rounded. *n: passes, 100 + passes if exact software was needed. Same passes as cell_again. */
template <int Q> FN u32 ends(const Wide *w, Acc a, int K, int *same) { Wide p = *w, q = *w; u64 c = a.f ? (u64)((K + NTERM - 1) / NTERM) * (NTERM + 2) : 0; int e = (int)a.e - (WIN - 16); wide_add(&p, a.s, a.m, e); wide_add(&p, 0, c, e); wide_add(&q, a.s, a.m, e); wide_add(&q, 1, c, e); u32 r = wide_to<268, Q>(&p); *same = r == wide_to<268, Q>(&q); return r; }
template <int Q> FN u32 unit_to(const u16 *x, const u16 *y, int K, int *n) {
  int L = 0, i, D, hi = 0, same; Wide w; wide_zero(&w); *n = 1; for (i = 0; i < K; i++) { Num p = operand(x[i]), q = operand(y[i]); if (p.e == 255 || q.e == 255) { *n = 101; return dot_to<268, Q>(x, y, K); } if (p.m && q.m && (int)(p.e + q.e) > hi) hi = p.e + q.e; }
  Acc a = cell_pass(x, y, K, 0, 1 << 20); u32 r = ends<Q>(&w, a, K, &same); if (same) return r;
  while ((1 << L) < K + 1) L++; D = WIN - 15 - L;
  while (D >= 1 && *n + 2 <= MAXPASS) {
    int nx = 0; a = cell_pass(x, y, K, hi - D, hi); (*n)++; if (a.f) break; wide_add(&w, a.s, a.m, (int)a.e - (WIN - 16)); hi -= D;
    for (i = 0; i < K; i++) { Num p = operand(x[i]), q = operand(y[i]); int e = p.e + q.e; if (p.m && q.m && e <= hi && e > nx) nx = e; }
    if (!nx) return wide_to<268, Q>(&w); hi = nx; a = cell_pass(x, y, K, 0, hi); (*n)++; r = ends<Q>(&w, a, K, &same); if (same) return r; }
  *n += 100; return dot_to<268, Q>(x, y, K); }
#endif
