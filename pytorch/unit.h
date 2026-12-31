/* The recommended unit in software: scale only moves up, window 38, 8 products per clock step (Lean: KC/Up.lean, KC/Out.lean). Its inputs must be normal numbers or zeros:
   refused() is the check at the entrance of the matrix product. With -DUNIT_ALL: the unit that takes any bf16 input (KC/Subnormal.lean, KC/Full.lean), no check needed.
   The same text is compiled for the CPU (C++) and for the GPU (CUDA). Only integers are used, so there is nothing a compiler may round differently.
   Every function names the Lean definition it follows; test_unit.py compares them with Lean. */
#ifndef CSPEC_UNIT_H
#define CSPEC_UNIT_H
#ifndef FN
#define FN static inline
#endif
typedef unsigned long long u64; typedef long long i64; typedef unsigned int u32; typedef unsigned short u16;
#ifndef WIN
#define WIN 38
#endif
#define CARRY 4
#define NTERM 8
#ifdef UNIT_ALL
#define START_E 126
#else
#define START_E 0
#endif
#define EMAX_FIELD 255

FN int bitlen(u64 x) {
#if defined(__CUDA_ARCH__) || defined(__CUDACC_RTC__) || defined(__HIP__)
  return 64 - __clzll(x);
#else
  return x ? 64 - __builtin_clzll(x) : 0;
#endif
}
/* operand (KC/Subnormal.lean): stored fields -> sign, 8-bit significand, exponent; subnormals keep hidden bit 0 and exponent 1 */
typedef struct { u32 s, m, e; } Num;
FN Num operand(u16 a) { Num r; u32 ef = (a >> 7) & 255, fr = a & 127; r.s = a >> 15; r.m = ef ? fr | 128 : fr; r.e = ef ? ef : 1; return r; }

typedef struct { u32 s; u64 m; u32 e, f, p; } Acc;      /* 1 + 38 + 10 + 1 + 1 = 51 register bits */
FN Acc acc_zero(void) { Acc a; a.s = 0; a.m = 0; a.e = START_E; a.f = 0; a.p = 0; return a; }

/* fullStep = upStep + the bit for infinity and NaN. take: bit i set = product i enters, else it enters as zero (used by the later passes). */
FN Acc unit_step(Acc a, const u16 *x, long sx, const u16 *y, long sy, u32 take) {
  u32 ps[NTERM], pm[NTERM], pe[NTERM]; u32 T = a.e; int i;
  for (i = 0; i < NTERM; i++) {
    u16 u = x[i * sx], v = y[i * sy]; Num p = operand(u), q = operand(v);
    if (!((take >> i) & 1)) { ps[i] = pm[i] = pe[i] = 0; continue; }
    a.p |= (p.e == EMAX_FIELD) | (q.e == EMAX_FIELD);
    ps[i] = p.s ^ q.s; pm[i] = p.m * q.m; pe[i] = p.e + q.e; if (pm[i] && pe[i] > T) T = pe[i];
  }
  u64 pos = 0, neg = 0; u32 lost = 0;
  for (i = 0; i <= NTERM; i++) {
    u64 m = i < NTERM ? (u64)pm[i] << (WIN - 16) : a.m; u32 s = i < NTERM ? ps[i] : a.s, d = m ? T - (i < NTERM ? pe[i] : a.e) : 0;
    u64 k = d < WIN ? m >> d : 0; lost |= (d < WIN ? k << d : 0) != m; if (s) neg += k; else pos += k;
  }
  Acc r; r.s = pos < neg; u64 mag = r.s ? neg - pos : pos - neg; int b = bitlen(mag), z = b > WIN ? b - WIN : 0;       /* renorm: right by at most CARRY */
  r.m = mag >> z; r.e = T + z; r.f = a.f | lost | ((r.m << z) != mag); r.p = a.p; return r;
}
FN u64 mask_low(int n) { return n >= 64 ? ~0ull : (1ull << n) - 1; }
/* roundTop (KC/Out.lean), W = 39 bits, 8 kept, half to even */
FN u32 round_top(u64 x) { const int W = WIN + 1, q = 8; u32 top = (u32)(x >> (W - q)); u32 half = (u32)(x >> (W - q - 1)) & 1; u32 rest = (x & mask_low(W - q - 1)) != 0; return top + (half & (rest | (top & 1))); }
#ifdef UNIT_ALL
/* outputFull = finishS with errUp. steps: clock steps done; K = 10 * steps. Returns 17 bits: the bf16 number, then "not sure". */
FN u32 unit_out(Acc a, u32 steps) {
  const int W = WIN + 1; const u64 MW = (1ull << W) - 1; u64 m = a.m, err = a.f ? (u64)steps * (NTERM + 2) : 0; u64 hi = (m + err) & MW;
  int n = hi ? W - bitlen(hi) : 63, L = (int)a.e - 126, neg = L < 0, t = !neg && L < n ? L : n;                  /* L: moves to the left until the field is 1 */
  int sub = !neg && L < n; u64 l = ((m - err) & MW) << t & MW; u32 A = round_top(hi << t & MW), B = round_top(l), E = (u32)(L + 1 - t + (int)(A >> 8)) & 4095;
  int inf = 254 < E, small = A < 128, below = !sub && !((l >> (W - 1)) & 1), bad = a.p | neg | below | !(err < m), exact0 = m == 0 && err == 0;
  u32 ex = small ? 0 : inf ? 255 : E & 255, f = small ? A & 127 : inf ? 0 : A & 127;
  return (a.s << 15 | ex << 7 | f) << 1 | (exact0 && !a.p ? 0 : (u32)(bad | (A != B)));
}
#else
/* output (KC/Out.lean, "up") = finish with errUp. A result below the normal numbers is "not sure". */
FN u32 unit_out(Acc a, u32 steps) {
  const int W = WIN + 1; const u64 MW = (1ull << W) - 1; u64 m = a.m, err = a.f ? (u64)steps * (NTERM + 2) : 0; u64 hi = (m + err) & MW; int n = hi ? W - bitlen(hi) : 63;
  u64 l = ((m - err) & MW) << n & MW; u32 A = round_top(hi << n & MW), B = round_top(l), up = A >> 8, E = (u32)((int)a.e + 3971 - n + (int)up) & 4095, neg = E >> 11;
  int low = neg || E == 0, inf = !neg && 254 < E, none = hi == 0 || low, bad = !((l >> (W - 1)) & 1) || !(err < m);
  u32 ex = none ? 0 : inf ? 255 : E & 255, f = none || inf || up ? 0 : A & 127;
  return (a.s << 15 | ex << 7 | f) << 1 | (m == 0 && err == 0 ? 0 : (u32)(bad || low || A != B));
}
#endif
/* the check at the entrance: subnormal, infinity or NaN */
FN int refused(u16 a) { u32 e = (a >> 7) & 255; return e == 255 || (e == 0 && (a & 127)); }

/* ---- software around the unit: later passes, and once exactly ---- */
#define LIMBS 18
/* exact sum in units of 2^-268 (last place of the product of two subnormals), 32-bit limbs with lazy carries; good for 2^31 additions */
typedef struct { i64 v[LIMBS]; } Wide;
FN void wide_zero(Wide *w) { int i; for (i = 0; i < LIMBS; i++) w->v[i] = 0; }
FN void wide_add(Wide *w, u32 s, u64 m, int e) {       /* +- m * 2^e, m < 2^39 */
  int k = e >> 5, r = e & 31; u64 lo = (m & 0xffffffffull) << r, hi = (m >> 32) << r; i64 sg = s ? -1 : 1;
  w->v[k] += sg * (i64)(lo & 0xffffffffull); if (k + 1 < LIMBS) w->v[k + 1] += sg * (i64)((lo >> 32) + (hi & 0xffffffffull)); if (k + 2 < LIMBS) w->v[k + 2] += sg * (i64)(hi >> 32);
}
/* half to even, subnormal results, infinity if too large */
FN u16 wide_round(const Wide *w) {
  u32 d[LIMBS]; i64 c = 0; int i, h = -1; u32 s; for (i = 0; i < LIMBS; i++) { c += w->v[i]; d[i] = (u32)c; c >>= 32; }
  s = c < 0; if (s) { u64 b = 1; for (i = 0; i < LIMBS; i++) { b += (u32)~d[i]; d[i] = (u32)b; b >>= 32; } }
  for (i = LIMBS - 1; i >= 0; i--) if (d[i]) { h = 32 * i + bitlen(d[i]) - 1; break; }
  if (h < 0) return 0;
  int p = h - 7 > 135 ? h - 7 : 135; u32 q = 0, half, rest = 0; for (i = 0; i < 8; i++) if (p + i <= h) q |= ((d[(p + i) >> 5] >> ((p + i) & 31)) & 1) << i;
  half = (d[(p - 1) >> 5] >> ((p - 1) & 31)) & 1; for (i = 0; i < (p - 1) >> 5; i++) rest |= d[i]; rest |= d[(p - 1) >> 5] & (u32)mask_low((p - 1) & 31);
  q += half & ((rest != 0) | (q & 1)); u32 f = p - 135; if (q >= 256) { q >>= 1; f++; } if (q >= 128) f++; else f = 0; if (f >= 255) return (u16)(s << 15 | 255 << 7); return (u16)(s << 15 | f << 7 | (q & 127));
}
/* the exact answer, written without the unit; infinities and NaN by the IEEE rules */
FN u16 cell_exact(const u16 *x, const u16 *y, int K) {
  Wide w; wide_zero(&w); int i, nan = 0, pinf = 0, ninf = 0;
  for (i = 0; i < K; i++) { Num p = operand(x[i]), q = operand(y[i]); u32 s = p.s ^ q.s;
    if (p.e == 255 || q.e == 255) { if ((p.e == 255 && p.m != 128) || (q.e == 255 && q.m != 128) || p.m == 0 || q.m == 0) nan = 1; else if (s) ninf = 1; else pinf = 1; }
    else wide_add(&w, s, (u64)p.m * q.m, p.e + q.e); }
  if (nan || (pinf && ninf)) return 0x7fc0; if (pinf) return 0x7f80; if (ninf) return 0xff80; return wide_round(&w);
}
/* one pass of the unit over the products whose exponent lies in (lo, hi] */
FN Acc cell_pass(const u16 *x, const u16 *y, int K, int lo, int hi) {
  Acc a = acc_zero(); int i, j;
  for (i = 0; i < K; i += NTERM) { u32 take = 0; u16 u[NTERM], v[NTERM]; for (j = 0; j < NTERM; j++) { u[j] = v[j] = 0; if (i + j < K) { Num p = operand(x[i + j]), q = operand(y[i + j]); int e = p.e + q.e; u[j] = x[i + j]; v[j] = y[i + j]; if (e > lo && e <= hi) take |= 1u << j; } }
    a = unit_step(a, u, 1, v, 1, take); }
  return a;
}
FN u32 cell_first(const u16 *x, const u16 *y, int K) {
  Acc a = acc_zero(); int i, j;
  for (i = 0; i + NTERM <= K; i += NTERM) a = unit_step(a, x + i, 1, y + i, 1, 0xff);
  if (i < K) { u16 u[NTERM], v[NTERM]; for (j = 0; j < NTERM; j++) { u[j] = i + j < K ? x[i + j] : 0; v[j] = i + j < K ? y[i + j] : 0; } a = unit_step(a, u, 1, v, 1, 0xff); }
  return unit_out(a, (K + NTERM - 1) / NTERM);
}
#ifndef MAXPASS
#define MAXPASS 8
#endif
/* An undecided output. Exact passes (products within D of the largest exponent left; KC/Passes.lean: such a pass loses nothing) are added up exactly, then one pass over what is left with its bound.
   Settled when both ends of the bound round to the same number. After MAXPASS passes, or with an infinity or NaN among the inputs: once exactly in software. *n: passes used, 100 + passes if software was needed. */
FN u16 cell_again(const u16 *x, const u16 *y, int K, int *n) {
  int L = 0, i, D, hi; Wide w; Acc a; while ((1 << L) < K + 1) L++; D = WIN - 15 - L; wide_zero(&w); *n = 1; hi = 0;
  for (i = 0; i < K; i++) { Num p = operand(x[i]), q = operand(y[i]); if (p.e == 255 || q.e == 255) { *n += 100; return cell_exact(x, y, K); } if (p.m && q.m && (int)(p.e + q.e) > hi) hi = p.e + q.e; }
  while (D >= 1 && *n + 2 <= MAXPASS) {
    int nx = 0; a = cell_pass(x, y, K, hi - D, hi); (*n)++; if (a.f) break;
    wide_add(&w, a.s, a.m, (int)a.e - (WIN - 16)); hi -= D;
    for (i = 0; i < K; i++) { Num p = operand(x[i]), q = operand(y[i]); int e = p.e + q.e; if (p.m && q.m && e <= hi && e > nx) nx = e; }
    if (!nx) return wide_round(&w);
    hi = nx; a = cell_pass(x, y, K, 0, hi); (*n)++;
    { Wide p = w, q = w; u64 c = a.f ? (u64)((K + NTERM - 1) / NTERM) * (NTERM + 2) : 0; int e = (int)a.e - (WIN - 16); u16 r1, r2;
      wide_add(&p, a.s, a.m, e); wide_add(&p, 0, c, e); wide_add(&q, a.s, a.m, e); wide_add(&q, 1, c, e); r1 = wide_round(&p); r2 = wide_round(&q); if (r1 == r2) return r1; }
  }
  *n += 100; return cell_exact(x, y, K);
}
#endif
