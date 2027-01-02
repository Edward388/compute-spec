/* The integer method of One/G/Rsqrt.lean (rsqrt_nearest), written by hand in C as a model of the program to be printed,
   compared with CORE-MATH's correctly rounded rsqrtf on all 2^32 inputs. This checks the choice of T and the word sizes;
   the printed program will be compared the same way. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "crmath.h"   /* compute-spec/pytorch/cr, given with -I */
typedef unsigned __int128 U;
static uint64_t isqrt(U a) { /* floor of the square root, bit by bit, 64 steps */
  U r = 0, b = (U)1 << 126;
  while (b > a) b >>= 2;
  while (b) { if (a >= r + b) { a -= r + b; r = (r >> 1) + b; } else r >>= 1; b >>= 2; }
  return (uint64_t)r; }
static uint32_t method(uint32_t x) {
  uint32_t e = (x >> 23) & 255, f = x & 0x7fffff, s = x >> 31;
  if (e == 255) return f ? 0x7fc00000u : (s ? 0x7fc00000u : 0u);       /* NaN; +inf -> +0; -inf -> NaN */
  uint64_t m = e ? (0x800000 | f) : f; int k = e ? e - 1 : 0;           /* size of x = m 2^k units of 2^-149 */
  if (m == 0) return s ? 0xff800000u : 0x7f800000u;
  if (s) return 0x7fc00000u;
  uint64_t S = m << (k & 1); int j = k >> 1;                           /* size = S 4^j, S < 2^25 (rsqrt_scaled) */
  int L = 63 - __builtin_clzll(S);                                     /* 2^L <= S < 2^(L+1) */
  int T = L + 47; if (T % 2 == 0) T++;                                  /* odd, S 2^46 <= 2^T < S 2^48 */
  U P = (U)1 << T; uint64_t q = isqrt(P / S);
  U t = (U)(2 * q + 1) * (2 * q + 1) * S; uint64_t n = q + (t < 4 * P ? 1 : 0);
  int d = (447 - T - 2 * j) / 2;                                        /* value n 2^d units of 2^-149 */
  while (n >= (1u << 24)) { n >>= 1; d++; }                             /* n = 2^24 only, exact */
  /* n in [2^23, 2^24): biased exponent d + 1, fraction n - 2^23 */
  return (uint32_t)((d + 1) << 23) | (uint32_t)(n - 0x800000); }
int main(void) {
  unsigned long long bad = 0, seen = 0, first = 0; int have = 0;
  #pragma omp parallel for reduction(+:bad,seen) schedule(static)
  for (long long i = 0; i < (1ll << 32); i++) {
    uint32_t x = (uint32_t)i, r = method(x); float fx, fr; memcpy(&fx, &x, 4); fr = cr_rsqrt(fx); uint32_t c; memcpy(&c, &fr, 4);
    if ((c & 0x7f800000u) == 0x7f800000u && (c & 0x7fffff)) c = 0x7fc00000u;   /* one NaN */
    seen++; if (r != c) { bad++;
      #pragma omp critical
      if (!have) { have = 1; first = i; } } }
  printf("RSQRT_METHOD inputs %llu expected %llu mismatches %llu", seen, 1ull << 32, bad);
  if (bad) printf(" first 0x%08llx", first);
  printf("\n%s\n", (seen == (1ull << 32) && bad == 0) ? "PASSED" : "FAILED"); return !(seen == (1ull << 32) && bad == 0); }
