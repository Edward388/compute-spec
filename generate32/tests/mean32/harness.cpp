// Tests the printed mean32.c (compiled apart as C, its answer() renamed mean32_answer) against mean_row of the record
// library (compute-spec/pytorch/sameops.h). usage: harness ROWS SEED [stop]   (stop: end at the first difference)
// Prints rows compared / expected / differing; ends with PASSED only if every row was compared and none differ.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <cmath>
#include "sameops.h"
extern "C" uint32_t mean32_answer(const uint32_t *x, const uint32_t *y, uint64_t n);
static uint64_t st;
static uint64_t rnd() { uint64_t z = (st += 0x9e3779b97f4a7c15ull); z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull; z = (z ^ (z >> 27)) * 0x94d049bb133111ebull; return z ^ (z >> 31); }
static uint32_t mk(uint32_t s, uint32_t e, uint32_t f) { return (s << 31) | (e << 23) | (f & 0x7fffff); }
static uint32_t fin_any() { uint32_t u; do u = (uint32_t)rnd(); while (((u >> 23) & 255) == 255); return u; }
static uint32_t band(int lo, int hi) { return mk(rnd() & 1, lo + rnd() % (hi - lo + 1), (uint32_t)rnd()); }
static int len() { int k = rnd() % 10; if (k == 0) return 1024; if (k == 1) return 2048; if (k == 2) return 128; if (k == 3) return 1 + rnd() % 8; return 1 + rnd() % 4096; }
static int kinds[16]; static long fallback;
static uint32_t val(uint64_t mant, int e) { float f = ldexpf((float)mant, e); uint32_t u; memcpy(&u, &f, 4); return u; }   // mant < 2^24: exact
static int pow2len() { return 4 << (rnd() % 11); }
// the exact sum lies half an fp64 step above the middle of two fp32 numbers, give or take a tiny number far below: rounding the sum to fp64 decides
static int sum_tie(uint32_t *x) {
  int n = pow2len(), E = -100 + (int)(rnd() % 150), k = 1 + rnd() % 80, i; uint64_t mm = (1u << 23) | (rnd() & 0x7fffff);
  for (i = 0; i < n; i++) x[i] = 0;
  x[0] = val(mm, E); x[1] = val(1, E - 1); x[2] = val(1, E - 30);
  int t = rnd() % 3; if (t && E - 30 - k >= -149) x[3] = val(1, E - 30 - k) | (t == 2 ? 0x80000000u : 0);
  if (rnd() & 1) for (i = 0; i < 4; i++) x[i] ^= 0x80000000u & (x[i] ? 0xffffffffu : 0);
  for (i = 0; i < 4; i++) { int j = rnd() % n; uint32_t s = x[i]; x[i] = x[j]; x[j] = s; }
  return n;
}
// n > 1024: a (an fp64 number, the sum of three fp32 numbers) divided by n lies within 2^-10 of an fp64 step of the point half an fp64 step
// above the middle of two fp32 numbers: only the rest of the division decides
static int quot_tie(uint32_t *x) {
  // only n a little below a power of two can come this close (the middle has 28 zero bits at its end)
  int n = 0, E = -60 + (int)(rnd() % 100), i; unsigned __int128 P, A; int sh;
  for (int tries = 0; ; tries++) {
    if (tries == 100000) { fallback++; n = 1 + rnd() % 4096; for (i = 0; i < n; i++) x[i] = band(100, 150); return n; }
    n = (1 << (11 + rnd() % 2)) - 1 - (int)(rnd() % 3);
    uint64_t mm = (1u << 23) | (rnd() & 0x7fffff), H = (2 * mm + 1) << 28;   // the middle of two fp32 numbers, 53 bits, units u = 2^(E-29)
    P = (unsigned __int128)n * ((rnd() & 1) ? 2 * H + 1 : 2 * H - 1);       // n times (a point half a step above or below it) in units u/2
    int bl = 0; while ((P >> bl) > 1) bl++; sh = bl + 1 - 54;                 // a = A 2^sh u with A of 53 bits: A = round(P / 2^(sh+1))
    A = (P + ((unsigned __int128)1 << sh)) >> (sh + 1);
    unsigned __int128 q = A << (sh + 1); unsigned __int128 d = q > P ? q - P : P - q;
    if (d >= 1 && d * 1024 < (unsigned __int128)n && (A >> 53) == 0) break;
  }
  uint64_t a = (uint64_t)A; int e = E - 29 + sh;
  for (i = 0; i < n; i++) x[i] = 0;
  x[0] = val(a >> 29, e + 29); x[1] = val((a >> 5) & 0xffffff, e + 5); x[2] = val(a & 31, e);
  if (rnd() & 1) for (i = 0; i < 3; i++) x[i] ^= 0x80000000u & (x[i] ? 0xffffffffu : 0);
  return n;
}
static const char *kname[16] = {"random bits", "one band", "subnormal", "cancel", "near overflow", "zeros", "specials", "model", "ties", "short", "wide bands", "one sign", "sum tie", "quotient tie"};
static int row(uint32_t *x, int kind) {
  int n = len(), i;
  switch (kind) {
  case 0: n = 1 + rnd() % 16; for (i = 0; i < n; i++) x[i] = (uint32_t)rnd(); break;           // NaN, infinities, anything
  case 1: { int e = 1 + rnd() % 254, w = rnd() % 8; for (i = 0; i < n; i++) x[i] = band(e - w < 1 ? 1 : e - w, e); } break;
  case 2: for (i = 0; i < n; i++) x[i] = (rnd() % 4) ? mk(rnd() & 1, 0, (uint32_t)rnd() >> (rnd() % 24)) : band(1, 3); break;
  case 3: { int e = 1 + rnd() % 254; for (i = 0; i + 1 < n; i += 2) { x[i] = band(e, e); x[i + 1] = x[i] ^ 0x80000000u; if (rnd() % 3 == 0) x[i + 1] += (rnd() % 5) - 2; }
            if (i < n) x[i] = (rnd() & 1) ? band(1, e) : mk(rnd() & 1, 0, (uint32_t)rnd()); } break;
  case 4: { int s = rnd() % 4 ? (int)(rnd() & 1) : -1; for (i = 0; i < n; i++) x[i] = mk(s < 0 ? rnd() & 1 : s, 250 + rnd() % 5, rnd() % 3 ? 0x7fffff : (uint32_t)rnd()); } break;
  case 5: for (i = 0; i < n; i++) x[i] = (rnd() & 1) << 31; break;
  case 6: for (i = 0; i < n; i++) x[i] = band(100, 150);
          for (int k = 1 + rnd() % 3; k > 0; k--) { int j = rnd() % n, t = rnd() % 5; x[j] = t == 0 ? 0x7f800000u : t == 1 ? 0xff800000u : t == 2 ? mk(rnd() & 1, 255, 1 + (uint32_t)rnd() % 0x7fffff) : t == 3 ? 0x7fc00000u : 0xffc00000u; } break;
  case 7: for (i = 0; i < n; i++) x[i] = band(110, 133); break;                                    // model-like sizes, 1e-5 .. 1e2
  case 8: { n = 1 << (rnd() % 12); uint32_t a = band(2, 252); int ea = (a >> 23) & 255; int d = 24 + rnd() % 32;
            uint32_t h = ea - d >= 1 ? mk((a >> 31) ^ (rnd() & 1), ea - d, rnd() % 2 ? 0 : (uint32_t)rnd()) : mk(rnd() & 1, 0, 1 + rnd() % 8);
            for (i = 0; i < n; i++) x[i] = (i & 1) ? h : a; if (n == 1) { x[0] = a; n = 2; x[1] = h; } } break;  // sums halfway between two numbers
  case 9: n = rnd() % 4 + 1; for (i = 0; i < n; i++) x[i] = fin_any(); break;
  case 10: for (i = 0; i < n; i++) x[i] = fin_any(); break;
  case 11: for (i = 0; i < n; i++) x[i] = band(1, 254) & 0x7fffffffu; break;
  case 12: n = sum_tie(x); break;
  default: n = quot_tie(x); break;
  }
  return n;
}
int main(int argc, char **argv) {
  long rows = atol(argv[1]); st = strtoull(argv[2], 0, 10); int stop = argc > 3;
  static uint32_t x[4096 + 8]; long cmp = 0, bad = 0; int shown = 0;
  { uint32_t r = mean32_answer(x, x, 0); float m = mean_row((const float *)x, 0); uint32_t e; memcpy(&e, &m, 4); cmp++; if (r != e) { bad++; printf("n=0: printed %08x record %08x\n", r, e); } }
  for (long t = 0; t < rows; t++) {
    int kind = rnd() % 14, n = row(x, kind); kinds[kind]++;
    uint32_t r = mean32_answer(x, x, (uint64_t)n); float m = mean_row((const float *)x, n); uint32_t e; memcpy(&e, &m, 4); cmp++;
    if (r != e) { bad++; if (shown++ < 5) printf("DIFF kind %s n=%d: printed %08x record %08x (x0 %08x)\n", kname[kind], n, r, e, x[0]); if (stop) break; }
  }
  for (int k = 0; k < 14; k++) printf("kind %-14s %d rows\n", kname[k], kinds[k]);
  printf("quotient-tie rows not found (random rows in their place): %ld\n", fallback);
  long expected = rows + 1;
  printf("rows compared %ld / expected %ld / differing %ld\n", cmp, expected, bad);
  if (cmp == expected && bad == 0) { printf("PASSED\n"); return 0; }
  printf("FAILED\n"); return 1;
}
