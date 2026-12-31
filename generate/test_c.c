/* The printed C function against (1) right answers from exact fractions (one/cases.py) and (2) today's exact routine cell_exact in unit.h.
   usage: test_c file CASES | test_c random COUNT SEED | test_c speed      Counts what it compared; the caller compares that with what it expected. */
#include ANSWER      // the full path, given by the caller: with a plain name a file beside this one would be taken instead
#include "unit.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
static uint64_t st; static inline uint64_t rnd(void) { st += 0x9e3779b97f4a7c15ull; uint64_t z = st; z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9ull; z = (z ^ z >> 27) * 0x94d049bb133111ebull; return z ^ z >> 31; }
static uint16_t pick(int kind) { uint16_t s = rnd() & 0x8000, f = rnd() & 127; static const uint16_t ed[] = {0, 1, 127, 128, 129, 255, 0x3f80, 0x3f81, 0x7f7f, 0x7f7e, 0x7f00, 0x4000, 0x3f00, 0x7f80, 0x7fc0, 0x7f81};
  switch (kind) { case 0: return rnd(); case 1: return s | (120 + rnd() % 15) << 7 | f; case 2: return s | (rnd() % 60) << 7 | f; case 3: return s | (180 + rnd() % 75) << 7 | f; case 4: return s | ed[rnd() % 13]; default: return s | ed[rnd() % 16]; } }
int main(int n, char **a) {
  static uint16_t x[1 << 20], y[1 << 20]; long done = 0, diff = 0, kinds[4] = {0};
  if (!strcmp(a[1], "file")) { FILE *f = fopen(a[2], "r"); int K; unsigned p, q, r; if (!f) return 2;
    while (fscanf(f, "%d", &K) == 1) { for (int k = 0; k < K; k++) { if (fscanf(f, "%u %u", &p, &q) != 2) return 2; x[k] = p; y[k] = q; } if (fscanf(f, "%u", &r) != 1) return 2; done++; diff += answer(x, y, K) != r; }
    printf("FILE compared %ld different %ld\n", done, diff); }
  else if (!strcmp(a[1], "random")) { long N = atol(a[2]); st = strtoull(a[3], 0, 10) << 32;
    for (; done < N; done++) { int kind = rnd() % 6, K = done % 100000 == 0 ? 1 << 20 : 1 + rnd() % (done % 4 ? 8 : 64); for (int k = 0; k < K; k++) { x[k] = pick(kind); y[k] = pick(kind); }
      if (K > 1 && rnd() % 3 == 0) for (int k = 0; k + 1 < K; k += 2) { x[k + 1] = x[k] ^ 0x8000; y[k + 1] = y[k] ^ (rnd() % 9 == 0); }          /* large parts cancel */
      uint16_t u = answer(x, y, K), v = cell_exact(x, y, K); diff += u != v; kinds[(v & 0x7fff) > 0x7f80 ? 0 : (v & 0x7fff) == 0x7f80 ? 1 : (v & 0x7f80) ? 2 : 3]++; }
    printf("RANDOM compared %ld different %ld | NaN %ld infinite %ld normal %ld subnormal or zero %ld\n", done, diff, kinds[0], kinds[1], kinds[2], kinds[3]); }
  else { st = 1; int K = 4096; for (int k = 0; k < K; k++) { x[k] = pick(1); y[k] = pick(1); } unsigned s = 0; double t[3]; for (int w = 0; w < 2; w++) { struct timespec p, q; clock_gettime(CLOCK_MONOTONIC, &p); for (int i = 0; i < 2000; i++) { x[0] = i; s += w ? cell_exact(x, y, K) : answer(x, y, K); } clock_gettime(CLOCK_MONOTONIC, &q); t[w] = (q.tv_sec - p.tv_sec + 1e-9 * (q.tv_nsec - p.tv_nsec)) / 2000 / K * 1e9; }
    printf("SPEED one core, ns for a product: printed %.2f | today's exact routine %.2f | %u\n", t[0], t[1], s); }
  return diff != 0; }
