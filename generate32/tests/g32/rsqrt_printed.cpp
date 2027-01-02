/* The printed generate_g/rsqrt32.c (compiled as C, linked in) against CORE-MATH's correctly rounded rsqrtf on all 2^32 inputs.
   usage: rsqrt_printed [name]   prints compared / expected / mismatches; PASSED only if every input was compared and none differ. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "crmath.h"   /* compute-spec/pytorch/cr, given with -I */
extern "C" uint32_t answer(const uint32_t *x, const uint32_t *y, uint64_t n);
int main(int argc, char **argv) {
  unsigned long long bad = 0, seen = 0, first = 0; int have = 0;
  #pragma omp parallel for reduction(+:bad,seen) schedule(static)
  for (long long i = 0; i < (1ll << 32); i++) {
    uint32_t x = (uint32_t)i, r = answer(&x, &x, 1); float fx, fr; memcpy(&fx, &x, 4); fr = cr_rsqrt(fx); uint32_t c; memcpy(&c, &fr, 4);
    if ((c & 0x7f800000u) == 0x7f800000u && (c & 0x7fffff)) c = 0x7fc00000u;   /* one NaN */
    seen++; if (r != c) { bad++;
      #pragma omp critical
      if (!have) { have = 1; first = i; } } }
  printf("RSQRT_PRINTED %s inputs %llu expected %llu mismatches %llu", argc > 1 ? argv[1] : "", seen, 1ull << 32, bad);
  if (bad) printf(" first 0x%08llx", first);
  printf("\n%s\n", (seen == (1ull << 32) && bad == 0) ? "PASSED" : "FAILED"); return !(seen == (1ull << 32) && bad == 0); }
