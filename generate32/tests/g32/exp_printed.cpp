/* The printed generate_g/exp32.c (compiled as C, linked in) against CORE-MATH's correctly rounded expf on all 2^32 inputs.
   The answer 0x7fc00001 is the flag (compute again); it is counted, and every other answer must equal CORE-MATH's.
   usage: exp_printed [name]   prints compared / expected / flagged / mismatches; PASSED only if every input was compared and none differ. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "crmath.h"   /* compute-spec/pytorch/cr, given with -I */
extern "C" uint32_t answer(const uint32_t *x, const uint32_t *y, uint64_t n);
int main(int argc, char **argv) {
  unsigned long long bad = 0, seen = 0, flag = 0, first = 0, firstf = 0; int have = 0, havef = 0;
  #pragma omp parallel for reduction(+:bad,seen,flag) schedule(static)
  for (long long i = 0; i < (1ll << 32); i++) {
    uint32_t x = (uint32_t)i, r = answer(&x, &x, 1); float fx, fr; memcpy(&fx, &x, 4); fr = cr_exp(fx); uint32_t c; memcpy(&c, &fr, 4);
    if ((c & 0x7f800000u) == 0x7f800000u && (c & 0x7fffff)) c = 0x7fc00000u;   /* one NaN */
    seen++;
    if (r == 0x7fc00001u) { flag++;
      #pragma omp critical
      if (!havef) { havef = 1; firstf = i; } }
    else if (r != c) { bad++;
      #pragma omp critical
      if (!have) { have = 1; first = i; } } }
  printf("EXP_PRINTED %s inputs %llu expected %llu flagged %llu decided %llu mismatches %llu", argc > 1 ? argv[1] : "", seen, 1ull << 32, flag, seen - flag, bad);
  if (bad) printf(" first 0x%08llx", first);
  if (flag) printf(" first_flagged 0x%08llx", firstf);
  printf("\n%s\n", (seen == (1ull << 32) && bad == 0) ? "PASSED" : "FAILED"); return !(seen == (1ull << 32) && bad == 0); }
