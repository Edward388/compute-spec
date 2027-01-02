/* The printed generate_g/sin32.c or cos32.c (compiled as C, linked in) against CORE-MATH's correctly rounded sinf / cosf on all
   2^32 inputs. WHICH = 0 sin, 1 cos (given with -DWHICH). CORE-MATH's NaN answers are read as the one NaN 0x7fc00000, as the
   record does. The answer 0x7fc00001 is the flag (compute again): counted and listed (the first 20); every other answer
   must equal CORE-MATH's.
   usage: trig_printed [name]   prints inputs / expected / flagged / mismatches; PASSED only if every input was compared and none differ. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "crmath.h"   /* compute-spec/pytorch/cr, given with -I */
extern "C" uint32_t answer(const uint32_t *x, const uint32_t *y, uint64_t n);
int main(int argc, char **argv) {
  const char *nm = WHICH ? "COS" : "SIN";
  unsigned long long bad = 0, seen = 0, flag = 0, first = 0; int have = 0; unsigned long long fl[20]; int nf = 0;
  #pragma omp parallel for reduction(+:bad,seen,flag) schedule(static)
  for (long long i = 0; i < (1ll << 32); i++) {
    uint32_t x = (uint32_t)i, r = answer(&x, &x, 1); float fx, fr; memcpy(&fx, &x, 4); fr = WHICH ? cr_cos(fx) : cr_sin(fx);
    uint32_t c; memcpy(&c, &fr, 4);
    if ((c & 0x7f800000u) == 0x7f800000u && (c & 0x7fffff)) c = 0x7fc00000u;   /* one NaN */
    seen++;
    if (r == 0x7fc00001u) { flag++;
      if (nf < 20) {   /* read without the lock first: only the first few take it */
        #pragma omp critical
        if (nf < 20) fl[nf++] = i; } }
    else if (r != c) { bad++;
      if (!have) {
        #pragma omp critical
        if (!have) { have = 1; first = i; } } } }
  printf("%s_PRINTED %s inputs %llu expected %llu flagged %llu decided %llu mismatches %llu", nm, argc > 1 ? argv[1] : "", seen, 1ull << 32, flag, seen - flag, bad);
  if (bad) printf(" first 0x%08llx", first);
  printf("\n");
  for (int k = 0; k < nf; k++) printf("FLAGGED 0x%08llx\n", fl[k]);
  int ok = seen == (1ull << 32) && bad == 0;
  printf("%s\n", ok ? "PASSED" : "FAILED"); return !ok; }
