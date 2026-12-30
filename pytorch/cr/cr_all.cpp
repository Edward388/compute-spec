// CPU side of the full test: the port and the unchanged originals over a range of bit patterns, and MPFR on every STEP-th one.
#include "crmath.h"
#include <mpfr.h>
extern "C" { float o_cosf(float); float o_sinf(float); float o_expf(float); float o_rsqrtf(float); }
static float port(int f, float x) { return f == 0 ? cr_cos(x) : f == 1 ? cr_sin(x) : f == 2 ? cr_exp(x) : cr_rsqrt(x); }
static float orig(int f, float x) { return cm_nan(f == 0 ? o_cosf(x) : f == 1 ? o_sinf(x) : f == 2 ? o_expf(x) : o_rsqrtf(x)); }
static uint32_t B(float x) { b32u32_u t; t.f = x; return t.u; }
static float F(uint32_t u) { b32u32_u t; t.u = u; return t.f; }
extern "C" void range(int f, uint32_t from, long n, uint32_t *p, uint32_t *o) {
#pragma omp parallel for schedule(static)
  for (long i = 0; i < n; i++) { p[i] = B(port(f, F(from + (uint32_t)i))); o[i] = B(orig(f, F(from + (uint32_t)i))); }
}
// exact value rounded once to fp32 (subnormal results too), by MPFR
extern "C" long exact(int f, long step, long start, long *compared, uint32_t *first) {
  long bad = 0, cnt = 0; uint32_t fb = 0;
#pragma omp parallel reduction(+ : bad, cnt)
  { mpfr_set_emin(-148); mpfr_set_emax(128); mpfr_t a, r; mpfr_init2(a, 24); mpfr_init2(r, 24);
#pragma omp for schedule(dynamic, 4096)
    for (long u = start; u < (1L << 32); u += step) { float x = F((uint32_t)u), y; 
      if (x != x) y = F(0x7fc00000u); else {
        mpfr_set_emin(-1000); mpfr_set_flt(a, x, MPFR_RNDN); mpfr_set_emin(-148);
        int t = f == 0 ? mpfr_cos(r, a, MPFR_RNDN) : f == 1 ? mpfr_sin(r, a, MPFR_RNDN) : f == 2 ? mpfr_exp(r, a, MPFR_RNDN) : mpfr_rec_sqrt(r, a, MPFR_RNDN); mpfr_subnormalize(r, t, MPFR_RNDN); y = cm_nan(mpfr_get_flt(r, MPFR_RNDN)); }
      cnt++; if (B(y) != B(port(f, x))) { bad++;
#pragma omp critical
        if (!fb) fb = (uint32_t)u; } }
    mpfr_clear(a); mpfr_clear(r); }
  *compared = cnt; *first = fb; return bad;
}
