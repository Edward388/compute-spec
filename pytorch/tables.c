// Functions from bf16 to bf16: all 65,536 inputs, the exact value rounded once (half to even, subnormal results kept) by MPFR. usage: tables OUT_DIR
#include <mpfr.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>
static float F(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
int main(int c, char **v) { const char *N[] = {"silu", "sigmoid", "tanh", "cos", "sin", "exp", "rsqrt"};
  for (int f = 0; f < 7; f++) { uint16_t T[65536]; mpfr_t x, a, r; mpfr_init2(x, 8); mpfr_init2(a, 4000); mpfr_init2(r, 8);
    for (int u = 0; u < 65536; u++) { float g = F((uint32_t)u << 16); if (g != g) { T[u] = 0x7fc0; continue; } mpfr_set_emin(mpfr_get_emin_min()); mpfr_set_emax(mpfr_get_emax_max()); mpfr_set_flt(x, g, MPFR_RNDN);
      if (f < 2) { if (mpfr_inf_p(x)) mpfr_set_d(a, f == 1 ? (g > 0) : g > 0 ? g : -0.0, MPFR_RNDN); else { mpfr_neg(a, x, MPFR_RNDN); mpfr_exp(a, a, MPFR_RNDN); mpfr_add_ui(a, a, 1, MPFR_RNDN); if (f == 1) mpfr_ui_div(a, 1, a, MPFR_RNDN); else mpfr_div(a, x, a, MPFR_RNDN); } }
      else if (f == 2) mpfr_tanh(a, x, MPFR_RNDN); else if (f == 3) mpfr_cos(a, x, MPFR_RNDN); else if (f == 4) mpfr_sin(a, x, MPFR_RNDN); else if (f == 5) mpfr_exp(a, x, MPFR_RNDN); else mpfr_rec_sqrt(a, x, MPFR_RNDN);
      if (mpfr_nan_p(a)) { T[u] = 0x7fc0; continue; }
      mpfr_set_emin(-132); mpfr_set_emax(128); int t = mpfr_set(r, a, MPFR_RNDN); t = mpfr_check_range(r, t, MPFR_RNDN); mpfr_subnormalize(r, t, MPFR_RNDN); float y = mpfr_get_flt(r, MPFR_RNDN); uint32_t w; memcpy(&w, &y, 4); if (w & 0xffff) { printf("not a bf16 number: %s %04x\n", N[f], u); return 1; } T[u] = w >> 16; }
    char p[500]; snprintf(p, 500, "%s/%s.bf16", v[1], N[f]); FILE *o = fopen(p, "wb"); fwrite(T, 2, 65536, o); fclose(o); printf("%s written, silu-like check 0x3f80 -> %04x\n", N[f], T[0x3f80]); }
}
