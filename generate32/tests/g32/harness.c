/* Compares a printed function with the exact answers of gen.py, and with the CPU's own IEEE float operations.
   cc -O2 -DANSWER='"file.c"' [-DB16] harness.c ; ./a.out CASES.bin
   Without -ffast-math: the float operations of the CPU are IEEE, round to nearest even, with subnormals. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include ANSWER
#ifdef B16
typedef uint16_t R;
#else
typedef uint32_t R;
#endif
static uint32_t fbits(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static float ffrom(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static int isnan32(uint32_t u) { return ((u >> 23) & 255) == 255 && (u & 0x7fffff); }
static int isnan16(uint32_t u) { return ((u >> 7) & 255) == 255 && (u & 0x7f); }
int main(int argc, char **argv) {
  FILE *fi = fopen(argv[1], "rb"); if (!fi) { printf("FAILED: no cases\n"); return 1; }
  long cases = 0, bad = 0, ieee = 0, ieeebad = 0, prods = 0; uint32_t hdr[2];
  static uint32_t x[4096], y[4096];
  while (fread(hdr, 4, 2, fi) == 2) {
    uint32_t kind = hdr[0], K = hdr[1], want[2];
    if (K > 4096 || fread(x, 4, K, fi) != K || fread(y, 4, K, fi) != K || fread(want, 4, 2, fi) != 2) { printf("FAILED: short file\n"); return 1; }
    R got = answer(x, y, K);
#ifdef B16
    uint32_t w = want[1];
#else
    uint32_t w = want[0];
#endif
    cases++; prods += K;
    if ((uint32_t)got != w) { if (bad < 5) printf("MISMATCH kind %u K %u x0 %08x y0 %08x got %08x want %08x\n", kind, K, x[0], y[0], (uint32_t)got, w); bad++; }
#ifndef B16
    if (kind == 1 || kind == 2) {          /* the CPU: one product, or one sum */
      uint32_t c = kind == 1 ? fbits(ffrom(x[0]) * ffrom(y[0])) : fbits(ffrom(x[0]) + ffrom(x[1]));
      int same = isnan32(c) ? isnan32(got) : c == got;
      ieee++; if (!same) { if (ieeebad < 5) printf("IEEE DIFFERS kind %u x %08x %08x got %08x cpu %08x\n", kind, x[0], kind == 1 ? y[0] : x[1], (uint32_t)got, c); ieeebad++; }
    }
#else
    if (kind == 3) {                       /* fp32 to bf16, nearest even: the usual bit formula */
      uint32_t u = x[0], c = isnan32(u) ? 0x7fc0 | ((u >> 16) & 0x8000) : (u + 0x7fff + ((u >> 16) & 1)) >> 16;
      int same = isnan32(u) ? isnan16(got) : c == got;
      ieee++; if (!same) { if (ieeebad < 5) printf("CONVERSION DIFFERS x %08x got %04x formula %04x\n", u, (uint32_t)got, c); ieeebad++; }
    }
#endif
  }
  printf("cases %ld products %ld mismatches %ld | IEEE compared %ld differ %ld\n", cases, prods, bad, ieee, ieeebad);
  if (bad == 0 && ieeebad == 0 && cases > 0) { printf("PASSED\n"); return 0; }
  printf("FAILED\n"); return 1;
}
