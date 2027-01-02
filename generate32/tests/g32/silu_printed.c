/* All 65,536 bf16 inputs of the printed silu16.c (ANSWER) against the record's table (tables/silu.bf16, MPFR, the exact value
   rounded once; NaN -> 0x7fc0). Counts compared / expected / differ and the flag 0x7fc1; FAILED unless all 65,536 are compared,
   none differs and the flag is never given.  usage: cc -O2 -DANSWER='"silu16.c"' silu_printed.c && ./a.out TABLE */
#include <stdio.h>
#include <stdint.h>
#include ANSWER
int main(int argc, char **argv) {
  static uint16_t t[65536]; FILE *f = fopen(argv[1], "rb");
  if (!f || fread(t, 2, 65536, f) != 65536) { printf("FAILED: cannot read the table\n"); return 1; }
  long compared = 0, differ = 0, flags = 0;
  for (uint32_t i = 0; i < 65536; i++) {
    uint16_t x = (uint16_t)i; uint32_t r = answer(&x, &x, 1); compared++;
    if (r == 0x7fc1) flags++;
    if (r != t[i]) { if (differ < 5) printf("differs: x %04x printed %04x table %04x\n", i, r, t[i]); differ++; }
  }
  printf("compared %ld expected 65536 differ %ld flag %ld\n", compared, differ, flags);
  int ok = compared == 65536 && differ == 0 && flags == 0;
  printf(ok ? "SILU PRINTED: ALL SAME\n" : "SILU PRINTED: FAILED\n"); return !ok;
}
