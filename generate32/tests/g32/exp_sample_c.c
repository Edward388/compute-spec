/* The printed exp32.c on the inputs of exp_alg_sample.lean, read from stdin ("x" in hex, one a line); prints "x answer". */
#include <stdint.h>
#include <stdio.h>
uint32_t answer(const uint32_t *x, const uint32_t *y, uint64_t n);
int main(void) { unsigned x, r; char a[64], b[64]; while (scanf("%63s %63s", a, b) == 2) { sscanf(a, "%x", &x); uint32_t u = x; r = answer(&u, &u, 1); printf("%08x %08x\n", x, r); } return 0; }
