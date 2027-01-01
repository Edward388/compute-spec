// fv2_round_fast == fv2_round for every E in -200..200 and many P: all |P| < 2^12, then random P up to 2^53 with the edge values. gcc -O2 test_fv2_round_fast.c && ./a.out
#include <stdio.h>
#include "fv2_round_fast.h"
static unsigned long long s = 88172645463325252ULL; static unsigned long long rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }
int main(void) {
    long long n = 0, bad = 0;
    for (int E = -200; E <= 200; E++) {
        for (long long P = -4096; P <= 4096; P++) { n++; bad += fv2_round(P, E) != fv2_round_fast(P, E); }
        for (int i = 0; i < 20000; i++) { int b = 1 + rnd() % 53; long long P = (long long)(rnd() & ((1ULL << b) - 1)); if (rnd() & 1) P = -P; n++; bad += fv2_round(P, E) != fv2_round_fast(P, E); }
        long long edge[] = {(1LL << 53) - 1, -((1LL << 53) - 1), 255, 256, 257, 383, 384, 385, 511, 512, 513};
        for (int i = 0; i < 11; i++) { n++; bad += fv2_round(edge[i], E) != fv2_round_fast(edge[i], E); }
    }
    printf("ROUNDFAST compared %lld, different %lld | %s\n", n, bad, bad ? "FAIL" : "PASS"); return bad != 0;
}
