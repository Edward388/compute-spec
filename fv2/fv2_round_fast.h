// fv2_round with the bit length from clz: whole numbers only, the same result as the loop of fv2_round (stage3/test_fv2_mfma_cpu.c checks it on the CPU).
#ifndef FV2_ROUND_FAST_H
#define FV2_ROUND_FAST_H
#include "fv2_join.h"
// P * 2^E to bf16 as fv2_round, with the bit length from clz (whole numbers only; the same result as the loop)
FV2_FN fv2_u16 fv2_round_fast(long long P, int E) {
    if (P == 0) return 0;
    unsigned neg = P < 0; unsigned long long a = neg ? (unsigned long long)(-P) : (unsigned long long)P;
    int n = 64 - __builtin_clzll(a);
    int t = E + n - 1, L = t - 7 < -133 ? -133 : t - 7, sh = L - E;
    unsigned long long m;
    if (sh <= 0) m = a << (-sh);
    else if (sh > 62) m = 0;
    else { unsigned long long q = a >> sh, rem = a - (q << sh), half = 1ULL << (sh - 1); m = q + ((rem > half) || (rem == half && (q & 1))); }
    if (m == 0) return (fv2_u16)(neg << 15);
    if (m >= 256) { m >>= 1; L += 1; }
    fv2_u16 bits;
    if (m < 128) bits = (fv2_u16)m;
    else { int ex = L + 134; bits = ex >= 255 ? (fv2_u16)0x7F80 : (fv2_u16)((ex << 7) | (int)(m - 128)); }
    return (fv2_u16)(bits | (neg << 15));
}

#endif
