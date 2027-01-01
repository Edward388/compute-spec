// fv2: joining the two int32 sums of the int8 products and rounding once to bf16, with whole numbers only (no floating point), so that every device gives the same bits.
// The same text is compiled for the CPU (gcc, tests), NVIDIA (NVRTC) and AMD (hiprtc). It must equal fv1.round_bf16 bit for bit (stage3/test_fv2_join.py).
#ifndef FV2_JOIN_H
#define FV2_JOIN_H
#if defined(__CUDACC__) || defined(__HIPCC__) || defined(__CUDACC_RTC__) || defined(__HIPCC_RTC__)
#define FV2_FN __host__ __device__ static inline
#else
#define FV2_FN static inline
#endif
typedef unsigned short fv2_u16;
// P * 2^E rounded once to bf16 (nearest, ties to even), subnormals on the grid 2^-133, beyond the largest bf16: infinity; +0 for P = 0, -0 for a negative P that rounds to 0. |P| < 2^53.
FV2_FN fv2_u16 fv2_round(long long P, int E) {
    if (P == 0) return 0;
    unsigned neg = P < 0; unsigned long long a = neg ? (unsigned long long)(-P) : (unsigned long long)P;
    int n = 64; { unsigned long long b = a; n = 0; while (b) { n++; b >>= 1; } }   // bit length of a (a plain loop: the same on every compiler)
    int t = E + n - 1;                       // place of the leading bit
    int L = t - 7 < -133 ? -133 : t - 7;     // place of the last bit kept
    int sh = L - E;
    unsigned long long m;
    if (sh <= 0) m = a << (-sh);             // exact already (then a has at most 8 bits, or the value is on the subnormal grid)
    else if (sh > 62) m = 0;                 // a < 2^53 < half of 2^sh: rounds to zero
    else { unsigned long long q = a >> sh, rem = a - (q << sh), half = 1ULL << (sh - 1); m = q + ((rem > half) || (rem == half && (q & 1))); }
    if (m == 0) return (fv2_u16)(neg << 15);
    if (m >= 256) { m >>= 1; L += 1; }       // the rounding carried into a ninth bit (m was 256)
    fv2_u16 bits;
    if (m < 128) bits = (fv2_u16)m;          // subnormal (then L = -133)
    else { int ex = L + 134; bits = ex >= 255 ? (fv2_u16)0x7F80 : (fv2_u16)((ex << 7) | (int)(m - 128)); }
    return (fv2_u16)(bits | (neg << 15));
}
#endif
