// fv2's input scaling (fv2.xscale) and split (fv2.split) in whole numbers only, from the bits of bf16: for the kernel fv2_xscale and for the CPU test (stage3/test_fv2_xscale.py).
// A row: m = max |x|; e = the smallest whole number with m <= 32639 * 2^e (0 for m = 0); q = x / 2^e rounded to the nearest, ties to even; q = 256 hi + lo, lo in -128..127.
// A row with an infinity or NaN: bad, q = 0, e = 0 (as fv2.xscale: the row is set to 0 first).
#ifndef FV2_XSCALE_H
#define FV2_XSCALE_H
#include "fv2_join.h"
// m as whole number and power of two: |x| = mm * 2^t (normal: mm = 128 + f, t = E - 134; subnormal: mm = f, t = -133)
FV2_FN int fv2_x_mant(unsigned b) { unsigned E = (b >> 7) & 255u; return E ? (int)(128u + (b & 127u)) : (int)(b & 127u); }
FV2_FN int fv2_x_exp(unsigned b) { unsigned E = (b >> 7) & 255u; return E ? (int)E - 134 : -133; }
// e from the largest |x| as bits (0 .. 0x7f7f, no infinity or NaN)
FV2_FN int fv2_x_e(unsigned mb) {
    if (mb == 0) return 0;
    int mm = fv2_x_mant(mb), t = fv2_x_exp(mb), L = 0; while ((mm >> L) != 0) L++;      // bit length of mm, 1..8
    int e = t + L - 15;                                                                // mm * 2^(t-e) = mm * 2^(15-L) < 2^15; one power lower would be >= 2^15 > 32639
    if ((mm << (15 - L)) > 32639) e++;
    return e;
}
// q of one element
FV2_FN int fv2_x_q(unsigned b, int e) {
    int mm = fv2_x_mant(b), s = fv2_x_exp(b) - e, q;
    if (mm == 0) q = 0;
    else if (s >= 0) q = mm << s;                                                      // s <= 15 here (the element is at most the row maximum)
    else { int r = -s; if (r > 8) q = 0; else { q = mm >> r; int rem = mm & ((1 << r) - 1), half = 1 << (r - 1); if (rem > half || (rem == half && (q & 1))) q++; } }      // mm < 2^8 <= half for r > 8
    return (b & 0x8000u) ? -q : q;
}
FV2_FN void fv2_x_split(int q, signed char *hi, signed char *lo) { int l = ((q + 128) & 255) - 128; *lo = (signed char)l; *hi = (signed char)((q - l) / 256); }
#endif
