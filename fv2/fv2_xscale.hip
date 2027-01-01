// fv2's input scaling and split in one kernel, whole numbers only (fv2_xscale.h): one block of 256 threads for one row. Rows M .. Mp-1 (padding for fv2_mfma): zero, e = 0, not bad.
// Replaces the ordinary torch operations of fv2.xscale and fv2.split (about 120 ms of 250 for 8 texts in one pass: results/amd/2027-01-01_int8_race_MI300X_s3). The same bits: test_fv2_xscale.py on the CPU, bench_int8.py on the card.
#include "fv2_xscale.h"
extern "C" __global__ void fv2_xscale(const unsigned short *__restrict__ x, signed char *__restrict__ hi, signed char *__restrict__ lo, int *__restrict__ e, unsigned char *__restrict__ bad, int M, int K) {
    __shared__ unsigned S[256];
    const int t = threadIdx.x, row = blockIdx.x; const long long base = (long long)row * K;
    if (row >= M) { for (int k = t; k < K; k += 256) { hi[base + k] = 0; lo[base + k] = 0; } if (!t) { e[row] = 0; bad[row] = 0; } return; }
    unsigned mb = 0; for (int k = t; k < K; k += 256) { unsigned a = x[base + k] & 0x7fffu; mb = a > mb ? a : mb; }
    S[t] = mb; __syncthreads();
    for (int d = 128; d; d >>= 1) { if (t < d && S[t + d] > S[t]) S[t] = S[t + d]; __syncthreads(); }
    mb = S[0]; const int isbad = mb >= 0x7f80u, ee = isbad ? 0 : fv2_x_e(mb);
    for (int k = t; k < K; k += 256) { int q = isbad ? 0 : fv2_x_q(x[base + k], ee); fv2_x_split(q, hi + base + k, lo + base + k); }
    if (!t) { e[row] = ee; bad[row] = (unsigned char)isbad; }
}
