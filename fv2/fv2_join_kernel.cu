#include "fv2_join.h"
// out[i, j] = round_bf16((256 * hi[i, j] + lo[i, j]) * ms[j], e[i] + k[j]); NaN (0x7FC0) where the row or the column is bad.
// Rows along y, columns along x, so that no index needs a division (a 64-bit division is expanded by the AMD compiler with floating point steps; here the code has none).
extern "C" __global__ void fv2_join(const int *hi, const int *lo, const int *e, const unsigned char *rowbad, const int *ms, const int *k, const unsigned char *colbad, fv2_u16 *out, long long M, long long N) {
    for (long long i = blockIdx.y; i < M; i += gridDim.y)
        for (long long j = (long long)blockIdx.x * blockDim.x + threadIdx.x; j < N; j += (long long)gridDim.x * blockDim.x) {
            long long g = i * N + j;
            if (rowbad[i] || colbad[j]) { out[g] = 0x7FC0; continue; }
            long long S = 256LL * (long long)hi[g] + (long long)lo[g];
            out[g] = fv2_round(S * (long long)ms[j], e[i] + k[j]);
        }
}
