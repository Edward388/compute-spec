// fv2 in one kernel on AMD Matrix Cores (gfx942, MI300X): both int8 input pieces multiplied with the same weights, the exact int32 sums joined
// (256 * hi + lo, whole numbers) and rounded once to bf16 inside the kernel (fv2_round_fast, equal to fv2_round bit for bit: stage3/test_fv2_round_fast.c).
// The int32 sums are exact in any order: |hi|, |lo| <= 128, |q_w| <= 127, K <= 16384 gives |sum| < 2^28.
// Instruction: v_mfma_i32_32x32x16_i8 (__builtin_amdgcn_mfma_i32_32x32x16_i8). Per wave of 64 lanes, lane l:
//   A (32 rows x 16 k): row l % 32, k 8 * (l / 32) .. + 7 (8 bytes in one 64-bit register)
//   B (16 k x 32 columns): column l % 32, k 8 * (l / 32) .. + 7
//   C (32 x 32, 16 registers): column l % 32, row 8 * (r / 4) + 4 * (l / 32) + r % 4 for register r
// If this layout were wrong, the exact test on the card fails and the kernel is not a candidate.
// Weights are prepared once in the shape of the instruction: Wp[(ct * (K / 16) + kb) * 64 + l] = the 8 bytes of column 32 ct + l % 32, k 16 kb + 8 (l / 32) .. + 7.
// Block: 256 threads (4 waves), tile 128 rows x 128 columns; wave w takes rows 64 (w / 2) .. + 63 and columns 64 (w % 2) .. + 63 (2 x 2 instructions, for hi and lo).
// K in steps of 64 through LDS for the input (rows padded to 72 bytes against bank conflicts); weights straight from memory in the prepared shape.
// Needs M % 128 == 0, N % 128 == 0, K % 64 == 0 (the caller pads M).
#include "fv2_join.h"
#include "fv2_round_fast.h"
typedef int v16i __attribute__((ext_vector_type(16)));
#define BM 128
#define BN 128
#define BK 64
#define LDA 72

// hi, lo: int8 (M, K) row-major. raw != 0: write the two int32 sums instead of the bf16 output (for the exact test of the products alone).
extern "C" __global__ __launch_bounds__(256) void fv2_mfma(const signed char *__restrict__ hi, const signed char *__restrict__ lo, const long long *__restrict__ Wp,
        const int *__restrict__ e, const unsigned char *__restrict__ rowbad, const int *__restrict__ ms, const int *__restrict__ kw, const unsigned char *__restrict__ colbad,
        fv2_u16 *__restrict__ out, int *__restrict__ rawhi, int *__restrict__ rawlo, int M, int N, int K, int raw) {
    __shared__ __attribute__((aligned(16))) signed char sh[BM * LDA], sl[BM * LDA];
    const int t = threadIdx.x, l = t & 63, w = t >> 6, wm = w >> 1, wn = w & 1;
    const int bm = blockIdx.y * BM, bn = blockIdx.x * BN, KB = K / 16;
    v16i ch[2][2], cl[2][2];
    _Pragma("unroll") for (int a = 0; a < 2; a++) _Pragma("unroll") for (int b = 0; b < 2; b++) _Pragma("unroll") for (int r = 0; r < 16; r++) { ch[a][b][r] = 0; cl[a][b][r] = 0; }
    // loading the input tile: 128 rows x 64 bytes per piece = 512 pieces of 16 bytes; 256 threads, 2 each.
    // FV2_LDSB: the weights of the tile (4 column groups x 4 k steps x 64 lanes x 8 bytes = 8 KB) also go through LDS, read once for the block (without it each wave reads its own from memory).
    // FV2_PREFETCH (with FV2_LDSB): the next tile is loaded into registers while the present one is multiplied; one LDS buffer.
#ifdef FV2_LDSB
    __shared__ __attribute__((aligned(16))) long long sb[16 * 64];
    const int bseg = t >> 4, bcl = bseg >> 2, bkk = bseg & 3, boff = (t & 15) * 4;
#endif
    int4 gh[2], gl[2];
#ifdef FV2_LDSB
    int4 gb[2];
#endif
    auto fetch = [&](int k0) {
        _Pragma("unroll") for (int q = 0; q < 2; q++) {
            int p = t + 256 * q, row = p >> 2, c16 = (p & 3) * 16;
            gh[q] = *(const int4 *)(hi + (long long)(bm + row) * K + k0 + c16);
            gl[q] = *(const int4 *)(lo + (long long)(bm + row) * K + k0 + c16);
        }
#ifdef FV2_LDSB
        const long long *src = Wp + ((long long)((bn >> 5) + bcl) * KB + (k0 >> 4) + bkk) * 64 + boff;
        gb[0] = *(const int4 *)src; gb[1] = *(const int4 *)(src + 2);
#endif
    };
    auto store = [&]() {
        _Pragma("unroll") for (int q = 0; q < 2; q++) {
            int p = t + 256 * q, row = p >> 2, c16 = (p & 3) * 16;
            long long *dh = (long long *)(sh + row * LDA + c16), *dl = (long long *)(sl + row * LDA + c16);      // 72-byte rows: 8-byte aligned stores
            dh[0] = ((const long long *)&gh[q])[0]; dh[1] = ((const long long *)&gh[q])[1];
            dl[0] = ((const long long *)&gl[q])[0]; dl[1] = ((const long long *)&gl[q])[1];
        }
#ifdef FV2_LDSB
        long long *db = sb + bseg * 64 + boff; db[0] = ((const long long *)&gb[0])[0]; db[1] = ((const long long *)&gb[0])[1]; db[2] = ((const long long *)&gb[1])[0]; db[3] = ((const long long *)&gb[1])[1];
#endif
    };
#ifdef FV2_PREFETCH
    fetch(0);
#endif
    for (int k0 = 0; k0 < K; k0 += BK) {
#ifndef FV2_PREFETCH
        fetch(k0);
#endif
        store();
        __syncthreads();
#ifdef FV2_PREFETCH
        if (k0 + BK < K) fetch(k0 + BK);
#endif
        _Pragma("unroll") for (int kk = 0; kk < BK / 16; kk++) {
            const int kb = (k0 >> 4) + kk;
            long long b[2];
#ifdef FV2_LDSB
            _Pragma("unroll") for (int c = 0; c < 2; c++) b[c] = sb[((wn * 2 + c) * 4 + kk) * 64 + l];
            (void)kb;
#else
            _Pragma("unroll") for (int c = 0; c < 2; c++) { int ct = (bn >> 5) + wn * 2 + c; b[c] = Wp[((long long)ct * KB + kb) * 64 + l]; }
#endif
            _Pragma("unroll") for (int r = 0; r < 2; r++) {
                int row = wm * 64 + r * 32 + (l & 31), kof = kk * 16 + (l >> 5) * 8;
                long long ah = *(const long long *)(sh + row * LDA + kof), al = *(const long long *)(sl + row * LDA + kof);
                _Pragma("unroll") for (int c = 0; c < 2; c++) {
                    ch[r][c] = __builtin_amdgcn_mfma_i32_32x32x16_i8(ah, b[c], ch[r][c], 0, 0, 0);
                    cl[r][c] = __builtin_amdgcn_mfma_i32_32x32x16_i8(al, b[c], cl[r][c], 0, 0, 0);
                }
            }
        }
        __syncthreads();
    }
    _Pragma("unroll") for (int r = 0; r < 2; r++) _Pragma("unroll") for (int c = 0; c < 2; c++) _Pragma("unroll") for (int g = 0; g < 16; g++) {
        int i = bm + wm * 64 + r * 32 + 8 * (g >> 2) + 4 * (l >> 5) + (g & 3), j = bn + wn * 64 + c * 32 + (l & 31);
        long long o = (long long)i * N + j;
        const int vh = ch[r][c][g], vl = cl[r][c][g];
        if (raw) { rawhi[o] = vh; rawlo[o] = vl; }
        else out[o] = (rowbad[i] || colbad[j]) ? (fv2_u16)0x7FC0 : fv2_round_fast((256LL * vh + vl) * (long long)ms[j], e[i] + kw[j]);
    }
}
