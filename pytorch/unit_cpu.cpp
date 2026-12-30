/* CPU side of unit.h. g++ -O3 -march=native -fopenmp -shared -fPIC -o libunit.so unit_cpu.cpp */
#include "unit.h"
#include <omp.h>
extern "C" {
/* out[i][j] = sum_k x[i][k] w[j][k], x: M x K, w: N x K. count: 0 decided in the first pass, 1 decided by later passes, 2 computed in software, 3 most passes used, 4 passes in all beyond the first, 5 refused at the entrance
   bx (M), bw (N): 1 = this row of x or w holds a subnormal number, an infinity or a NaN; every output that uses it is computed exactly in software. */
void unit_matmul(const u16 *x, const u16 *w, u16 *out, long M, long N, long K, const unsigned char *bx, const unsigned char *bw, i64 *count) {
  i64 c5 = 0, c0 = 0, c1 = 0, c2 = 0, mx = 1, ps = 0;
#pragma omp parallel for collapse(2) schedule(static) reduction(+:c0,c1,c2,c5,ps) reduction(max:mx)
  for (long i = 0; i < M; i++) for (long j = 0; j < N; j++) { if (bx[i] | bw[j]) { out[i * N + j] = cell_exact(x + i * K, w + j * K, K); c5++; continue; }
    u32 r = cell_first(x + i * K, w + j * K, K); if (!(r & 1)) { out[i * N + j] = r >> 1; c0++; continue; }
    int n; out[i * N + j] = cell_again(x + i * K, w + j * K, K, &n); if (n >= 100) { c2++; n -= 100; } else c1++; if (n > mx) mx = n; ps += n - 1; }
  count[0] += c0; count[1] += c1; count[2] += c2; if (mx > count[3]) count[3] = mx; count[4] += ps; count[5] += c5; }
void exact_matmul(const u16 *x, const u16 *w, u16 *out, long M, long N, long K) {
#pragma omp parallel for collapse(2) schedule(static)
  for (long i = 0; i < M; i++) for (long j = 0; j < N; j++) out[i * N + j] = cell_exact(x + i * K, w + j * K, K); }
void exact_cells(const u16 *x, const u16 *w, const i64 *at, int *o, long N, long K, long n) {
#pragma omp parallel for
  for (long t = 0; t < n; t++) o[t] = cell_exact(x + at[t] / N * K, w + at[t] % N * K, K); }
void refused_rows(const u16 *a, long M, long K, unsigned char *b) {
#pragma omp parallel for schedule(static)
  for (long i = 0; i < M; i++) { int r = 0; for (long k = 0; k < K; k++) r |= refused(a[i * K + k]); b[i] = r; } }
/* one step, registers in and out: for the comparison with Lean and Verilog. a: s m e f p */
void one_step(const u64 *in, const u16 *x, const u16 *y, u64 *out, long n) { for (long i = 0; i < n; i++) { Acc a; a.s = in[5*i]; a.m = in[5*i+1]; a.e = in[5*i+2]; a.f = in[5*i+3]; a.p = in[5*i+4];
  a = unit_step(a, x + 8*i, 1, y + 8*i, 1, 0xff); out[5*i] = a.s; out[5*i+1] = a.m; out[5*i+2] = a.e & 1023; out[5*i+3] = a.f; out[5*i+4] = a.p; } }
void one_out(const u64 *in, const u32 *steps, u32 *out, long n) { for (long i = 0; i < n; i++) { Acc a; a.s = in[5*i]; a.m = in[5*i+1]; a.e = in[5*i+2]; a.f = in[5*i+3]; a.p = in[5*i+4]; out[i] = unit_out(a, steps[i]); } }
}
