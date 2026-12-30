#include "sameops.h"
extern "C" {
float o_powf(float, float);
void s_pow(float b, const float *y, float *o, long n) { for (long i = 0; i < n; i++) o[i] = cm_nan(o_powf(b, y[i])); }
void s_xsum(const float *x, double *o, int K, long n) { for (long i = 0; i < n; i++) { u64 s[5] = {0, 0, 0, 0, 0}; for (int k = 0; k < K; k++) xadd(s, x[i * K + k]); o[i] = xval(s); } }
void s_fun(int f, const float *x, float *o, long n) {
#pragma omp parallel for
  for (long i = 0; i < n; i++) o[i] = fun(f, x[i]); }
void s_mean(const float *x, float *o, int K, long n) {
#pragma omp parallel for
  for (long i = 0; i < n; i++) o[i] = mean_row(x + i * K, K); }
void s_soft(const float *x, b16 *o, int K, long n) {
#pragma omp parallel for
  for (long i = 0; i < n; i++) softmax_row(x + i * K, o + i * K, K); }
void s_d2b(const double *x, b16 *o, long n) {
#pragma omp parallel for
  for (long i = 0; i < n; i++) o[i] = d2b(x[i]); }
void s_dec(const double *s, const double *nx, const double *nw, int *o, int M, int N, int K, long n) {
#pragma omp parallel for
  for (long i = 0; i < n; i++) { long h = i / ((long)M * N), r = i / N % M, c = i % N; o[i] = (int)decide(s[i], nx[h * M + r], nw[h * N + c], K); } }
}
