#define u64 unit_u64
#define i64 unit_i64
#include "unit.h"
#include "att.h"
#undef u64
#undef i64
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
void s_soft32(const float *x, float *o, int K, long n) {
#pragma omp parallel for
  for (long i = 0; i < n; i++) softmax_row32(x + i * K, o + i * K, K); }
void s_dec32(const double *s, const double *nx, const double *nw, const double *gx, const double *gw, int *o, int M, int N, int K, long n) {
#pragma omp parallel for
  for (long i = 0; i < n; i++) { long h = i / ((long)M * N), r = i / N % M, c = i % N; o[i] = (int)decide32(s[i], nx[h * M + r], nw[h * N + c], gx[h * M + r] * gw[h * N + c], K); } }
void s_bb32(const u16 *x, const u16 *w, const long long *at, int *o, long N, int K, long n) {
#pragma omp parallel for
  for (long t = 0; t < n; t++) o[t] = (int)dot_to<268, 24>(x + at[t] / N * K, w + at[t] % N * K, K); }
void s_fb16(const float *x, const u16 *w, const long long *at, int *o, long N, int K, long n) {
#pragma omp parallel for
  for (long t = 0; t < n; t++) o[t] = (int)dot_to<284, 8>(x + at[t] / N * K, w + at[t] % N * K, K); }
void s_unit32(const u16 *x, const u16 *w, int *o, int *np, long N, int K, long n) {
#pragma omp parallel for schedule(dynamic, 64)
  for (long t = 0; t < n; t++) o[t] = (int)unit_to<24>(x + t / N * K, w + t % N * K, K, np + t); }
void s_d2b(const double *x, b16 *o, long n) {
#pragma omp parallel for
  for (long i = 0; i < n; i++) o[i] = d2b(x[i]); }
void s_dec(const double *s, const double *nx, const double *nw, const double *gx, const double *gw, int *o, int M, int N, int K, long n) {
#pragma omp parallel for
  for (long i = 0; i < n; i++) { long h = i / ((long)M * N), r = i / N % M, c = i % N; o[i] = (int)decide(s[i], nx[h * M + r], nw[h * N + c], gx[h * M + r] * gw[h * N + c], K); } }
}
