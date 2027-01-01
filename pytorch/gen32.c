/* Loops only: every rounded number comes from answer(), printed by Lean from One/G/Ops.lean
   (generate_g/answer32_f32.c or answer32_b16.c, given as ANSWER; OUT is uint32_t or uint16_t). */
#include <stdint.h>
#include ANSWER
static const uint32_t ONE[2] = {0x3f800000u, 0x3f800000u};
void g_mul(const uint32_t *x, const uint32_t *y, OUT *o, long n) {
#pragma omp parallel for schedule(static)
  for (long i = 0; i < n; i++) o[i] = answer(x + i, y + i, 1); }
void g_add(const uint32_t *x, const uint32_t *y, OUT *o, long n) {
#pragma omp parallel for schedule(static)
  for (long i = 0; i < n; i++) { uint32_t a[2] = {x[i], y[i]}; o[i] = answer(a, ONE, 2); } }
void g_one(const uint32_t *x, OUT *o, long n) {
#pragma omp parallel for schedule(static)
  for (long i = 0; i < n; i++) o[i] = answer(x + i, ONE, 1); }
void g_dot(const uint32_t *x, const uint32_t *y, OUT *o, long M, long N, long K) {   /* y holds the N columns as rows */
#pragma omp parallel for collapse(2) schedule(static)
  for (long i = 0; i < M; i++) for (long j = 0; j < N; j++) o[i * N + j] = answer(x + i * K, y + j * K, K); }
