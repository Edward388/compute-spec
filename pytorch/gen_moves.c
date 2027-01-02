/* Loops only: every number comes from answer(), printed by Lean from One/G/Moves.lean
   (generate_g/neg16.c, b16to32.c, argmax32.c, or mean32.c from One/G/MeanProg.lean, rsqrt32.c, i64to32.c from One/G/I64.lean, given as ANSWER; KIND_* chooses the loop). */
#include <stdint.h>
#include ANSWER
#ifdef KIND_NEG
void g_neg(const uint16_t *x, uint16_t *o, long n) {
#pragma omp parallel for schedule(static)
  for (long i = 0; i < n; i++) o[i] = answer(x + i, x + i, 1); }
#endif
#ifdef KIND_WIDEN
void g_widen(const uint16_t *x, uint32_t *o, long n) {
#pragma omp parallel for schedule(static)
  for (long i = 0; i < n; i++) o[i] = answer(x + i, x + i, 1); }
#endif
#ifdef KIND_MEAN
void g_mean(const uint32_t *x, uint32_t *o, long rows, long K) {   /* mean32.c from One/G/MeanProg.lean; y is not used */
#pragma omp parallel for schedule(static)
  for (long r = 0; r < rows; r++) o[r] = answer(x + r * K, x + r * K, (W)K); }
#endif
#ifdef KIND_RSQRT
void g_rsqrt(const uint32_t *x, uint32_t *o, long n) {   /* rsqrt32.c from One/G/RsqrtProg.lean; y not used, n = 1 */
#pragma omp parallel for schedule(static)
  for (long i = 0; i < n; i++) o[i] = answer(x + i, x + i, 1); }
#endif
#ifdef KIND_ARGMAX
void g_argmax(const uint32_t *x, int64_t *o, long rows, long K) {   /* the row is also passed as y: n numbers that are read and not used */
#pragma omp parallel for schedule(static)
  for (long r = 0; r < rows; r++) o[r] = (int64_t)answer(x + r * K, x + r * K, (W)K); }
#endif
#ifdef KIND_SILU
void g_silu(const uint16_t *x, uint16_t *o, long n) {   /* silu16.c from One/G/SiluProg.lean; y not used, n = 1 */
#pragma omp parallel for schedule(static)
  for (long i = 0; i < n; i++) o[i] = answer(x + i, x + i, 1); }
#endif
#ifdef KIND_SIN
void g_sin(const uint32_t *x, uint32_t *o, long n) {   /* sin32.c from One/G/TrigProg.lean; y not used, n = 1; 0x7fc00001 = flag */
#pragma omp parallel for schedule(static)
  for (long i = 0; i < n; i++) o[i] = answer(x + i, x + i, 1); }
#endif
#ifdef KIND_COS
void g_cos(const uint32_t *x, uint32_t *o, long n) {   /* cos32.c from One/G/TrigProg.lean; y not used, n = 1; 0x7fc00001 = flag */
#pragma omp parallel for schedule(static)
  for (long i = 0; i < n; i++) o[i] = answer(x + i, x + i, 1); }
#endif
#ifdef KIND_I64
void g_i64(const uint32_t *lo, const uint32_t *hi, uint32_t *o, long n) {   /* i64to32.c from One/G/I64.lean: x = low, y = high 32 bits, n = 1 */
#pragma omp parallel for schedule(static)
  for (long i = 0; i < n; i++) o[i] = answer(lo + i, hi + i, 1); }
#endif
/* softmax of fp32 rows to bf16 (same.softmax16), in the order of softmax_row in sameops.h: argmax32.c gives the place of
   the largest score m (KIND_ARGMAX above); answer32_f32.c gives d = s * 1.0 + m * (-1.0) rounded once (KIND_SUB); exp32.c gives
   e = exp(d) (KIND_EXP); soft_thi.c and soft_tlo.c the two halves of t, the exact sum of the e rounded to fp64 (KIND_SOFTTHI,
   KIND_SOFTTLO); soft_w.c the weight from e, t and m (KIND_SOFTW). The four last from One/G/SoftProg.lean. */
#ifdef KIND_SUB
void g_sub(const uint32_t *x, const int64_t *idx, uint32_t *o, long rows, long K) {
  static const uint32_t PM[2] = {0x3f800000u, 0xbf800000u};
#pragma omp parallel for schedule(static)
  for (long r = 0; r < rows; r++) { uint32_t m = x[r * K + idx[r]];
    for (long i = 0; i < K; i++) { uint32_t a[2] = {x[r * K + i], m}; o[r * K + i] = answer(a, PM, 2); } } }
#endif
#ifdef KIND_EXP
void g_exp(const uint32_t *x, uint32_t *o, long n) {   /* exp32.c; y not used, n = 1 */
#pragma omp parallel for schedule(static)
  for (long i = 0; i < n; i++) o[i] = answer(x + i, x + i, 1); }
#endif
#if defined(KIND_SOFTTHI) || defined(KIND_SOFTTLO)
void g_softt(const uint32_t *e, uint32_t *o, long rows, long K) {   /* y is not used */
#pragma omp parallel for schedule(static)
  for (long r = 0; r < rows; r++) o[r] = answer(e + r * K, e + r * K, (W)K); }
#endif
#ifdef KIND_SOFTW
void g_softw(const uint32_t *e, const uint32_t *thi, const uint32_t *tlo, const uint32_t *m, uint16_t *o, long rows, long K) {   /* two steps: x = e, t_lo; y = t_hi, m */
#pragma omp parallel for schedule(static)
  for (long r = 0; r < rows; r++) for (long i = 0; i < K; i++) { uint32_t a[2] = {e[r * K + i], tlo[r]}, b[2] = {thi[r], m[r]}; o[r * K + i] = answer(a, b, 2); } }
#endif
