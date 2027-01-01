/* Loops only: every number comes from answer(), printed by Lean from One/G/Moves.lean
   (generate_g/neg16.c, b16to32.c or argmax32.c, given as ANSWER; KIND_NEG, KIND_WIDEN or KIND_ARGMAX chooses the loop). */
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
#ifdef KIND_ARGMAX
void g_argmax(const uint32_t *x, int64_t *o, long rows, long K) {   /* the row is also passed as y: n numbers that are read and not used */
#pragma omp parallel for schedule(static)
  for (long r = 0; r < rows; r++) o[r] = (int64_t)answer(x + r * K, x + r * K, (W)K); }
#endif
