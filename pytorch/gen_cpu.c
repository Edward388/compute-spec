/* Glue for the printed C (generate/answer.c): one call of answer() for every output of a matrix product. Loops and places only, no arithmetic on the numbers.
   gcc -std=gnu11 -O3 -fopenmp -shared -fPIC -DANSWER='"PATH/answer.c"' -o libgen.so gen_cpu.c */
#include <stdint.h>
#include ANSWER
void gen_matmul(const uint16_t *x, const uint16_t *w, uint16_t *o, long M, long N, long K) {
#pragma omp parallel for collapse(2) schedule(static)
  for (long i = 0; i < M; i++) for (long j = 0; j < N; j++) o[i * N + j] = answer(x + i * K, w + j * K, (W)K); }
