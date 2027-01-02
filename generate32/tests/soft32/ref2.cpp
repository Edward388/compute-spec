#include "sameops.h"
extern "C" void ref_soft(const float *x, b16 *o, int K, long n) { for (long i = 0; i < n; i++) softmax_row(x + i * K, o + i * K, K); }
extern "C" float ref_exp(float x) { return cr_exp(x); }
