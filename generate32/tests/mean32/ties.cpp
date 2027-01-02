// Rows whose exact sum lies a little above a midpoint between two fp64 numbers, built so that the fp64 rounding of the sum
// (with or without the sticky bit) decides the fp32 answer: sum = 4M + h + t, M an fp32 midpoint, h half an fp64 step of 4M,
// t tiny; divided by n = 4 (or the row padded with zeros to n = 4 * 2^j, the mean then scaled by 2^-j) ...
// (January 1, 2027, later: rows exactly on the midpoint and just below it added.) Here n = 4 only, and zeros are added in front, between and after, and the order is permuted.
// Prints rows compared / differing from mean_row; with a spoilt copy the test should differ.
#include <cstdio>
#include <cstring>
#include <cstdint>
#include <cmath>
#include <vector>
#include <algorithm>
#include "sameops.h"
extern "C" uint32_t mean32_answer(const uint32_t *x, const uint32_t *y, uint64_t n);
static uint32_t bits(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
int main() {
  long compared = 0, differ = 0, expected = 0;
  // Sum = A (1 + odd 2^-23) + A 2^-24 + mid A 2^-53 + tiny, n = 4 (A (1 + 2^-23) is one fp32 number; n stays 4 so that the
  // mean is the sum / 4 and the structure below holds; a first try with n = 5 broke it and caught nothing):
  //  4M = A (1 + odd 2^-23 + 2^-24) is 4 times an fp32 midpoint, whose lower fp32 neighbour is even (odd = 0) or odd (odd = 1);
  //  mid = +1 puts the sum at the fp64 midpoint above 4M, mid = -1 at the one below 4M;
  //  side 0: a little ABOVE that fp64 midpoint (tiny = +A 2^-k), 1: EXACTLY on it (tiny = 0), 2: a little BELOW it (tiny = -A 2^-k).
  // Side 1 checks ties to even; sides 0 and 2 need the sticky bit of the sum. (January 1, 2027: the first version had only
  // odd = 0, mid = +1, side 0; rows exactly on the midpoint, below it, under 4M and with an odd neighbour added later the same day.)
  long kind[3] = {0, 0, 0}, dside[3] = {0, 0, 0}, dgroup[2][2][3] = {};
  for (int side = 0; side < 3; side++) for (int mid = -1; mid <= 1; mid += 2) for (int odd = 0; odd < 2; odd++)
  for (int e = -100; e <= 100; e += 3) for (int sgn = 0; sgn < 2; sgn++) for (int k = 60; k <= 140; k += 20) for (int perm = 0; perm < 24; perm++) {
    if (side == 1 && k != 60) continue;                                     // the exact rows do not depend on k
    float s = sgn ? -1.0f : 1.0f; float A = std::ldexp(2.0f, e);
    float tiny = side == 1 ? 0.0f : (side == 0 ? 1.0f : -1.0f) * std::ldexp(A, -k);
    std::vector<float> v = {s * (odd ? A + std::ldexp(A, -23) : A), s * std::ldexp(A, -24), s * mid * std::ldexp(A, -53), s * tiny};
    if ((side != 1 && std::ldexp(A, -k) == 0.0f) || !std::isfinite(A) || !std::isfinite(A + std::ldexp(A, -23))) continue;
    kind[side]++;
    std::vector<int> idx = {0, 1, 2, 3}; for (int p = 0; p < perm; p++) std::next_permutation(idx.begin(), idx.end());
    std::vector<uint32_t> row; std::vector<float> rf; for (int i : idx) { row.push_back(bits(v[i])); rf.push_back(v[i]); }
    expected++; float want = mean_row(rf.data(), (int)rf.size()); uint32_t got = mean32_answer(row.data(), row.data(), row.size());
    compared++; if (got != bits(want)) { differ++; dside[side]++; dgroup[mid > 0][odd][side]++; } }
  for (int m = 0; m < 2; m++) for (int o = 0; o < 2; o++)
    printf("TIES midpoint %s 4M, lower fp32 neighbour %s: differing above %ld, on %ld, below %ld\n", m ? "above" : "below",
           o ? "odd " : "even", dgroup[m][o][0], dgroup[m][o][1], dgroup[m][o][2]);
  printf("TIES rows above %ld, exactly on %ld, below %ld\n", kind[0], kind[1], kind[2]);
  printf("TIES differing above %ld, exactly on %ld, below %ld\n", dside[0], dside[1], dside[2]);
  printf("TIES rows compared %ld expected %ld differing %ld\n%s\n", compared, expected, differ, compared == expected && differ == 0 ? "PASSED" : "FAILED");
  return !(compared == expected && differ == 0); }
