/* The printed kernel and its launch loop on a card. CUDA: compile as CUDA; HIP: with hipcc.     ANSWER: full path of the printed file
   usage: test_gpu file CASES            every case with its right answer from exact fractions (cases.py), one matrix of 1 x 1 each
          test_gpu random COUNT SEED     COUNT matrices of all shapes against cell_exact on the CPU
          test_gpu large ROWS COLS       one matrix of products of length 1, so large that the loop has to split it
   Counts what it compared, places never written (they keep both of two marks) and places past the end that were touched. */
#include ANSWER
extern "C" uint16_t ref_exact(const uint16_t *x, const uint16_t *y, int K);      /* cell_exact of unit.h, compiled by the C compiler of the host (ref.c) */
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <chrono>
#include <sys/resource.h>
#ifdef __HIP__
#define G(f) hip##f
#else
#define G(f) cuda##f
#endif
#define OK(e) do { int r = (int)(e); if (r) { printf("STOPPED: call failed with %d at line %d\n", r, __LINE__); exit(3); } } while (0)
#define STARTED(e) do { if (e) { printf("LAUNCH REFUSED by the card\n"); exit(4); } } while (0)      /* only this counts as an error of the launch; no card or no memory is STOPPED */
typedef uint16_t u16;
static uint64_t st; static inline uint64_t rnd(void) { st += 0x9e3779b97f4a7c15ull; uint64_t z = st; z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9ull; z = (z ^ z >> 27) * 0x94d049bb133111ebull; return z ^ z >> 31; }
static u16 pick(int kind) { u16 s = rnd() & 0x8000, f = rnd() & 127; static const u16 ed[] = {0, 1, 127, 128, 129, 255, 0x3f80, 0x3f81, 0x7f7f, 0x7f7e, 0x7f00, 0x4000, 0x3f00, 0x7f80, 0x7fc0, 0x7f81};
  switch (kind) { case 0: return rnd(); case 1: return s | (120 + rnd() % 15) << 7 | f; case 2: return s | (rnd() % 60) << 7 | f; case 3: return s | (180 + rnd() % 75) << 7 | f; case 4: return s | ed[rnd() % 13]; default: return s | ed[rnd() % 16]; } }
static const size_t PAST = 64; static long never = 0, past = 0; static double kernel_s = 0;
struct Card { u16 *p = 0; size_t n = 0; void need(size_t m) { if (m > n) { if (p) OK(G(Free)(p)); OK(G(Malloc)((void **)&p, m * 2)); n = m; } } };
static Card X, Y, Z[2];
static const size_t PIECE = (size_t)1 << 26;      /* the matrix stays on the card; this many places at a time come to the CPU, are compared and thrown away */
/* starts the printed loop twice, over two marks; gives the number of places that differ from right(i) */
template <class F> static long product(const std::vector<u16> &x, const std::vector<u16> &y, W R, W C, W K, F right) {
  size_t N = R * C, M = N + PAST; static std::vector<u16> z[2]; long d = 0; X.need(x.size() + 1); Y.need(y.size() + 1); Z[0].need(M); Z[1].need(M);
  OK(G(Memcpy)(X.p, x.data(), x.size() * 2, G(MemcpyHostToDevice))); OK(G(Memcpy)(Y.p, y.data(), y.size() * 2, G(MemcpyHostToDevice)));
  for (int t = 0; t < 2; t++) { OK(G(Memset)(Z[t].p, t ? 0x55 : 0xaa, M * 2)); auto a = std::chrono::steady_clock::now(); STARTED(start_all(X.p, Y.p, Z[t].p, R, C, K)); if (!t) kernel_s += std::chrono::duration<double>(std::chrono::steady_clock::now() - a).count(); }
  for (size_t s = 0; s < M; s += PIECE) { size_t m = M - s < PIECE ? M - s : PIECE; long a = 0, b = 0, e = 0;
    for (int t = 0; t < 2; t++) { if (z[t].size() < m) z[t].resize(m); OK(G(Memcpy)(z[t].data(), Z[t].p + s, m * 2, G(MemcpyDeviceToHost))); }
    const u16 *p = z[0].data(), *q = z[1].data();
#pragma omp parallel for reduction(+:a,b,e)
    for (size_t i = 0; i < m; i++) { bool kept = p[i] == 0xaaaa && q[i] == 0x5555; if (s + i < N) { u16 r = right(s + i); a += kept; e += p[i] != r || q[i] != r; } else b += !kept; }
    static bool told = false; if (e && !told) for (size_t i = 0; i < m && s + i < N; i++) { u16 r = right(s + i); if (p[i] != r || q[i] != r) { printf("FIRST DIFFERENT %llu x %llu of %llu, place %zu: card %04x and %04x, right %04x\n", R, C, K, s + i, p[i], q[i], r); told = true; break; } }
    never += a; past += b; d += e; }
  return d; }
int main(int n, char **a) {
  long done = 0, diff = 0, shapes = 0;
  if (!strcmp(a[1], "file")) { FILE *f = fopen(a[2], "r"); int K; unsigned p, q, r; if (!f) return 2;
    while (fscanf(f, "%d", &K) == 1) { std::vector<u16> x(K), y(K); for (int k = 0; k < K; k++) { if (fscanf(f, "%u %u", &p, &q) != 2) return 2; x[k] = p; y[k] = q; } if (fscanf(f, "%u", &r) != 1) return 2; done++; shapes++; diff += product(x, y, 1, 1, K, [&](size_t) { return (u16)r; }); } }
  else { long N = !strcmp(a[1], "random") ? atol(a[2]) : 1; bool large = N == 1 && !strcmp(a[1], "large"); st = large ? 7 : strtoull(a[3], 0, 10) << 32;
    for (; shapes < N; shapes++) { int kind = rnd() % 6; W R = 1 + rnd() % 200, C = 1 + rnd() % 200, K = shapes % 50 == 0 ? 5000 + rnd() % 1000 : 1 + rnd() % (shapes % 4 ? 12 : 300);
      if (shapes % 25 == 1) R = 1; if (shapes % 25 == 2) C = 1; if (shapes % 50 == 0) { R = 1 + rnd() % 12; C = 1 + rnd() % 12; } if (shapes % 40 == 3) K = 0;
      if (large) { R = strtoull(a[2], 0, 10); C = strtoull(a[3], 0, 10); K = 1; kind = 0; }
      std::vector<u16> x(R * K), y(C * K); for (auto &v : x) v = pick(kind); for (auto &v : y) v = pick(kind);
      if (K > 1 && rnd() % 3 == 0) { for (W r = 0; r < R; r++) for (W k = 0; k + 1 < K; k += 2) x[r * K + k + 1] = x[r * K + k] ^ 0x8000; for (W c = 0; c < C; c++) for (W k = 0; k + 1 < K; k += 2) y[c * K + k + 1] = y[c * K + k] ^ (rnd() % 9 == 0); }      /* large parts cancel */
      long d = product(x, y, R, C, K, [&](size_t i) { return ref_exact(x.data() + i / C * K, y.data() + i % C * K, (int)K); });
      diff += d; done += R * C; } }
  printf("%s compared %ld different %ld | matrices %ld | never written %ld | touched past the end %ld | kernel %.3f s\n", a[1], done, diff, shapes, never, past, kernel_s);
  if (!strcmp(a[1], "large")) { size_t fr = 0, all = 0; struct rusage u; getrusage(RUSAGE_SELF, &u); OK(G(MemGetInfo)(&fr, &all)); printf("WRITTEN %ld of %ld places | memory: card %.1f of %.1f GB in use, this program at most %.2f GB on the CPU side\n", done - never, done, (all - fr) / 1e9, all / 1e9, u.ru_maxrss / 1e6); }
#ifdef COUNTED
  { unsigned long long q = 0; OK(G(MemcpyFromSymbol)(&q, LONGWAY, 8)); printf("FAST KERNEL COMPUTED %llu places, of these %llu asked the exact function (every place is computed twice)\n", 2ull * done, q); if (!done) return 5; }
#endif
  return diff || never || past; }
