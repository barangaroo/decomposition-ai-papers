// Exhaustive check of Theorem 8 (Theorem OH): for odd N and every odd t with N+2 <= t <= 2N-1,
// count the sets A in [1,N] with |A| = (N+1)/2 that have no subset summing to t.
// Usage: checkOH NLO NHI   (odd N from NLO to NHI; needs 2N-1 <= 127).
// Depth-first search over the elements in decreasing order; the subset sums up to t are kept in a
// 128-bit set, and a branch is cut as soon as t becomes a sum. Counting stops above 10^6 (printed "+").
// One line per pair: "N=.. t=.. k=.. avoiding=.. nodes=..". check.py asserts 0 avoiding sets for every
// t >= (3N+1)/2 (Theorem 8; N = 13 is the case below its threshold) and for t in the range of Theorem 2,
// avoiding sets for t = N+2 and t = N+4 (control), and the number of search nodes.
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
static int N, T, K;
static long found, nodes;
static int na;
static void dfs(int x, u128 reach) {
  nodes++;
  if (na == K) { found++; return; }
  if (x < 1 || na + x < K) return;
  u128 nr = (reach | (reach << x)) & ((((u128)1) << (T + 1)) - 1);
  if (!((nr >> T) & 1)) { na++; dfs(x - 1, nr); na--; if (found > 1000000) return; }
  dfs(x - 1, reach);
}
int main(int argc, char **argv) {
  if (argc < 3) return 2;
  int lo = atoi(argv[1]), hi = atoi(argv[2]);
  if (lo % 2 == 0 || hi > 64) return 2;
  for (N = lo; N <= hi; N += 2) {
    K = (N + 1) / 2;
    for (T = N + 2; T <= 2 * N - 1; T += 2) {
      found = 0; nodes = 0; na = 0;
      dfs(N, (u128)1);
      printf("N=%d t=%d k=%d avoiding=%ld%s nodes=%ld\n", N, T, K, found, found > 1000000 ? "+" : "", nodes);
    }
    fflush(stdout);
  }
  printf("done %d..%d\n", lo, hi);
  return 0;
}
