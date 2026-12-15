// Auditor's independent exhaustive count for the (M_19, M_19, M_19) cell (u=v=w=30, |PAut|=1),
// and MI-coset count of M_c vs a fixed class M_a.  Plain DFS over S_12 with MI pruning.
// mode 1: ./mi_cell G31.txt 1 a c        -> #perms s with s(M_c) MI with M_a (divide by |Aut(M_c)|)
// mode 2: ./mi_cell G31.txt 2 a          -> for |Aut(M_a)|=1: #sigma MI with M_a, and #unordered
//                                          compatible pairs {sigma,tau} (sigma(M_a), tau(M_a) MI too);
//                                          writes the pairs to cell_pairs.bin
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int G[31][6][12]; static int S6[31][200], nS6[31];
static void s6(int c) {
  nS6[c] = 0; static int seen[4096]; memset(seen, 0, sizeof seen);
  for (int m = 1; m < 15625; m++) {
    int x[6], t = m; for (int i = 0; i < 6; i++) { x[i] = t % 5; t /= 5; }
    int mask = 0, w = 0;
    for (int j = 0; j < 12; j++) { int s = 0; for (int i = 0; i < 6; i++) s += x[i] * G[c][i][j]; if (s % 5) { mask |= 1 << j; w++; } }
    if (w == 6 && !seen[mask]) { seen[mask] = 1; S6[c][nS6[c]++] = mask; }
  }
}
static uint8_t forbid[4096]; static int perm[12]; static int bm[12][200], nb[12];
static long long leaves; static int (*store)[12] = 0; static long long cap = 0;
static void setup_blocks(int c) { for (int j = 0; j < 12; j++) nb[j] = 0;
  for (int q = 0; q < nS6[c]; q++) { int m = S6[c][q], mx = 31 - __builtin_clz(m); bm[mx][nb[mx]++] = m; } }
static void dfs(int i, int un) {
  if (i == 12) { if (store && leaves < cap) memcpy(store[leaves], perm, sizeof perm); leaves++; return; }
  for (int v = 0; v < 12; v++) if (un >> v & 1) {
    perm[i] = v; int ok = 1;
    for (int q = 0; q < nb[i]; q++) { int m = bm[i][q], r = 0; for (int j = 0; j < 12; j++) if (m >> j & 1) r |= 1 << perm[j]; if (forbid[r]) { ok = 0; break; } }
    if (ok) dfs(i + 1, un ^ (1 << v));
  }
}
int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "r");
  for (int c = 0; c < 31; c++) for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) fscanf(f, "%d", &G[c][i][j]);
  for (int c = 0; c < 31; c++) s6(c);
  int mode = atoi(argv[2]), a = atoi(argv[3]);
  memset(forbid, 0, sizeof forbid); for (int q = 0; q < nS6[a]; q++) forbid[4095 ^ S6[a][q]] = 1;
  if (mode == 1) { int c = atoi(argv[4]); setup_blocks(c); leaves = 0; dfs(0, 4095); printf("a=%d c=%d MI_perms=%lld\n", a, c, leaves); return 0; }
  setup_blocks(a); cap = 400000; store = malloc(sizeof(int[12]) * cap); leaves = 0; dfs(0, 4095);
  long long ns = leaves; printf("sigma MI perms of M_%d vs itself: %lld\n", a, ns); fflush(stdout);
  int (*sig)[12] = store; store = 0;
  // index sigmas by packed key for ordering; tau > sigma means later in DFS order (lexicographic) 
  FILE *out = fopen("cell_pairs.bin", "wb"); long long pairs = 0;
  for (long long s = 0; s < ns; s++) {
    uint8_t fb2[4096]; memcpy(fb2, forbid, 4096);
    for (int q = 0; q < nS6[a]; q++) { int m = 0; for (int j = 0; j < 12; j++) if (S6[a][q] >> j & 1) m |= 1 << sig[s][j]; forbid[4095 ^ m] = 1; }
    // enumerate taus via DFS, keep those lexicographically greater than sigma
    static int (*tb)[12]; if (!tb) tb = malloc(sizeof(int[12]) * 400000);
    store = tb; cap = 400000; leaves = 0; dfs(0, 4095); store = 0;
    for (long long t = 0; t < leaves; t++) if (memcmp(tb[t], sig[s], sizeof(int[12])) > 0) {
      // lexicographic compare on int arrays via memcmp is not numeric-lex on little endian; use explicit
    }
    long long cnt = 0;
    for (long long t = 0; t < leaves; t++) { int k = 0; while (k < 12 && tb[t][k] == sig[s][k]) k++; if (k < 12 && tb[t][k] > sig[s][k]) { cnt++; int32_t rec[24]; for (int j = 0; j < 12; j++) { rec[j] = sig[s][j]; rec[12 + j] = tb[t][j]; } fwrite(rec, sizeof rec, 1, out); } }
    pairs += cnt; memcpy(forbid, fb2, 4096);
    if (s % 20000 == 0) { printf("  progress sigma %lld/%lld pairs so far %lld\n", s, ns, pairs); fflush(stdout); }
  }
  fclose(out);
  printf("unordered compatible pairs (cell triples) = %lld\n", pairs);
  return 0;
}
