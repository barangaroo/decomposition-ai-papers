// Auditor: exhaustive (M_a,M_a,M_a) cell for a class with trivial PAut (a=19):
// list all MI sigmas (DFS), then count unordered compatible pairs {sigma<tau} with bitsets
// over the 924 6-subsets.  Expected from search run: 201,026 sigmas, 4,255,516 triples (u=30 row).
// Usage: cell_pairs G31.txt a part nparts   (pairs with sigma index = part mod nparts)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int G[31][6][12]; static int S6[200], nS6;
static uint8_t forbid[4096]; static int perm[12]; static int bm[12][200], nb[12];
static long long leaves; static int (*store)[12];
static void dfs(int i, int un) {
  if (i == 12) { memcpy(store[leaves++], perm, sizeof perm); return; }
  for (int v = 0; v < 12; v++) if (un >> v & 1) {
    perm[i] = v; int ok = 1;
    for (int q = 0; q < nb[i]; q++) { int m = bm[i][q], r = 0; for (int j = 0; j < 12; j++) if (m >> j & 1) r |= 1 << perm[j]; if (forbid[r]) { ok = 0; break; } }
    if (ok) dfs(i + 1, un ^ (1 << v));
  }
}
int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "r");
  for (int c = 0; c < 31; c++) for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) fscanf(f, "%d", &G[c][i][j]);
  int a = atoi(argv[2]), part = atoi(argv[3]), np = atoi(argv[4]);
  static int seen[4096];
  for (int m = 1; m < 15625; m++) { int x[6], t = m; for (int i = 0; i < 6; i++) { x[i] = t % 5; t /= 5; }
    int mask = 0, w = 0; for (int j = 0; j < 12; j++) { int s = 0; for (int i = 0; i < 6; i++) s += x[i] * G[a][i][j]; if (s % 5) { mask |= 1 << j; w++; } }
    if (w == 6 && !seen[mask]) { seen[mask] = 1; S6[nS6++] = mask; } }
  for (int q = 0; q < nS6; q++) { forbid[4095 ^ S6[q]] = 1; int mx = 31 - __builtin_clz(S6[q]); bm[mx][nb[mx]++] = S6[q]; }
  store = malloc(sizeof(int[12]) * 1000000); dfs(0, 4095); long long ns = leaves;
  int idx[4096]; int k = 0; for (int m = 0; m < 4096; m++) idx[m] = (__builtin_popcount(m) == 6) ? k++ : -1;
  uint64_t (*B)[15] = calloc(ns, sizeof *B), (*C)[15] = calloc(ns, sizeof *C);
  for (long long s = 0; s < ns; s++) for (int q = 0; q < nS6; q++) { int m = 0; for (int j = 0; j < 12; j++) if (S6[q] >> j & 1) m |= 1 << store[s][j];
      int i1 = idx[m], i2 = idx[4095 ^ m]; B[s][i1 >> 6] |= 1ULL << (i1 & 63); C[s][i2 >> 6] |= 1ULL << (i2 & 63); }
  // sanity: each sigma MI with M_a (identity): M_a blocks vs complement of sigma blocks
  long long pairs = 0;
  FILE *out = NULL; char fn[64]; sprintf(fn, "cell%d_pairs_part%d.bin", a, part); out = fopen(fn, "wb");
  for (long long s = part; s < ns; s += np) for (long long t = s + 1; t < ns; t++) {
    int ok = 1; for (int w = 0; w < 15; w++) if (B[s][w] & C[t][w]) { ok = 0; break; }
    if (ok) { pairs++; int32_t rec[2] = {(int32_t)s, (int32_t)t}; fwrite(rec, sizeof rec, 1, out); }
  }
  fclose(out);
  // store sigmas for the solver
  if (part == 0) { sprintf(fn, "cell%d_sigmas.bin", a); FILE *o = fopen(fn, "wb"); for (long long s = 0; s < ns; s++) { int32_t r[12]; for (int j = 0; j < 12; j++) r[j] = store[s][j]; fwrite(r, sizeof r, 1, o); } fclose(o); }
  printf("a=%d sigmas=%lld part=%d/%d unordered_compatible_pairs=%lld\n", a, ns, part, np, pairs);
  return 0;
}
