// measure node counts of the fast solver (generic front end) on a sample of M_a^3 cell triples
#include <stdio.h>
#include <time.h>
#include "fs.h"
static int G[31][6][12]; static FS S;
int main(int argc, char **argv) {
  FILE *f = fopen("G31.txt", "r");
  for (int c = 0; c < 31; c++) for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) fscanf(f, "%d", &G[c][i][j]);
  int a = 19; long long stride = atoll(argv[1]); int tmax = atoi(argv[2]), modes = atoi(argv[3]); int om = argc > 4 ? atoi(argv[4]) : 0;
  FILE *fs = fopen("../cell19_sigmas.bin", "rb"); fseek(fs, 0, SEEK_END); long ns = ftell(fs) / 48; rewind(fs);
  int32_t (*sig)[12] = malloc(ns * 48); fread(sig, 48, ns, fs);
  FILE *fp = fopen("../cell19_pairs_part0.bin", "rb"); int32_t rec[2]; long long k = 0, done = 0, sols = 0, nodes = 0, leaves = 0, cons = 0;
  clock_t t0 = clock();
  while (fread(rec, sizeof rec, 1, fp) == 1) {
    if ((k++) % stride) continue;
    int G1[MAXN][MAXR] = {{0}}, G2[MAXN][MAXR] = {{0}}, G3[MAXN][MAXR] = {{0}};
    for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) { G1[i][j] = G[a][i][j]; G2[i][sig[rec[0]][j]] = G[a][i][j]; G3[i][sig[rec[1]][j]] = G[a][i][j]; }
    fs_setup_generic(&S, 6, 12, G1, G2, G3, tmax, modes); S.order_mode = om;
    sols += fs_run(&S); for (int L = 0; L < 12; L++) fs_lvl_cons[L] += S.lvl_start[L + 1] - S.lvl_start[L]; nodes += S.nodes; leaves += S.leaves; cons += S.ncon; done++;
  }
  printf("om=%d tmax=%d modes=%d triples=%lld sols=%lld avg_nodes=%.1f avg_leaves=%.3f avg_cons=%.1f time=%.2fs\n", om, tmax, modes, done, sols, (double)nodes / done, (double)leaves / done, (double)cons / done, (double)(clock() - t0) / CLOCKS_PER_SEC);
  for (int L = 0; L <= 12; L++) printf("  level %2d avg_nodes %8.1f avg_cons_completing %6.1f\n", L, (double)fs_lvl_nodes[L] / done, (double)fs_lvl_cons[L] / done);
}
