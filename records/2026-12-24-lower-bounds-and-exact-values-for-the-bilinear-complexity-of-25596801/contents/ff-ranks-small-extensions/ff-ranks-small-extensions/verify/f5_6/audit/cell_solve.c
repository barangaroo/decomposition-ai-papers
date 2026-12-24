// Solve every (or every k-th) triple of the (M_a,M_a,M_a) cell: C1=M_a, C2=sigma(M_a), C3=tau(M_a)
// Usage: cell_solve G31.txt a pairsfile stride offset
#include <stdio.h>
#include <stdlib.h>
#include "solver.h"
static int G[31][6][12]; static Solver S;
int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "r");
  for (int c = 0; c < 31; c++) for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) fscanf(f, "%d", &G[c][i][j]);
  int a = atoi(argv[2]); long long stride = atoll(argv[4]), off = atoll(argv[5]);
  char fn[64]; sprintf(fn, "cell%d_sigmas.bin", a); FILE *fs = fopen(fn, "rb");
  fseek(fs, 0, SEEK_END); long ns = ftell(fs) / 48; rewind(fs);
  int32_t (*sig)[12] = malloc(ns * 48); fread(sig, 48, ns, fs);
  FILE *fp = fopen(argv[3], "rb"); int32_t rec[2]; long long k = 0, done = 0, sols = 0, nodes = 0;
  while (fread(rec, sizeof rec, 1, fp) == 1) {
    if ((k++ - off) % stride) continue;
    int G1[MAXN][MAXR] = {{0}}, G2[MAXN][MAXR] = {{0}}, G3[MAXN][MAXR] = {{0}};
    for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) { G1[i][j] = G[a][i][j]; G2[i][sig[rec[0]][j]] = G[a][i][j]; G3[i][sig[rec[1]][j]] = G[a][i][j]; }
    solver_setup(&S, 6, 12, G1, G2, G3); S.stop_after = 0; solver_fast_setup(&S);
    long long s = solver_run(&S); sols += s; nodes += S.nodes; done++;
    if (s) { printf("SOLUTION pair %d %d count %lld\n", rec[0], rec[1], s); fflush(stdout); }
  }
  printf("%s stride=%lld off=%lld triples_solved=%lld solutions=%lld avg_nodes=%.1f\n", argv[3], stride, off, done, sols, done ? (double)nodes / done : 0);
  return 0;
}
