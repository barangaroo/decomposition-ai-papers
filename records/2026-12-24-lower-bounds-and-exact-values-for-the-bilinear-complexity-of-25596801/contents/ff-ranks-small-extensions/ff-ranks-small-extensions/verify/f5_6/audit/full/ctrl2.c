// Controls for the fast solver: for each instance, solve with every pruning configuration;
// report #solutions and whether the planted scaling (file 2, optional) is among them.
#include <stdio.h>
#include "fs.h"
static FS S;
int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "r"); FILE *pl = argc > 2 ? fopen(argv[2], "r") : NULL; int n, R, idx = 0;
  while (fscanf(f, "%d %d", &n, &R) == 2) {
    int G[3][MAXN][MAXR]; char planted[64] = "";
    for (int t = 0; t < 3; t++) for (int i = 0; i < n; i++) for (int j = 0; j < R; j++) fscanf(f, "%d", &G[t][i][j]);
    if (pl) fscanf(pl, "%63s", planted);
    int cfg[][2] = {{0, 0}, {1, 1}, {1, 7}, {2, 1}, {2, 7}};
    for (int c = 0; c < 5; c++) {
      if (cfg[c][0] == 0 && R > 12) continue;   // unpruned brute force too slow for R=15
      fs_setup_generic(&S, n, R, G[0], G[1], G[2], cfg[c][0], cfg[c][1]);
      long long sol = fs_run(&S); int hit = 0;
      for (int k = 0; k < sol && k < 1024; k++) { char buf[64]; int s = S.sol_e[k][0]; // normalize d0=1: d_j = e0/e_j
        for (int j = 0; j < R; j++) buf[j] = '0' + (s * FINV5[S.sol_e[k][j]] % 5); buf[R] = 0;
        if (planted[0] && !strcmp(buf, planted)) hit = 1; }
      printf("instance %d n=%d R=%d tmax=%d modes=%d cons=%d solutions=%lld nodes=%lld leaves=%lld planted_found=%s\n",
             idx, n, R, cfg[c][0], cfg[c][1], S.ncon, sol, S.nodes, S.leaves, planted[0] ? (hit ? "YES" : "NO") : "n/a");
      fflush(stdout);
    }
    idx++;
  }
}
