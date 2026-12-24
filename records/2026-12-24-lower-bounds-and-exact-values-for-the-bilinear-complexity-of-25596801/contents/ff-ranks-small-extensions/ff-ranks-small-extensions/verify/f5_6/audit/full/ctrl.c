// Run the fast solver (generic front end) on instance files ("n R" then G1,G2,G3), all mode/tmax combos.
#include <stdio.h>
#include "fs.h"
static FS S;
int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "r"); int n, R, idx = 0;
  while (fscanf(f, "%d %d", &n, &R) == 2) {
    int G[3][MAXN][MAXR];
    for (int t = 0; t < 3; t++) for (int i = 0; i < n; i++) for (int j = 0; j < R; j++) fscanf(f, "%d", &G[t][i][j]);
    int cfg[][2] = {{0, 0}, {1, 1}, {1, 7}, {2, 7}};
    for (int c = 0; c < 4; c++) {
      fs_setup_generic(&S, n, R, G[0], G[1], G[2], cfg[c][0], cfg[c][1]);
      long long sol = fs_run(&S);
      printf("instance %d n=%d R=%d tmax=%d modes=%d cons=%d solutions=%lld nodes=%lld leaves=%lld", idx, n, R, cfg[c][0], cfg[c][1], S.ncon, sol, S.nodes, S.leaves);
      if (sol) { int d[MAXR], s = FINV5[S.found_e[0]]; printf(" first_d(normalized d0=1)=");
        for (int j = 0; j < R; j++) printf("%d", FINV5[S.found_e[j]] * FINV5[s] % 5); }
      printf("\n"); fflush(stdout);
    }
    idx++;
  }
}
