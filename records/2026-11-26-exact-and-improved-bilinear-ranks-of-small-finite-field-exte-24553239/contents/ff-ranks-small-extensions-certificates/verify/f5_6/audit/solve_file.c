// reads blocks: "n R" then G1 (n rows), G2, G3; runs solver on each; prints #solutions
#include <stdio.h>
#include "solver.h"
static Solver S;
int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "r"); int n, R, idx = 0;
  while (fscanf(f, "%d %d", &n, &R) == 2) {
    int G[3][MAXN][MAXR];
    for (int t = 0; t < 3; t++) for (int i = 0; i < n; i++) for (int j = 0; j < R; j++) fscanf(f, "%d", &G[t][i][j]);
    solver_setup(&S, n, R, G[0], G[1], G[2]); S.stop_after = 0; S.fast = 0;
    long long sol = solver_run(&S);
    printf("instance %d n=%d R=%d codewords=%d solutions=%lld nodes=%lld dets=%lld", idx++, n, R, S.ncw, sol, S.nodes, S.dets);
    if (sol) { printf(" first_d="); for (int j = 0; j < R; j++) printf("%d", S.found_d[j]); }
    printf("\n"); fflush(stdout);
  }
  return 0;
}
