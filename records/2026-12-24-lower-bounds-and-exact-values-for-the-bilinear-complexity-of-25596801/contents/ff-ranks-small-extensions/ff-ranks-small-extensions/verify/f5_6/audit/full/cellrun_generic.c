// Full exhaustion of the (M19,M19,M19) cell with the fast solver, generic (direct-minor) front end.
// Pairs (sigma<tau) are read from the first-round auditor's enumeration ../cell19_pairs_part{0,1}.bin
// (4,255,516 records).  Job j of J handles records with global index = j mod J.
#include <stdio.h>
#include <time.h>
#include "fs.h"
static int G[31][6][12]; static FS S;
int main(int argc, char **argv) {
  int job = atoi(argv[1]), J = atoi(argv[2]); int a = 19;
  FILE *f = fopen("G31.txt", "r");
  for (int c = 0; c < 31; c++) for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) fscanf(f, "%d", &G[c][i][j]);
  FILE *fs = fopen("../cell19_sigmas.bin", "rb"); fseek(fs, 0, SEEK_END); long ns = ftell(fs) / 48; rewind(fs);
  int32_t (*sig)[12] = malloc(ns * 48); fread(sig, 48, ns, fs);
  long long gi = 0, done = 0, sols = 0, nodes = 0, leaves = 0, dead = 0; unsigned long long chk = 0; clock_t t0 = clock();
  for (int part = 0; part < 2; part++) {
    char fn[128]; sprintf(fn, "../cell19_pairs_part%d.bin", part); FILE *fp = fopen(fn, "rb"); int32_t rec[2];
    while (fread(rec, sizeof rec, 1, fp) == 1) {
      if ((gi++ % J) != job) continue;
      int G1[MAXN][MAXR] = {{0}}, G2[MAXN][MAXR] = {{0}}, G3[MAXN][MAXR] = {{0}};
      for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) { G1[i][j] = G[a][i][j]; G2[i][sig[rec[0]][j]] = G[a][i][j]; G3[i][sig[rec[1]][j]] = G[a][i][j]; }
      fs_setup_generic(&S, 6, 12, G1, G2, G3, 1, 7); S.order_mode = 0;
      long long s = fs_run(&S); if (S.dead) dead++;
      sols += s; nodes += S.nodes; leaves += S.leaves; done++; chk += (unsigned long long)rec[0] * 1000003ULL + rec[1];
      if (s) { printf("SOLUTION sigma=%d tau=%d count=%lld\n", rec[0], rec[1], s); fflush(stdout); }
    }
    fclose(fp);
  }
  printf("job %d/%d triples=%lld solutions=%lld dead(identically-singular slice)=%lld avg_nodes=%.1f leaves=%lld checksum=%llu cpu=%.1fs\n", job, J, done, sols, dead, (double)nodes / done, leaves, chk, (double)(clock() - t0) / CLOCKS_PER_SEC);
}
