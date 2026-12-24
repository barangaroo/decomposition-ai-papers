// Exercise the exact leaf-check data path of fsfast.h (tau-mapped words of C3, G2 = sigma(M_b)):
// for random d, count nonsingular slices over all 3906 projective words of C3 with fsfast's data
// and with fs.h's directly built matrices; the two counts must agree.
#include <stdio.h>
#define FS_H_INCLUDED
#include "fs.h"
#include "fsfast.h"
static int G31[31][6][12]; static FS S; static FF F; static ClassData CD[31]; static SigmaPre SP;
int main() {
  ff_init(); FILE *f = fopen("G31.txt", "r");
  for (int c = 0; c < 31; c++) for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) fscanf(f, "%d", &G31[c][i][j]);
  srandom(7); long long tests = 0, bad = 0;
  for (int it = 0; it < 200; it++) {
    int a = random() % 31, b = random() % 31, c = random() % 31; int s1[12], s2[12];
    for (int j = 0; j < 12; j++) s1[j] = s2[j] = j;
    for (int j = 11; j > 0; j--) { int k = random() % (j + 1), t = s1[j]; s1[j] = s1[k]; s1[k] = t; k = random() % (j + 1); t = s2[j]; s2[j] = s2[k]; s2[k] = t; }
    ff_class(&CD[a], G31[a]); ff_class(&CD[b], G31[b]); ff_class(&CD[c], G31[c]);
    ff_sigma_pre(&SP, &CD[a], &CD[b], s1);
    F.G1 = (const int (*)[12])CD[a].G; F.G2 = (const int (*)[12])SP.G2; F.C3 = &CD[c]; F.tau = s2;
    int G1[MAXN][MAXR] = {{0}}, G2[MAXN][MAXR] = {{0}}, G3[MAXN][MAXR] = {{0}};
    for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) { G1[i][j] = G31[a][i][j]; G2[i][s1[j]] = G31[b][i][j]; G3[i][s2[j]] = G31[c][i][j]; }
    fs_setup_generic(&S, 6, 12, G1, G2, G3, 0, 0);
    for (int tr = 0; tr < 5; tr++) {
      int e[13] = {0}, d[12]; for (int j = 0; j < 12; j++) { e[j] = 1 + random() % 4; d[j] = FINV5[e[j]]; }
      int n1 = 0, n2 = 0;
      for (int q = 0; q < CD[c].nw; q++) { int x[12]; for (int j = 0; j < 12; j++) x[s2[j]] = CD[c].W[q][j];
        int M[6][6]; for (int u = 0; u < 6; u++) for (int v = 0; v < 6; v++) { int s = 0; for (int j = 0; j < 12; j++) s += F.G1[u][j] * x[j] * d[j] * F.G2[v][j]; M[u][v] = s % 5; }
        n1 += ff_det6(M) != 0; }
      for (int q = 0; q < S.nw; q++) { int M[MAXN][MAXN]; for (int u = 0; u < 6; u++) for (int v = 0; v < 6; v++) { int s = 0; for (int j = 0; j < 12; j++) s += S.G1[u][j] * S.W[q][j] * d[j] * S.G2[v][j]; M[u][v] = s % 5; }
        n2 += fs_det(6, M) != 0; }
      tests++; if (n1 != n2) bad++;
      if (ff_leaf_ok(&F, e) != fs_leaf_ok(&S, e)) bad++;
    }
  }
  printf("leaf-path tests=%lld mismatches=%lld (random classes a,b,c and random sigma,tau)\n", tests, bad);
}
