// cross-check fsfast.h vs fs.h on random (a,b,c) class triples with random sigma,tau
#include <stdio.h>
#define FS_H_INCLUDED
#include "fs.h"
#include "fsfast.h"
static int G31[31][6][12]; static FS S; static FF F; static ClassData CD[31]; static SigmaPre SP;
static int cmpv(const void *a, const void *b) { return memcmp(a, b, 12); }
int main() {
  ff_init(); FILE *f = fopen("G31.txt", "r");
  for (int c = 0; c < 31; c++) for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) fscanf(f, "%d", &G31[c][i][j]);
  for (int c = 0; c < 31; c++) ff_class(&CD[c], G31[c]);
  srandom(99); long long n = 0, badcon = 0, live = 0, badnodes = 0, badsol = 0;
  for (int it = 0; it < 1500; it++) {
    int a = random() % 31, b = random() % 31, c = random() % 31; int s1[12], s2[12];
    for (int j = 0; j < 12; j++) s1[j] = s2[j] = j;
    for (int j = 11; j > 0; j--) { int k = random() % (j + 1), t = s1[j]; s1[j] = s1[k]; s1[k] = t; k = random() % (j + 1); t = s2[j]; s2[j] = s2[k]; s2[k] = t; }
    int G1[MAXN][MAXR] = {{0}}, G2[MAXN][MAXR] = {{0}}, G3[MAXN][MAXR] = {{0}};
    for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) { G1[i][j] = G31[a][i][j]; G2[i][s1[j]] = G31[b][i][j]; G3[i][s2[j]] = G31[c][i][j]; }
    fs_setup_generic(&S, 6, 12, G1, G2, G3, 1, 7); S.order_mode = 0;
    static int8_t m3[924]; ff_sigma_pre(&SP, &CD[a], &CD[b], s1); ff_coset_minors(&CD[c], s2, m3);
    long long rf = ff_solve(&F, &CD[a], &SP, &CD[c], s2, m3);
    static int8_t A[3000][12], B[3000][12]; int na = 0, nb = 0;
    for (int q = 0; q < S.ncon; q++) { memset(A[na], 0, 12); for (int t = 0; t < S.con[q].nt; t++) A[na][__builtin_ctz(S.con[q].mask[t])] = S.con[q].coef[t]; na++; }
    for (int q = 0; q < F.ncon; q++) { memset(B[nb], 0, 12); for (int t = 0; t < F.con[q].nv; t++) B[nb][F.con[q].var[t]] = F.con[q].coef[t]; nb++; }
    qsort(A, na, 12, cmpv); qsort(B, nb, 12, cmpv); n++;
    if (na != nb || memcmp(A, B, 12 * na)) badcon++;
    S.dead = 0; // ignore weight-6 (MI) deadness so both run the identical weight-7 search
    { live++; long long rg = fs_run(&S); if (rg != rf) badsol++; if (S.nodes != F.nodes) badnodes++; }
  }
  printf("random class triples=%lld weight-7 constraint-multiset mismatches=%lld; searched with weight-6 deadness ignored=%lld: node mismatches=%lld solution mismatches=%lld\n", n, badcon, live, badnodes, badsol);
}
