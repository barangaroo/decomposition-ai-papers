// Cross-check fsfast.h (table-driven) against fs.h (direct minors) on sampled M19-cell triples:
// identical constraint multisets, identical node counts, identical solution counts; also checks
// the sign-trick coset minor tables against direct determinants.
#include <stdio.h>
#include <time.h>
#define FS_H_INCLUDED
#include "fs.h"
#include "fsfast.h"
static int G31[31][6][12]; static FS S; static FF F; static ClassData CD; static SigmaPre SP;
static int cmpv(const void *a, const void *b) { return memcmp(a, b, 12); }
int main(int argc, char **argv) {
  ff_init(); int a = 19; long long stride = atoll(argv[1]);
  FILE *f = fopen("G31.txt", "r");
  for (int c = 0; c < 31; c++) for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) fscanf(f, "%d", &G31[c][i][j]);
  ff_class(&CD, G31[a]);
  FILE *fsg = fopen("../cell19_sigmas.bin", "rb"); fseek(fsg, 0, SEEK_END); long ns = ftell(fsg) / 48; rewind(fsg);
  int32_t (*sig)[12] = malloc(ns * 48); fread(sig, 48, ns, fsg);
  FILE *fp = fopen("../cell19_pairs_part0.bin", "rb"); int32_t rec[2]; long long k = 0, n = 0, badcon = 0, badnodes = 0, badsol = 0, badminor = 0;
  double tg = 0, tf = 0;
  while (fread(rec, 8, 1, fp) == 1) {
    if ((k++) % stride) continue;
    int s1[12], s2[12]; for (int j = 0; j < 12; j++) { s1[j] = sig[rec[0]][j]; s2[j] = sig[rec[1]][j]; }
    int G1[MAXN][MAXR] = {{0}}, G2[MAXN][MAXR] = {{0}}, G3[MAXN][MAXR] = {{0}};
    for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) { G1[i][j] = G31[a][i][j]; G2[i][s1[j]] = G31[a][i][j]; G3[i][s2[j]] = G31[a][i][j]; }
    clock_t t0 = clock();
    fs_setup_generic(&S, 6, 12, G1, G2, G3, 1, 7); S.order_mode = 0; long long rg = fs_run(&S);
    clock_t t1 = clock();
    static int8_t m3[924]; ff_sigma_pre(&SP, &CD, &CD, s1); ff_coset_minors(&CD, s2, m3); long long rf = ff_solve(&F, &CD, &SP, &CD, s2, m3);
    clock_t t2 = clock(); tg += t1 - t0; tf += t2 - t1;
    for (int r = 0; r < 924; r++) { if (m3[r] != g_tab[2][UNRANK6[r]]) badminor++; if (SP.m2[r] != g_tab[1][UNRANK6[r]]) badminor++; }
    // constraint multisets (generic excludes t=0 words from the list, so compare weight-7 ones)
    static int8_t A[3000][12], B[3000][12]; int na = 0, nb = 0;
    for (int q = 0; q < S.ncon; q++) { memset(A[na], 0, 12); for (int t = 0; t < S.con[q].nt; t++) A[na][__builtin_ctz(S.con[q].mask[t])] = S.con[q].coef[t]; na++; }
    for (int q = 0; q < F.ncon; q++) { memset(B[nb], 0, 12); for (int t = 0; t < F.con[q].nv; t++) B[nb][F.con[q].var[t]] = F.con[q].coef[t]; nb++; }
    qsort(A, na, 12, cmpv); qsort(B, nb, 12, cmpv);
    if (na != nb || memcmp(A, B, 12 * na)) badcon++;
    if (S.nodes != F.nodes) badnodes++;
    if (rg != rf) badsol++;
    n++;
  }
  printf("triples=%lld constraint-multiset mismatches=%lld node-count mismatches=%lld solution mismatches=%lld minor-table mismatches=%lld | generic %.1f us/triple, fast %.1f us/triple\n",
         n, badcon, badnodes, badsol, badminor, tg / n * 1e6 / CLOCKS_PER_SEC, tf / n * 1e6 / CLOCKS_PER_SEC);
}
