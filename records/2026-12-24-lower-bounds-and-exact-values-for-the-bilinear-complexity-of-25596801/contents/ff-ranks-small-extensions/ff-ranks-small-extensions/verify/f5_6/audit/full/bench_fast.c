#include <stdio.h>
#include <time.h>
#include "fsfast.h"
static int G31[31][6][12]; static FF F; static ClassData CD; static SigmaPre SP;
int main(int argc, char **argv) {
  ff_init(); int a = 19;
  FILE *f = fopen("G31.txt", "r");
  for (int c = 0; c < 31; c++) for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) fscanf(f, "%d", &G31[c][i][j]);
  ff_class(&CD, G31[a]);
  FILE *fsg = fopen("../cell19_sigmas.bin", "rb"); fseek(fsg, 0, SEEK_END); long ns = ftell(fsg) / 48; rewind(fsg);
  int32_t (*sig)[12] = malloc(ns * 48); fread(sig, 48, ns, fsg);
  FILE *fp = fopen("../cell19_pairs_part0.bin", "rb"); int32_t rec[2]; long long n = 0, nodes = 0;
  double tp = 0, tm = 0, ts = 0; int last = -1;
  while (fread(rec, 8, 1, fp) == 1 && n < 20000) {
    int s1[12], s2[12]; for (int j = 0; j < 12; j++) { s1[j] = sig[rec[0]][j]; s2[j] = sig[rec[1]][j]; }
    clock_t t0 = clock(); if (rec[0] != last) { ff_sigma_pre(&SP, &CD, &CD, s1); last = rec[0]; }
    clock_t t1 = clock(); static int8_t m3[924]; ff_coset_minors(&CD, s2, m3);
    clock_t t2 = clock(); ff_solve(&F, &CD, &SP, &CD, s2, m3); clock_t t3 = clock();
    tp += t1 - t0; tm += t2 - t1; ts += t3 - t2; nodes += F.nodes; n++;
  }
  printf("build %.2f order %.2f dfs %.2f\n", (ff_t1-ff_t0)/n*1e6/CLOCKS_PER_SEC, (ff_t2-ff_t1)/n*1e6/CLOCKS_PER_SEC, (ff_t3-ff_t2)/n*1e6/CLOCKS_PER_SEC);
  printf("n=%lld sigma_pre %.2f us, coset_minors %.2f us, solve %.2f us per triple, nodes %.1f\n", n, tp / n * 1e6 / CLOCKS_PER_SEC, tm / n * 1e6 / CLOCKS_PER_SEC, ts / n * 1e6 / CLOCKS_PER_SEC, (double)nodes / n);
}
