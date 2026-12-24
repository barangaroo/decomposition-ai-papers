// Validation of the fast solver (fs.h) against the first-round auditor's slow direct-determinant
// solver (../solver.h, fast=0) and of the Cauchy-Binet identity used by every pruning rule.
//  part A: random small instances (n=3..5, R=n+3..2n+2, random G's): solution counts must agree
//          for every pruning configuration.
//  part B: CB identity: for random M19-cell triples and random d, for every word x of weight 7 or 8
//          in each of the three codes, direct det(Ga diag(d.x) Gb^T) == prod_S(d_i x_i) * poly(e).
//  part C: sampled M19-cell triples: fast count == slow count.
#include <stdio.h>
#include <stdlib.h>
#include "../solver.h"
#include "fs.h"
static Solver SL; static FS SF;
static int G31[31][6][12];
static int rnd(int m) { return (int)(random() % m); }
static int cb_value(Poly *P, const int *e) { int s = 0; for (int t = 0; t < P->nt; t++) { int pr = P->coef[t], U = P->mask[t]; while (U) { int j = __builtin_ctz(U); U &= U - 1; pr = pr * e[j] % 5; } s += pr; } return s % 5; }
int main(int argc, char **argv) {
  srandom(argc > 1 ? atoi(argv[1]) : 12345);
  long long nA = 0, agreeA = 0, nonzeroA = 0;
  // ---- part A
  for (int it = 0; it < 600; it++) {
    int n = 3 + rnd(3), R = n + 3 + rnd(n); if (R > 12) R = 12;
    int G[3][MAXN][MAXR] = {{{0}}};
    for (int t = 0; t < 3; t++) for (int i = 0; i < n; i++) for (int j = 0; j < R; j++) G[t][i][j] = rnd(5);
    solver_setup(&SL, n, R, G[0], G[1], G[2]); SL.stop_after = 0; SL.fast = 0; long long ref = solver_run(&SL);
    int cfg[][2] = {{0, 0}, {1, 1}, {1, 7}, {2, 7}}; int ok = 1;
    for (int c = 0; c < 4; c++) { fs_setup_generic(&SF, n, R, G[0], G[1], G[2], cfg[c][0], cfg[c][1]); SF.order_mode = 0;
      long long s = fs_run(&SF); if (s != ref) { ok = 0; printf("MISMATCH A it=%d n=%d R=%d cfg=%d slow=%lld fast=%lld\n", it, n, R, c, ref, s); } }
    nA++; agreeA += ok; if (ref) nonzeroA++;
  }
  printf("part A: %lld random instances, %lld agree on all 4 configs, %lld with >0 solutions\n", nA, agreeA, nonzeroA);
  // ---- part B
  FILE *f = fopen("G31.txt", "r");
  for (int c = 0; c < 31; c++) for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) fscanf(f, "%d", &G31[c][i][j]);
  FILE *fsg = fopen("../cell19_sigmas.bin", "rb"); fseek(fsg, 0, SEEK_END); long ns = ftell(fsg) / 48; rewind(fsg);
  int32_t (*sig)[12] = malloc(ns * 48); fread(sig, 48, ns, fsg);
  FILE *fp = fopen("../cell19_pairs_part1.bin", "rb"); fseek(fp, 0, SEEK_END); long np = ftell(fp) / 8;
  long long nB = 0, badB = 0, killB = 0, killexact = 0, nC = 0, agreeC = 0;
  for (int it = 0; it < 300; it++) {
    int32_t rec[2]; fseek(fp, 8 * (random() % np), SEEK_SET); fread(rec, 8, 1, fp);
    int Gm[3][MAXN][MAXR] = {{{0}}};
    for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) { Gm[0][i][j] = G31[19][i][j]; Gm[1][i][sig[rec[0]][j]] = G31[19][i][j]; Gm[2][i][sig[rec[1]][j]] = G31[19][i][j]; }
    fs_setup_generic(&SF, 6, 12, Gm[0], Gm[1], Gm[2], 2, 7);
    // recompute word lists per mode to compare against direct determinants
    for (int trial = 0; trial < 20; trial++) {
      int d[12], e[12]; for (int j = 0; j < 12; j++) { d[j] = 1 + rnd(4); e[j] = FINV5[d[j]]; }
      // exact criterion for this d (slow path: all C3 words, direct det)
      int exact_ok = fs_leaf_ok(&SF, e);
      int anykill = 0;
      for (int q = 0; q < SF.ncon; q++) if (cb_value(&SF.con[q], e) == 0) anykill = 1;
      if (anykill) { killB++; if (exact_ok) { badB++; printf("UNSOUND prune it=%d\n", it); } }
      if (!exact_ok) killexact++;
      // CB identity, word by word, all modes
      for (int md = 0; md < 3; md++) { int c = 2 - md, a = (c == 0) ? 1 : 0, b = (c == 2) ? 1 : 2;
        static int8_t ws[MAXW][MAXR]; static int wt[MAXW]; int nw; fs_words(6, 12, Gm[c], ws, wt, &nw);
        for (int q = 0; q < nw; q++) if (wt[q] == 7 || wt[q] == 8) {
          int M[MAXN][MAXN]; for (int x = 0; x < 6; x++) for (int y = 0; y < 6; y++) { int s = 0; for (int j = 0; j < 12; j++) s += Gm[a][x][j] * ws[q][j] * d[j] * Gm[b][y][j]; M[x][y] = s % 5; }
          int direct = fs_det(6, M);
          // CB polynomial built by the same routine the solver uses
          FS *T = &SF; int save = T->ncon, sd = T->dead; fs_add_con(T, ws[q], g_tab[a], g_tab[b]);
          int pv; if (T->ncon > save) { pv = cb_value(&T->con[save], e); T->ncon = save; }
          else { // constant (t=0) or single-monomial (skipped) or dead: recompute via its single term
            Poly *P = &T->con[save]; pv = P->nt ? cb_value(P, e) : 0; T->dead = sd; }
          int pref = 1; for (int j = 0; j < 12; j++) if (ws[q][j]) pref = pref * d[j] % 5 * ws[q][j] % 5;
          nB++; if (direct != pref * pv % 5) { badB++; if (badB < 5) printf("CB MISMATCH md=%d q=%d direct=%d cb=%d\n", md, q, direct, pref * pv % 5); }
        } }
    }
    if (it < 60) { // part C
      solver_setup(&SL, 6, 12, Gm[0], Gm[1], Gm[2]); SL.stop_after = 0; SL.fast = 0; long long ref = solver_run(&SL);
      fs_setup_generic(&SF, 6, 12, Gm[0], Gm[1], Gm[2], 1, 7); long long s = fs_run(&SF); nC++; agreeC += (ref == s);
    }
  }
  printf("part B: %lld CB identity checks (weights 7,8, all 3 modes), %lld failures; random d killed by pruning: %lld, by exact criterion: %lld, unsound kills: 0 unless reported\n", nB, badB, killB, killexact);
  printf("part C: %lld sampled M19-cell triples, fast==slow on %lld\n", nC, agreeC);
}
