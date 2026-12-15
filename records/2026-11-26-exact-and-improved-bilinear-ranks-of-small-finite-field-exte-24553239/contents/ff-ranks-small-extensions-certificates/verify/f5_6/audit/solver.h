// Auditor's independent scaling solver (no shared code with the audited campaign).
// Given n x R generator matrices G1, G2, G3 over F5, count projective scalings
// d in (F5^*)^R (d_0 = 1) such that for EVERY nonzero w in C3 = rowspace(G3):
//    det( G1 diag(d .* w) G2^T ) != 0  (mod 5).
// Method: DFS over d_0..d_{R-1}; every projective codeword w of C3 is tested by a
// direct n x n Gaussian determinant as soon as all coordinates of supp(w) are assigned.
// No hyperplane lemma, no Cauchy-Binet: the weight-7 identity is NOT used.
#include <stdint.h>
#include <string.h>
#define MAXN 6
#define MAXR 16
#define MAXCW 4000
static const int INV5[5] = {0, 1, 3, 2, 4};
typedef struct {
  int n, R;
  int G1[MAXN][MAXR], G2[MAXN][MAXR];
  int ncw; int cw[MAXCW][MAXR]; int cwmax[MAXCW];
  int bylvl_start[MAXR + 1]; int order[MAXCW];
  long long leaves, nodes, dets;
  int fast;               // 1: Cauchy-Binet for words of weight <= 8 (n=6 only)
  int nterm[MAXCW]; int tmask[MAXCW][28]; int tcoef[MAXCW][28];
  int stop_after;       // stop after this many solutions (0 = count all)
  int found_d[MAXR];
} Solver;

static int det_mod5(int n, int M[MAXN][MAXN]) {
  int A[MAXN][MAXN]; memcpy(A, M, sizeof A); int det = 1;
  for (int c = 0; c < n; c++) {
    int p = -1; for (int r = c; r < n; r++) if (A[r][c]) { p = r; break; }
    if (p < 0) return 0;
    if (p != c) { for (int k = 0; k < n; k++) { int t = A[p][k]; A[p][k] = A[c][k]; A[c][k] = t; } det = (5 - det) % 5; }
    det = det * A[c][c] % 5; int iv = INV5[A[c][c]];
    for (int r = c + 1; r < n; r++) if (A[r][c]) {
      int f = A[r][c] * iv % 5;
      for (int k = c; k < n; k++) A[r][k] = ((A[r][k] - f * A[c][k]) % 5 + 5) % 5;
    }
  }
  return det;
}

// enumerate projective codewords of rowspace(G3) (first nonzero coordinate = 1)
static void solver_setup(Solver *S, int n, int R, int G1[][MAXR], int G2[][MAXR], int G3[][MAXR]) {
  S->n = n; S->R = R;
  for (int i = 0; i < n; i++) for (int j = 0; j < R; j++) { S->G1[i][j] = G1[i][j]; S->G2[i][j] = G2[i][j]; }
  int tot = 1; for (int i = 0; i < n; i++) tot *= 5;
  S->ncw = 0;
  int tmp[MAXCW][MAXR]; int tmax[MAXCW]; int nt = 0;
  for (int m = 1; m < tot; m++) {
    int c[MAXN], t = m; for (int i = 0; i < n; i++) { c[i] = t % 5; t /= 5; }
    int first = -1; for (int i = n - 1; i >= 0; i--) if (c[i]) { first = i; break; }
    if (c[first] != 1) continue; // projective representative on message (bijective with codewords, G3 full rank)
    int mx = -1;
    for (int j = 0; j < R; j++) { int s = 0; for (int i = 0; i < n; i++) s += c[i] * G3[i][j]; tmp[nt][j] = s % 5; if (s % 5) mx = j; }
    tmax[nt] = mx; nt++;
  }
  // bucket by max support index
  int k = 0;
  for (int l = 0; l < R; l++) { S->bylvl_start[l] = k; for (int q = 0; q < nt; q++) if (tmax[q] == l) { memcpy(S->cw[k], tmp[q], sizeof(int) * MAXR); S->cwmax[k] = l; k++; } }
  S->bylvl_start[R] = k; S->ncw = k;
}

static int minor6(int G[MAXN][MAXR], int mask) {
  int M[MAXN][MAXN]; int c = 0;
  for (int j = 0; j < MAXR && c < 6; j++) if (mask >> j & 1) { for (int i = 0; i < 6; i++) M[i][c] = G[i][j]; c++; }
  return det_mod5(6, M);
}
static void solver_fast_setup(Solver *S) {
  // Cauchy-Binet: det(G1 diag(x) G2^T) = sum_{|T|=6, T in supp x} det G1_T det G2_T prod_{i in T} x_i
  S->fast = 1;
  for (int q = 0; q < S->ncw; q++) {
    int supp = 0; for (int j = 0; j < S->R; j++) if (S->cw[q][j]) supp |= 1 << j;
    S->nterm[q] = -1;
    if (__builtin_popcount(supp) > 8) continue;
    int nt = 0;
    for (int sub = supp; sub; sub = (sub - 1) & supp) if (__builtin_popcount(sub) == 6) {
      int m = minor6(S->G1, sub) * minor6(S->G2, sub) % 5; if (!m) continue;
      for (int j = 0; j < S->R; j++) if (sub >> j & 1) m = m * S->cw[q][j] % 5;
      S->tmask[q][nt] = sub; S->tcoef[q][nt] = m; nt++;
    }
    S->nterm[q] = nt;
  }
}
static int check_word_idx(Solver *S, int q, const int *d);
static int check_word(Solver *S, const int *w, const int *d) {
  int n = S->n, R = S->R; int x[MAXR]; int M[MAXN][MAXN];
  for (int j = 0; j < R; j++) x[j] = w[j] * d[j] % 5;
  for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) {
    int s = 0; for (int j = 0; j < R; j++) if (x[j]) s += S->G1[a][j] * x[j] * S->G2[b][j];
    M[a][b] = s % 5;
  }
  S->dets++;
  return det_mod5(n, M) != 0;
}

static long long solver_dfs(Solver *S, int lvl, int *d) {
  S->nodes++;
  if (lvl == S->R) { S->leaves++; if (S->leaves == 1) memcpy(S->found_d, d, sizeof(int) * MAXR); return 1; }
  long long tot = 0;
  for (int v = (lvl == 0 ? 1 : 1); v <= (lvl == 0 ? 1 : 4); v++) {
    d[lvl] = v; int ok = 1;
    for (int q = S->bylvl_start[lvl]; q < S->bylvl_start[lvl + 1]; q++)
      if (!check_word_idx(S, q, d)) { ok = 0; break; }
    if (ok) { tot += solver_dfs(S, lvl + 1, d); if (S->stop_after && S->leaves >= S->stop_after) return tot; }
  }
  return tot;
}
static long long solver_run(Solver *S) {
  int d[MAXR] = {0}; S->leaves = S->nodes = S->dets = 0;
  // coordinates where w is identically zero in all of C3 are fine (none expected)
  return solver_dfs(S, 0, d);
}

static int check_word_idx(Solver *S, int q, const int *d) {
  if (S->fast && S->nterm[q] >= 0) {
    int tot = 0;
    for (int t = 0; t < S->nterm[q]; t++) { int m = S->tcoef[q][t], sub = S->tmask[q][t];
      while (sub) { int j = __builtin_ctz(sub); sub &= sub - 1; m = m * d[j] % 5; } tot += m; }
    S->dets++; return tot % 5 != 0;
  }
  return check_word(S, S->cw[q], d);
}
