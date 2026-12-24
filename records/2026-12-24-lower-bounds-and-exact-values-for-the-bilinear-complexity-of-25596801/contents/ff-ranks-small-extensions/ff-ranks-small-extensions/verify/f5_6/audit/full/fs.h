// fs.h -- fast exact scaling solver over F5 (second-round auditor; independent of the search code).
//
// Problem.  G1,G2,G3 are n x R generator matrices over F5.  Count projective scalings
// d in (F5^*)^R such that for EVERY nonzero w in C3 = rowspace(G3):
//        det( G1 diag(d.*w) G2^T ) != 0   (mod 5).                                (*)
// (*) is exactly the criterion of the first-round auditor's slow solver (solver.h).
//
// Method.  DFS over e = d^{-1} (entrywise inverse) with forward checking.  Pruning uses
// "CB constraints": for a codeword x of weight k = n + t (t <= TMAX) in one of the three codes
// and the other two codes (Ga,Gb), Cauchy-Binet gives
//    det(Ga diag(d.*x) Gb^T) = sum_{|T|=n, T in S} mA(T) mB(T) prod_{i in T} d_i x_i
//                            = (prod_{i in S} d_i x_i) * sum_{|U|=t, U in S} beta_U prod_{i in U} e_i,
//    beta_U = mA(S\U) mB(S\U) prod_{i in U} x_i^{-1},       S = supp(x).
// Since prod_{i in S} d_i x_i != 0, the slice is singular iff the e-polynomial vanishes.
// By Lemma 2 of VERDICT.md, nonsingularity of ALL mode-3 slices (*) is equivalent to that of all
// mode-1 and all mode-2 slices, so a vanishing CB constraint from ANY mode kills every completion.
// Pruning is therefore sound; completeness is guaranteed because every surviving leaf is checked
// with the exact criterion (*) by direct Gaussian determinants over ALL projective words of C3.
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#define MAXN 6
#define MAXR 16
#define MAXT 28
#define MAXCON 2400
#define MAXW 4000
static const int FINV5[5] = {0, 1, 3, 2, 4};

typedef struct { uint16_t mask[MAXT]; uint8_t coef[MAXT]; int nt; uint16_t act; uint16_t supp; } Poly;

typedef struct {
  int n, R;
  int G1[MAXN][MAXR], G2[MAXN][MAXR];
  // exact leaf check data: projective words of C3, sorted by weight
  int nw; int8_t W[MAXW][MAXR];
  // constraints
  int ncon; Poly con[MAXCON]; int dead;
  int order[MAXR]; int lvl_start[MAXR + 1]; int lvl_list[MAXCON];
  int order_mode; long long nodes, leaves, leafdets, sols; int stop_after; int found_e[MAXR]; int8_t sol_e[1024][MAXR];
} FS;

static int fs_det(int n, int A0[MAXN][MAXN]) {
  int A[MAXN][MAXN]; memcpy(A, A0, sizeof A); int det = 1;
  for (int c = 0; c < n; c++) {
    int p = -1; for (int r = c; r < n; r++) if (A[r][c]) { p = r; break; }
    if (p < 0) return 0;
    if (p != c) { for (int k = 0; k < n; k++) { int t = A[p][k]; A[p][k] = A[c][k]; A[c][k] = t; } det = (5 - det) % 5; }
    det = det * A[c][c] % 5; int iv = FINV5[A[c][c]];
    for (int r = c + 1; r < n; r++) if (A[r][c]) { int f = A[r][c] * iv % 5;
      for (int k = c; k < n; k++) A[r][k] = (A[r][k] + 5 * 5 - f * A[c][k]) % 5; }
  }
  return det;
}
// minor of G (n x R) on column set mask (|mask| = n), columns in increasing order
static int fs_minor(int n, int G[MAXN][MAXR], int mask) {
  int M[MAXN][MAXN]; int c = 0;
  for (int j = 0; j < MAXR; j++) if (mask >> j & 1) { for (int i = 0; i < n; i++) M[i][c] = G[i][j]; c++; }
  return fs_det(n, M);
}

// add CB constraint for word x (values x[0..R-1]) w.r.t. minor functions given as tables over masks
// mA, mB: arrays indexed by column mask (only |mask|=n entries used), values 0..4.
static void fs_add_con(FS *S, const int8_t *x, const int8_t *mA, const int8_t *mB) {
  int n = S->n, R = S->R; int supp = 0, k = 0;
  for (int j = 0; j < R; j++) if (x[j]) { supp |= 1 << j; k++; }
  int t = k - n;
  Poly *P = &S->con[S->ncon]; P->nt = 0; P->act = 0; P->supp = supp;
  if (t < 0) { S->dead = 1; return; }           // det identically zero
  // enumerate t-subsets U of supp
  int idx[MAXR], m = 0; for (int j = 0; j < R; j++) if (supp >> j & 1) idx[m++] = j;
  int c[MAXR]; for (int i = 0; i < t; i++) c[i] = i;
  while (1) {
    int U = 0, coef = 1;
    for (int i = 0; i < t; i++) { U |= 1 << idx[c[i]]; coef = coef * FINV5[x[idx[c[i]]]] % 5; }
    int T = supp ^ U; coef = coef * mA[T] % 5 * mB[T] % 5;
    if (coef) { P->mask[P->nt] = U; P->coef[P->nt] = coef; P->nt++; P->act |= U; }
    int i = t - 1; while (i >= 0 && c[i] == m - t + i) i--;
    if (i < 0) break;
    c[i]++; for (int j = i + 1; j < t; j++) c[j] = c[j - 1] + 1;
  }
  if (P->nt == 0) { S->dead = 1; return; }       // polynomial identically zero: no scaling works
  if (t == 0) return;                             // nonzero constant: always satisfied
  if (P->nt == 1 && __builtin_popcount(P->mask[0]) == t) {
    // single monomial with unit variables: never zero -> useless, skip
    return;
  }
  S->ncon++;
}

// variable order: greedy, maximize #constraints completed, then #constraints with 1 var left
static void fs_order(FS *S) {
  int R = S->R; int assigned = 0;
  int cnt[MAXCON]; for (int q = 0; q < S->ncon; q++) cnt[q] = __builtin_popcount(S->order_mode == 1 ? S->con[q].supp : S->con[q].act);
  if (S->order_mode == 2) { for (int L = 0; L < R; L++) S->order[L] = L; goto lists; }
  // first var: most frequent
  for (int L = 0; L < R; L++) {
    long best = -1; int bv = -1;
    for (int v = 0; v < R; v++) if (!(assigned >> v & 1)) {
      long comp = 0, one = 0, occ = 0;
      for (int q = 0; q < S->ncon; q++) if ((S->order_mode == 1 ? S->con[q].supp : S->con[q].act) >> v & 1) { occ++; if (cnt[q] == 1) comp++; else if (cnt[q] == 2) one++; }
      long sc = comp * 1000000 + one * 1000 + occ;
      if (sc > best) { best = sc; bv = v; }
    }
    S->order[L] = bv; assigned |= 1 << bv;
    for (int q = 0; q < S->ncon; q++) if ((S->order_mode == 1 ? S->con[q].supp : S->con[q].act) >> bv & 1) cnt[q]--;
  }
  lists:;
  int pos[MAXR]; for (int L = 0; L < R; L++) pos[S->order[L]] = L;
  int k = 0;
  for (int L = 0; L < R; L++) { S->lvl_start[L] = k;
    for (int q = 0; q < S->ncon; q++) { int a = S->con[q].act, last = -1;
      for (int j = 0; j < R; j++) if (a >> j & 1) if (pos[j] > last) last = pos[j];
      if (last == L) S->lvl_list[k++] = q; } }
  S->lvl_start[R] = k;
}

static int fs_leaf_ok(FS *S, const int *e) {
  int n = S->n, R = S->R; int d[MAXR]; for (int j = 0; j < R; j++) d[j] = FINV5[e[j]];
  for (int q = 0; q < S->nw; q++) {
    int x[MAXR]; for (int j = 0; j < R; j++) x[j] = S->W[q][j] * d[j] % 5;
    int M[MAXN][MAXN];
    for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) { int s = 0;
      for (int j = 0; j < R; j++) if (x[j]) s += S->G1[a][j] * x[j] * S->G2[b][j];
      M[a][b] = s % 5; }
    S->leafdets++;
    if (!fs_det(n, M)) return 0;
  }
  return 1;
}

static long long fs_lvl_nodes[MAXR + 1], fs_lvl_cons[MAXR + 1];
static void fs_dfs(FS *S, int L, int *e) {
  S->nodes++; fs_lvl_nodes[L]++;
  if (L == S->R) { S->leaves++; if (fs_leaf_ok(S, e)) { if (!S->sols) memcpy(S->found_e, e, sizeof(int) * MAXR);
    if (S->sols < 1024) for (int j = 0; j < S->R; j++) S->sol_e[S->sols][j] = e[j];
    S->sols++; } return; }
  int v = S->order[L]; int dom = (L == 0) ? 2 : 30;  // bits 1..4 ; level 0 fixed to e=1
  for (int k = S->lvl_start[L]; k < S->lvl_start[L + 1] && dom; k++) {
    Poly *P = &S->con[S->lvl_list[k]]; int A = 0, B = 0;
    for (int t = 0; t < P->nt; t++) { int U = P->mask[t], pr = P->coef[t], hasv = U >> v & 1; U &= ~(1 << v);
      while (U) { int j = __builtin_ctz(U); U &= U - 1; pr *= e[j]; }
      if (hasv) A += pr; else B += pr; }
    A %= 5; B %= 5;
    if (A) { int f = (5 - B) * FINV5[A] % 5; dom &= ~(1 << f); }
    else if (!B) dom = 0;
  }
  for (int val = 1; val <= 4; val++) if (dom >> val & 1) {
    e[v] = val; fs_dfs(S, L + 1, e);
    if (S->stop_after && S->sols >= S->stop_after) return;
  }
  e[v] = 0;
}

static long long fs_run(FS *S) {
  S->nodes = S->leaves = S->leafdets = S->sols = 0;
  if (S->dead) return 0;
  fs_order(S);
  int e[MAXR] = {0}; fs_dfs(S, 0, e); return S->sols;
}

// ---------- generic front end (direct minors), used for controls and for validation ----------
static void fs_words(int n, int R, int G[MAXN][MAXR], int8_t (*out)[MAXR], int *wt, int *nout) {
  int tot = 1; for (int i = 0; i < n; i++) tot *= 5; int k = 0;
  for (int m = 1; m < tot; m++) {
    int c[MAXN], t = m; for (int i = 0; i < n; i++) { c[i] = t % 5; t /= 5; }
    int first = -1; for (int i = n - 1; i >= 0; i--) if (c[i]) { first = i; break; }
    if (c[first] != 1) continue;
    int w = 0; for (int j = 0; j < R; j++) { int s = 0; for (int i = 0; i < n; i++) s += c[i] * G[i][j]; out[k][j] = s % 5; if (s % 5) w++; }
    wt[k] = w; k++;
  }
  *nout = k;
}
static int8_t g_tab[3][1 << MAXR];   // minor tables for the generic front end
// modes: bit0 = mode-3 words (C3 vs C1,C2), bit1 = mode-2 words (C2 vs C1,C3), bit2 = mode-1 words
static void fs_setup_generic(FS *S, int n, int R, int G1[][MAXR], int G2[][MAXR], int G3[][MAXR], int tmax, int modes) {
  S->n = n; S->R = R; S->ncon = 0; S->dead = 0; S->stop_after = 0;
  int (*Gs[3])[MAXR] = {G1, G2, G3};
  static int GG[3][MAXN][MAXR];
  for (int t = 0; t < 3; t++) for (int i = 0; i < n; i++) for (int j = 0; j < R; j++) GG[t][i][j] = Gs[t][i][j];
  for (int i = 0; i < n; i++) for (int j = 0; j < R; j++) { S->G1[i][j] = G1[i][j]; S->G2[i][j] = G2[i][j]; }
  for (int t = 0; t < 3; t++) for (int m = 0; m < (1 << R); m++) g_tab[t][m] = (__builtin_popcount(m) == n) ? fs_minor(n, GG[t], m) : 0;
  static int8_t ws[MAXW][MAXR]; static int wt[MAXW]; int nw;
  // leaf words: C3, sorted by weight
  fs_words(n, R, GG[2], ws, wt, &nw); S->nw = 0;
  for (int w = 0; w <= R; w++) for (int q = 0; q < nw; q++) if (wt[q] == w) memcpy(S->W[S->nw++], ws[q], MAXR);
  for (int md = 0; md < 3; md++) if (modes >> md & 1) {
    int c = 2 - md;                 // code whose words are used: md=0 -> C3, md=1 -> C2, md=2 -> C1
    int a = (c == 0) ? 1 : 0, b = (c == 2) ? 1 : 2;
    fs_words(n, R, GG[c], ws, wt, &nw);
    for (int q = 0; q < nw; q++) if (wt[q] <= n + tmax) { fs_add_con(S, ws[q], g_tab[a], g_tab[b]); if (S->ncon >= MAXCON - 1) return; }
  }
}
