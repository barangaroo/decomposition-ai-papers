// fsfast.h -- table-driven front end for the fast solver, specialised to n=6, R=12 and to triples
// (C1, C2, C3) = (M_a, sigma(M_b), tau(M_c))  with  G_p[:, p(j)] = G_x[:, j]  (p a permutation).
// Builds exactly the same weight-7 CB constraints (all three modes, tmax=1) as fs_setup_generic,
// but from precomputed minor tables; DFS / forward checking / exact leaf check as in fs.h.
// Validated against fs.h constraint-for-constraint (cmp_fast.c) and count-for-count.
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#ifndef FS_H_INCLUDED
static const int FINV5[5] = {0, 1, 3, 2, 4};
#endif
static int16_t RANK6[4096]; static int UNRANK6[924];
static uint8_t MUL5[5][5]; static uint8_t KILL[5][128];
typedef struct {            // per class
  int G[6][12];
  int8_t minor[924];        // det G[:,T] by rank of T (columns increasing)
  int nw7; uint16_t w7supp[400]; int8_t w7val[400][12];   // projective weight-7 words
  int nw; int8_t W[3906][12]; // all projective words sorted by weight (for the exact leaf check)
} ClassData;

static int ff_det6(int A0[6][6]) {
  int A[6][6]; memcpy(A, A0, sizeof A); int det = 1;
  for (int c = 0; c < 6; c++) {
    int p = -1; for (int r = c; r < 6; r++) if (A[r][c]) { p = r; break; }
    if (p < 0) return 0;
    if (p != c) { for (int k = 0; k < 6; k++) { int t = A[p][k]; A[p][k] = A[c][k]; A[c][k] = t; } det = (5 - det) % 5; }
    det = det * A[c][c] % 5; int iv = FINV5[A[c][c]];
    for (int r = c + 1; r < 6; r++) if (A[r][c]) { int f = A[r][c] * iv % 5;
      for (int k = c; k < 6; k++) A[r][k] = (A[r][k] + 25 - f * A[c][k]) % 5; }
  }
  return det;
}
static void ff_init(void) {
  int k = 0; for (int m = 0; m < 4096; m++) { RANK6[m] = -1; if (__builtin_popcount(m) == 6) { RANK6[m] = k; UNRANK6[k] = m; k++; } }
  for (int a = 0; a < 5; a++) for (int b = 0; b < 5; b++) MUL5[a][b] = a * b % 5;
  for (int ni = 0; ni < 5; ni++) for (int sv = 0; sv < 128; sv++) KILL[ni][sv] = (sv % 5) ? (uint8_t)~(1 << (sv % 5 * ni % 5)) : 0xff;
}
static void ff_class(ClassData *C, int G[6][12]) {
  memcpy(C->G, G, sizeof C->G);
  for (int r = 0; r < 924; r++) { int M[6][6], c = 0, m = UNRANK6[r];
    for (int j = 0; j < 12; j++) if (m >> j & 1) { for (int i = 0; i < 6; i++) M[i][c] = G[i][j]; c++; }
    C->minor[r] = ff_det6(M); }
  static int8_t tmp[3906][12]; static int wt[3906]; int nt = 0; C->nw7 = 0;
  for (int m = 1; m < 15625; m++) {
    int c[6], t = m; for (int i = 0; i < 6; i++) { c[i] = t % 5; t /= 5; }
    int first = -1; for (int i = 5; i >= 0; i--) if (c[i]) { first = i; break; }
    if (c[first] != 1) continue;
    int w = 0, supp = 0; for (int j = 0; j < 12; j++) { int s = 0; for (int i = 0; i < 6; i++) s += c[i] * G[i][j]; tmp[nt][j] = s % 5; if (s % 5) { w++; supp |= 1 << j; } }
    wt[nt] = w;
    if (w == 7) { C->w7supp[C->nw7] = supp; memcpy(C->w7val[C->nw7], tmp[nt], 12); C->nw7++; }
    nt++;
  }
  C->nw = 0; for (int w = 0; w <= 12; w++) for (int q = 0; q < nt; q++) if (wt[q] == w) memcpy(C->W[C->nw++], tmp[q], 12);
}
// minors of G_p (G_p[:, p(j)] = G[:, j]) by rank, via sign of the column reordering
static void ff_coset_minors(const ClassData *C, const int *p, int8_t *out) {
  int pinv[12]; for (int j = 0; j < 12; j++) pinv[p[j]] = j;
  for (int r = 0; r < 924; r++) { int m = UNRANK6[r], v[6], k = 0, mm = 0;
    for (int j = 0; j < 12; j++) if (m >> j & 1) { v[k++] = pinv[j]; mm |= 1 << pinv[j]; }
    int inv = 0; for (int x = 0; x < 6; x++) for (int y = x + 1; y < 6; y++) inv += v[x] > v[y];
    int val = C->minor[RANK6[mm]]; out[r] = (inv & 1) ? (5 - val) % 5 : val; }
}
static inline int ff_mapmask(const uint16_t *lo, const uint16_t *hi, int m) { return lo[m & 63] | hi[m >> 6]; }
static void ff_maptabs(const int *p, uint16_t *lo, uint16_t *hi) {
  for (int m = 0; m < 64; m++) { int a = 0, b = 0; for (int j = 0; j < 6; j++) if (m >> j & 1) { a |= 1 << p[j]; b |= 1 << p[j + 6]; } lo[m] = a; hi[m] = b; }
}

// ---------- linear-constraint solver ----------
#define FMAXC 1300
typedef struct { uint8_t nv; uint8_t var[7]; uint8_t coef[7]; uint16_t act; } LCon;
typedef struct {
  int ncon, dead; LCon con[FMAXC];
  int order[12]; int lvl_start[13]; int lvl_q[FMAXC]; int built;
  // per level evaluation records: other vars + coefs, and -1/beta_last
  struct { uint8_t no; uint8_t var[6]; uint8_t coef[6]; uint8_t ninv; } ev[FMAXC];
  long long nodes, leaves, sols; int found_e[12];
  // leaf check context
  const int (*G1)[12]; const int (*G2)[12]; const ClassData *C3; const int *tau;
} FF;

static inline void ff_add(FF *F, const int *vars, const int *coefs) {
  LCon *L = &F->con[F->ncon]; L->nv = 0; L->act = 0;
  for (int k = 0; k < 7; k++) if (coefs[k]) { L->var[L->nv] = vars[k]; L->coef[L->nv] = coefs[k]; L->nv++; L->act |= 1 << vars[k]; }
  if (L->nv == 0) { F->dead = 1; return; }
  if (L->nv == 1) return;           // single unit monomial: never zero
  F->ncon++;
}

#define NWQ ((FMAXC + 63) / 64)
static void ff_order(FF *F) {
  // bit-parallel greedy: E[k] = set of constraints with exactly k unassigned active variables.
  // score(v) = 1e6*|adj(v) & E1| + 1e3*|adj(v) & E2| + |adj(v)|, ties -> smallest v (same as fs.h)
  int nq = F->ncon, nwq = (nq + 63) / 64;
  uint64_t adj[12][NWQ], E[8][NWQ];
  memset(adj, 0, sizeof adj); memset(E, 0, sizeof E);
  for (int q = 0; q < nq; q++) { int a = F->con[q].act; E[F->con[q].nv][q >> 6] |= 1ULL << (q & 63);
    while (a) { int j = __builtin_ctz(a); a &= a - 1; adj[j][q >> 6] |= 1ULL << (q & 63); } }
  int occ[12]; for (int v = 0; v < 12; v++) { int c = 0; for (int w = 0; w < nwq; w++) c += __builtin_popcountll(adj[v][w]); occ[v] = c; }
  int assigned = 0; int cntl[13] = {0}; int lastl[FMAXC];
  for (int L = 0; L < 12; L++) {
    long best = -1; int bv = -1;
    for (int v = 0; v < 12; v++) if (!(assigned >> v & 1)) { long c1 = 0, c2 = 0;
      for (int w = 0; w < nwq; w++) { c1 += __builtin_popcountll(adj[v][w] & E[1][w]); c2 += __builtin_popcountll(adj[v][w] & E[2][w]); }
      long sc = c1 * 1000000 + c2 * 1000 + occ[v]; if (sc > best) { best = sc; bv = v; } }
    F->order[L] = bv; assigned |= 1 << bv;
    for (int w = 0; w < nwq; w++) { uint64_t A = adj[bv][w];
      uint64_t newly0 = E[1][w] & A;
      for (int k = 0; k < 7; k++) E[k][w] = (E[k][w] & ~A) | (E[k + 1][w] & A);
      E[7][w] &= ~A;
      while (newly0) { int q = w * 64 + __builtin_ctzll(newly0); newly0 &= newly0 - 1; lastl[q] = L; cntl[L + 1]++; } }
  }
  for (int L = 0; L < 12; L++) cntl[L + 1] += cntl[L];
  for (int L = 0; L <= 12; L++) F->lvl_start[L] = cntl[L];
  for (int q = 0; q < nq; q++) F->lvl_q[cntl[lastl[q]]++] = q;
  F->built = 0;
}
static void ff_build_level(FF *F, int L) {
  int lv = F->order[L];
  for (int k = F->lvl_start[L]; k < F->lvl_start[L + 1]; k++) { LCon *C = &F->con[F->lvl_q[k]]; int no = 0;
    for (int t = 0; t < C->nv; t++) if (C->var[t] == lv) F->ev[k].ninv = (5 - FINV5[C->coef[t]]) % 5; else { F->ev[k].var[no] = C->var[t]; F->ev[k].coef[no] = C->coef[t]; no++; }
    for (int t = no; t < 6; t++) { F->ev[k].var[t] = 12; F->ev[k].coef[t] = 0; }   // pad: e[12] is a dummy slot
    F->ev[k].no = no; }
  F->built |= 1 << L;
}

static int ff_leaf_ok(FF *F, const int *e) {
  int d[12]; for (int j = 0; j < 12; j++) d[j] = FINV5[e[j]];
  const ClassData *C = F->C3; const int *tau = F->tau;
  for (int q = 0; q < C->nw; q++) {
    int x[12]; for (int j = 0; j < 12; j++) x[tau[j]] = C->W[q][j];   // word of tau(M_c)
    for (int j = 0; j < 12; j++) x[j] = x[j] * d[j] % 5;
    int M[6][6];
    for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) { int s = 0;
      for (int j = 0; j < 12; j++) if (x[j]) s += F->G1[a][j] * x[j] * F->G2[b][j];
      M[a][b] = s % 5; }
    if (!ff_det6(M)) return 0;
  }
  return 1;
}
static void ff_dfs(FF *F, int L, int *e) {
  F->nodes++;
  if (L == 12) { F->leaves++; if (ff_leaf_ok(F, e)) { if (!F->sols) memcpy(F->found_e, e, sizeof(int) * 12); F->sols++; } return; }
  int v = F->order[L]; int dom = (L == 0) ? 2 : 30;
  if (!(F->built >> L & 1)) ff_build_level(F, L);
  for (int k = F->lvl_start[L]; k < F->lvl_start[L + 1] && dom; k++) {
    const uint8_t *cv = F->ev[k].var, *cc = F->ev[k].coef;
    int s = cc[0] * e[cv[0]] + cc[1] * e[cv[1]] + cc[2] * e[cv[2]] + cc[3] * e[cv[3]] + cc[4] * e[cv[4]] + cc[5] * e[cv[5]];
    dom &= KILL[F->ev[k].ninv][s];
  }
  for (int val = 1; val <= 4; val++) if (dom >> val & 1) { e[v] = val; ff_dfs(F, L + 1, e); }
  e[v] = 0;
}

// Per-sigma precomputation (C2 = sigma(M_b)) for row class a (C1 = M_a)
typedef struct {
  int n1, n2;                                  // # mode-1 words (of M_a), # mode-2 words (of sigma M_b)
  uint8_t v1[400][7], r1[400][7]; int16_t k1[400][7]; uint8_t p1[400][7];   // mode 1: var, (unused), rank, pre = m2*inv(u)
  uint8_t v2[400][7]; int16_t k2[400][7]; uint8_t p2[400][7];               // mode 2: var, rank, pre = m1*inv(v)
  int8_t m2[924];
  int G2[6][12]; int sig[12];
} SigmaPre;

static void ff_sigma_pre(SigmaPre *P, const ClassData *A, const ClassData *B, const int *sig) {
  memcpy(P->sig, sig, sizeof P->sig);
  ff_coset_minors(B, sig, P->m2);
  for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) P->G2[i][sig[j]] = B->G[i][j];
  // mode 1: words u of C1 = M_a ; beta_i = m2(S\i) m3(S\i) inv(u_i)
  P->n1 = A->nw7;
  for (int q = 0; q < A->nw7; q++) { int S = A->w7supp[q], k = 0;
    for (int i = 0; i < 12; i++) if (S >> i & 1) { int r = RANK6[S ^ (1 << i)];
      P->v1[q][k] = i; P->k1[q][k] = r; P->p1[q][k] = MUL5[P->m2[r]][FINV5[A->w7val[q][i]]]; k++; } }
  // mode 2: words v' of sigma(M_b): v'[sig(i)] = v[i]; beta_j = m1(S'\j) m3(S'\j) inv(v'_j)
  P->n2 = B->nw7;
  for (int q = 0; q < B->nw7; q++) { int S = B->w7supp[q], Sp = 0, k = 0;
    for (int i = 0; i < 12; i++) if (S >> i & 1) Sp |= 1 << sig[i];
    for (int i = 0; i < 12; i++) if (S >> i & 1) { int j = sig[i]; int r = RANK6[Sp ^ (1 << j)];
      P->v2[q][k] = j; P->k2[q][k] = r; P->p2[q][k] = MUL5[A->minor[r]][FINV5[B->w7val[q][i]]]; k++; } }
}

// Solve triple (M_a, sigma M_b, tau M_c).  m3 = minor table of tau(M_c) (by rank).
#ifdef FF_PROF
#include <time.h>
static double ff_t0, ff_t1, ff_t2, ff_t3;
#endif
static long long ff_solve(FF *F, const ClassData *A, const SigmaPre *P, const ClassData *Cc, const int *tau, const int8_t *m3) {
#ifdef FF_PROF
  ff_t0 += clock();
#endif
  F->ncon = 0; F->dead = 0; int vars[7], co[7];
  for (int q = 0; q < P->n1; q++) { for (int k = 0; k < 7; k++) { vars[k] = P->v1[q][k]; co[k] = MUL5[P->p1[q][k]][m3[P->k1[q][k]]]; } ff_add(F, vars, co); }
  for (int q = 0; q < P->n2; q++) { for (int k = 0; k < 7; k++) { vars[k] = P->v2[q][k]; co[k] = MUL5[P->p2[q][k]][m3[P->k2[q][k]]]; } ff_add(F, vars, co); }
  uint16_t lo[64], hi[64]; ff_maptabs(tau, lo, hi);
  for (int q = 0; q < Cc->nw7; q++) { int S = Cc->w7supp[q], Sp = ff_mapmask(lo, hi, S), k = 0;
    for (int i = 0; i < 12; i++) if (S >> i & 1) { int j = tau[i]; int r = RANK6[Sp ^ (1 << j)];
      vars[k] = j; co[k] = MUL5[MUL5[A->minor[r]][P->m2[r]]][FINV5[Cc->w7val[q][i]]]; k++; }
    ff_add(F, vars, co); }
  F->nodes = F->leaves = F->sols = 0;
  if (F->dead) return 0;
#ifdef FF_PROF
  ff_t1 += clock();
#endif
  ff_order(F);
#ifdef FF_PROF
  ff_t2 += clock();
#endif
  F->G1 = (const int (*)[12])A->G; F->G2 = (const int (*)[12])P->G2; F->C3 = Cc; F->tau = tau;
  int e[13] = {0}; ff_dfs(F, 0, e);
#ifdef FF_PROF
  ff_t3 += clock();
#endif
  return F->sols;
}
