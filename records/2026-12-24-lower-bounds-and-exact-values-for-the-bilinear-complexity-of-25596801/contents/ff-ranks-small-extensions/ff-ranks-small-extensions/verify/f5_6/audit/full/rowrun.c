// rowrun.c -- second-round auditor's own S_3/monomial reduction + exhaustive solve of one u-row.
//
// Row u: C1 = M_a with a = class of rank u (ranks: |PAut| decreasing, id increasing).
// For every b,c with u <= rank(b) <= rank(c):
//   L_x  = MI(a,x) cosets: distinct codes sigma(M_x) (sigma in S_12) that are MI with M_a,
//          found by a plain DFS over S_12 and deduplicated by their weight-6 support set
//          (valid because |Aut(S6(M_x))| = |PAut(M_x)|, checked below for every class).
//   orbits of PAut(M_a) (left action rho.sigma) on L_b; sigma runs over orbit representatives;
//   tau runs over all of L_c compatible with sigma (sigma M_b MI tau M_c);
//   if b == c : only tau with orb(tau) >= orb(sigma)                       (mode-2/3 swap)
//   if b == a != c : sigma only over reps of <PAut-orbits, inversion>     (mode-1/2 swap)
// (proofs: VERDICT.md, section 3).  Each triple (M_a, sigma M_b, tau M_c) is solved by fsfast.h.
//
// usage: rowrun G31.txt u nthreads mode     mode 0 = count only, 1 = count + solve
#include <stdio.h>
#include <stdlib.h>
#include <pthread.h>
#include <stdatomic.h>
#include <time.h>
#include <sys/time.h>
#include "fsfast.h"

static int G[31][6][12]; static ClassData CD[31];
static int nS6[31], S6[31][128];
static int npaut[31]; static int (*paut[31])[12]; static int nautS6[31];
static int rankof[31], classat[31];
static double now(void) { struct timeval t; gettimeofday(&t, 0); return t.tv_sec + t.tv_usec * 1e-6; }

// ---------------- automorphisms ----------------
static int isS6[31][4096];
static int perm[12], used;
static long long dfs_count; static int (*dfs_store)[12]; static long long dfs_cap;
static int blk[12][128], nblk[12];
static void setup_blocks(int x) { for (int j = 0; j < 12; j++) nblk[j] = 0;
  for (int q = 0; q < nS6[x]; q++) { int m = S6[x][q], mx = 31 - __builtin_clz(m); blk[mx][nblk[mx]++] = m; } }
static int mapmask(const int *p, int m) { int r = 0; while (m) { int j = __builtin_ctz(m); m &= m - 1; r |= 1 << p[j]; } return r; }
static void aut_dfs(int x, int i) {
  if (i == 12) { if (dfs_count < dfs_cap) memcpy(dfs_store[dfs_count], perm, sizeof perm); dfs_count++; return; }
  for (int v = 0; v < 12; v++) if (!(used >> v & 1)) {
    perm[i] = v; int ok = 1;
    for (int q = 0; q < nblk[i] && ok; q++) { int r = 0, m = blk[i][q]; for (int j = 0; j <= i; j++) if (m >> j & 1) r |= 1 << perm[j]; if (!isS6[x][r]) ok = 0; }
    if (ok) { used |= 1 << v; aut_dfs(x, i + 1); used &= ~(1 << v); }
  }
}
// does permutation p extend to a monomial automorphism of M_x?  solve G' D H^T = 0 for diagonal D
static int rank_solve_units(int A[64][13], int rows, int cols);
static int monomial_ext(int x, const int *p) {
  // parity check H of M_x: kernel of G (6 x 12)
  static int H[31][6][12]; static int haveH[31];
  if (!haveH[x]) { // compute nullspace of G[x]
    int M[6][12]; memcpy(M, G[x], sizeof M); int piv[6], r = 0, pc[12] = {0};
    for (int c = 0; c < 12 && r < 6; c++) { int pr = -1; for (int i = r; i < 6; i++) if (M[i][c]) { pr = i; break; } if (pr < 0) continue;
      for (int k = 0; k < 12; k++) { int t = M[pr][k]; M[pr][k] = M[r][k]; M[r][k] = t; }
      int iv = FINV5[M[r][c]]; for (int k = 0; k < 12; k++) M[r][k] = M[r][k] * iv % 5;
      for (int i = 0; i < 6; i++) if (i != r && M[i][c]) { int f = M[i][c]; for (int k = 0; k < 12; k++) M[i][k] = (M[i][k] + 25 - f * M[r][k]) % 5; }
      piv[r] = c; pc[c] = 1; r++; }
    int h = 0; for (int c = 0; c < 12; c++) if (!pc[c]) { int v[12] = {0}; v[c] = 1; for (int i = 0; i < r; i++) v[piv[i]] = (5 - M[i][c]) % 5; memcpy(H[x][h], v, sizeof v); h++; }
    haveH[x] = 1;
  }
  int Gp[6][12]; for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) Gp[i][p[j]] = G[x][i][j];
  // equations: for each i,k: sum_j Gp[i][j] H[k][j] D_j = 0
  int A[64][13]; int rows = 0;
  for (int i = 0; i < 6; i++) for (int k = 0; k < 6; k++) { for (int j = 0; j < 12; j++) A[rows][j] = Gp[i][j] * H[x][k][j] % 5; rows++; }
  return rank_solve_units(A, rows, 12);
}
// returns 1 iff the homogeneous system A D = 0 has a solution with all D_j != 0
static int rank_solve_units(int A[64][13], int rows, int cols) {
  int r = 0, piv[12], pc[12] = {0};
  for (int c = 0; c < cols && r < rows; c++) { int pr = -1; for (int i = r; i < rows; i++) if (A[i][c]) { pr = i; break; } if (pr < 0) continue;
    for (int k = 0; k < cols; k++) { int t = A[pr][k]; A[pr][k] = A[r][k]; A[r][k] = t; }
    int iv = FINV5[A[r][c]]; for (int k = 0; k < cols; k++) A[r][k] = A[r][k] * iv % 5;
    for (int i = 0; i < rows; i++) if (i != r && A[i][c]) { int f = A[i][c]; for (int k = 0; k < cols; k++) A[i][k] = (A[i][k] + 25 - f * A[r][k]) % 5; }
    piv[r] = c; pc[c] = 1; r++; }
  int fr[12], nf = 0; for (int c = 0; c < cols; c++) if (!pc[c]) fr[nf++] = c;
  if (nf > 6) { fprintf(stderr, "nullity too big\n"); exit(1); }
  int tot = 1; for (int i = 0; i < nf; i++) tot *= 5;
  for (int m = 1; m < tot; m++) { int D[12] = {0}, t = m; for (int i = 0; i < nf; i++) { D[fr[i]] = t % 5; t /= 5; }
    for (int i = 0; i < r; i++) { int s = 0; for (int k = 0; k < nf; k++) s += A[i][fr[k]] * D[fr[k]]; D[piv[i]] = (5 - s % 5) % 5; }
    int ok = 1; for (int c = 0; c < cols; c++) if (!D[c]) ok = 0; if (ok) return 1; }
  return 0;
}

// ---------------- MI coset lists ----------------
typedef struct { uint64_t w[15]; } Bits;
typedef struct {
  long long n, cap; int8_t (*perm)[12]; Bits *X, *Y; int *orb; int8_t (*m)[924];
  long long *ht; long long hcap; long long leaves; int norb; int *orbrep;
} List;
static List LS[31];
static uint64_t hbits(const Bits *b) { uint64_t h = 1469598103934665603ULL; for (int i = 0; i < 15; i++) { h ^= b->w[i]; h *= 1099511628211ULL; h ^= h >> 29; } return h; }
static long long lookup(List *L, const Bits *b) {
  if (!L->hcap) return -1;
  uint64_t h = hbits(b) & (L->hcap - 1);
  while (L->ht[h] >= 0) { if (!memcmp(&L->X[L->ht[h]], b, sizeof(Bits))) return L->ht[h]; h = (h + 1) & (L->hcap - 1); }
  return -1;
}
static void insert(List *L, const Bits *b, long long idx) {
  if (2 * (L->n + 1) > L->hcap) { // grow
    long long nc = L->hcap ? L->hcap * 2 : 1 << 16; free(L->ht); L->ht = malloc(nc * sizeof(long long)); L->hcap = nc;
    for (long long i = 0; i < nc; i++) L->ht[i] = -1;
    for (long long k = 0; k < idx; k++) { uint64_t h = hbits(&L->X[k]) & (nc - 1); while (L->ht[h] >= 0) h = (h + 1) & (nc - 1); L->ht[h] = k; }
  }
  uint64_t h = hbits(b) & (L->hcap - 1); while (L->ht[h] >= 0) h = (h + 1) & (L->hcap - 1); L->ht[h] = idx;
}
static void setbit(Bits *b, int r) { b->w[r >> 6] |= 1ULL << (r & 63); }

typedef struct { int a, x; int perm[12]; int used; int blk[12][128], nblk[12]; uint8_t forbid[4096]; int img[128]; List *L; } MIctx;
static void mi_dfs(MIctx *C, int i) {
  if (i == 12) {
    C->L->leaves++;
    Bits X = {{0}}, Y = {{0}};
    for (int q = 0; q < nS6[C->x]; q++) { int m = mapmask(C->perm, S6[C->x][q]); setbit(&X, RANK6[m]); setbit(&Y, RANK6[4095 ^ m]); }
    if (lookup(C->L, &X) >= 0) return;
    List *L = C->L; if (L->n == L->cap) { L->cap = L->cap ? 2 * L->cap : 1024; L->perm = realloc(L->perm, L->cap * 12); L->X = realloc(L->X, L->cap * sizeof(Bits)); L->Y = realloc(L->Y, L->cap * sizeof(Bits)); }
    for (int j = 0; j < 12; j++) L->perm[L->n][j] = C->perm[j];
    L->X[L->n] = X; L->Y[L->n] = Y; insert(L, &X, L->n); L->n++;
    return;
  }
  for (int v = 0; v < 12; v++) if (!(C->used >> v & 1)) {
    C->perm[i] = v; int ok = 1;
    for (int q = 0; q < C->nblk[i] && ok; q++) { int r = 0, m = C->blk[i][q]; for (int j = 0; j <= i; j++) if (m >> j & 1) r |= 1 << C->perm[j]; if (C->forbid[r]) ok = 0; }
    if (ok) { C->used |= 1 << v; mi_dfs(C, i + 1); C->used &= ~(1 << v); }
  }
}
static void build_list(int a, int x) {
  MIctx *C = calloc(1, sizeof(MIctx)); C->a = a; C->x = x; C->L = &LS[x];
  for (int q = 0; q < nS6[a]; q++) C->forbid[4095 ^ S6[a][q]] = 1;
  for (int q = 0; q < nS6[x]; q++) { int m = S6[x][q], mx = 31 - __builtin_clz(m); C->blk[mx][C->nblk[mx]++] = m; }
  mi_dfs(C, 0); free(C);
}

// ---------------- threads ----------------
static int g_u, g_a, g_mode, g_nth;
static int xs[31], nxs;                    // classes with rank >= u, in rank order
static atomic_int next_item;
static void *th_lists(void *arg) { int k; while ((k = atomic_fetch_add(&next_item, 1)) < nxs) build_list(g_a, xs[k]); return 0; }
typedef struct { long long lo, hi; int x; } MinorJob;
static MinorJob mjobs[4096]; static int nmj;
static void *th_minors(void *arg) { int k; while ((k = atomic_fetch_add(&next_item, 1)) < nmj) { MinorJob *J = &mjobs[k]; List *L = &LS[J->x];
    for (long long i = J->lo; i < J->hi; i++) { int p[12]; for (int j = 0; j < 12; j++) p[j] = L->perm[i][j]; ff_coset_minors(&CD[J->x], p, L->m[i]); } } return 0; }

// work items: (b index in xs, sigma index)
typedef struct { int bi; long long s; } Item;
static Item *items; static long long nitems;
static int *invorb[31];                    // for b == a: orbit id of inverse
static long long cellcnt[31][31], cellcnt_search[31][31];
static pthread_mutex_t mtx = PTHREAD_MUTEX_INITIALIZER;
static long long tot_solved, tot_sols, tot_nodes, tot_leaves, tot_dead; static atomic_llong done_items;
static FILE *solf;
static inline int compat(const Bits *X, const Bits *Y) { for (int i = 0; i < 15; i++) if (X->w[i] & Y->w[i]) return 0; return 1; }
static void *th_solve(void *arg) {
  FF *F = malloc(sizeof(FF)); SigmaPre *P = malloc(sizeof(SigmaPre));
  long long lsolved = 0, lsols = 0, lnodes = 0, lleaves = 0, ldead = 0; long long lcell[31][31] = {{0}}, lcellsw[31][31] = {{0}};
  long long k;
  while ((k = atomic_fetch_add(&next_item, 1)) < nitems) {
    int bi = items[k].bi, b = xs[bi]; long long s = items[k].s; List *Lb = &LS[b];
    int sig[12]; for (int j = 0; j < 12; j++) sig[j] = Lb->perm[s][j];
    int search_ok = 1;   // search-style inversion reduction applies only to b == a, c != a
    int invrep = (b == g_a) ? (Lb->orb[s] <= invorb[b][s]) : 1;
    if (g_mode) ff_sigma_pre(P, &CD[g_a], &CD[b], sig);
    for (int ci = bi; ci < nxs; ci++) { int c = xs[ci]; List *Lc = &LS[c];
      int use = 1; if (b == g_a && c != g_a && !invrep) use = 0;   // reduced (solving) scheme = search scheme
      for (long long t = 0; t < Lc->n; t++) {
        if (b == c && Lc->orb[t] < Lb->orb[s]) continue;
        if (!compat(&Lb->X[s], &Lc->Y[t])) continue;
        lcell[bi][ci]++; if (use) lcellsw[bi][ci]++;
        if (g_mode && use) { int tau[12]; for (int j = 0; j < 12; j++) tau[j] = Lc->perm[t][j];
          long long r = ff_solve(F, &CD[g_a], P, &CD[c], tau, Lc->m[t]);
          lsolved++; lsols += r; lnodes += F->nodes; lleaves += F->leaves; ldead += F->dead;
          if (r) { pthread_mutex_lock(&mtx); fprintf(solf, "SOLUTION u=%d b=%d c=%d sigma=%lld tau=%lld count=%lld\n", g_u, b, c, s, t, r); fflush(solf); pthread_mutex_unlock(&mtx); }
        }
      }
    }
    (void)search_ok; atomic_fetch_add(&done_items, 1);
  }
  pthread_mutex_lock(&mtx);
  tot_solved += lsolved; tot_sols += lsols; tot_nodes += lnodes; tot_leaves += lleaves; tot_dead += ldead;
  for (int i = 0; i < 31; i++) for (int j = 0; j < 31; j++) { cellcnt[i][j] += lcell[i][j]; cellcnt_search[i][j] += lcellsw[i][j]; }
  pthread_mutex_unlock(&mtx); free(F); free(P); return 0;
}

int main(int argc, char **argv) {
  ff_init(); double T0 = now();
  FILE *f = fopen(argv[1], "r"); for (int c = 0; c < 31; c++) for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) fscanf(f, "%d", &G[c][i][j]);
  g_u = atoi(argv[2]); g_nth = atoi(argv[3]); g_mode = atoi(argv[4]);
  char fn[256]; sprintf(fn, "logs/row%02d_solutions.txt", g_u); solf = fopen(fn, "w");
  for (int c = 0; c < 31; c++) { ff_class(&CD[c], G[c]); nS6[c] = 0;
    for (int q = 0; q < CD[c].nw; q++) { int w = 0, m = 0; for (int j = 0; j < 12; j++) if (CD[c].W[q][j]) { w++; m |= 1 << j; } if (w == 6 && !isS6[c][m]) { isS6[c][m] = 1; S6[c][nS6[c]++] = m; } } }
  // automorphism groups
  for (int x = 0; x < 31; x++) {
    setup_blocks(x); dfs_cap = 100000; dfs_store = malloc(dfs_cap * sizeof(int[12])); dfs_count = 0; used = 0; aut_dfs(x, 0);
    nautS6[x] = dfs_count; paut[x] = malloc(dfs_count * sizeof(int[12])); npaut[x] = 0;
    for (long long k = 0; k < dfs_count; k++) if (monomial_ext(x, dfs_store[k])) memcpy(paut[x][npaut[x]++], dfs_store[k], sizeof(int[12]));
    free(dfs_store);
  }
  int ord[31]; for (int i = 0; i < 31; i++) ord[i] = i;
  for (int i = 0; i < 31; i++) for (int j = i + 1; j < 31; j++) { int A = ord[i], B = ord[j]; if (npaut[B] > npaut[A] || (npaut[B] == npaut[A] && B < A)) { ord[i] = B; ord[j] = A; } }
  for (int i = 0; i < 31; i++) { classat[i] = ord[i]; rankof[ord[i]] = i; }
  printf("classes (rank:id |S6| |Aut(S6)| |PAut_mon|):"); for (int i = 0; i < 31; i++) printf(" %d:M%d/%d/%d/%d", i, classat[i], nS6[classat[i]], nautS6[classat[i]], npaut[classat[i]]); printf("\n");
  for (int x = 0; x < 31; x++) if (nautS6[x] != npaut[x]) { printf("FATAL: |Aut(S6)| != |PAut| for class %d\n", x); return 1; }
  g_a = classat[g_u]; nxs = 0; for (int i = g_u; i < 31; i++) xs[nxs++] = classat[i];
  // MI lists
  pthread_t th[64]; atomic_store(&next_item, 0);
  for (int t = 0; t < g_nth; t++) pthread_create(&th[t], 0, th_lists, 0); for (int t = 0; t < g_nth; t++) pthread_join(th[t], 0);
  long long totL = 0;
  for (int k = 0; k < nxs; k++) { List *L = &LS[xs[k]]; totL += L->n;
    if (L->leaves != L->n * npaut[xs[k]]) { printf("FATAL: leaves %lld != |L| %lld * |PAut| %d for class %d\n", L->leaves, L->n, npaut[xs[k]], xs[k]); return 1; } }
  printf("u=%d a=M%d: MI cosets per class:", g_u, g_a); for (int k = 0; k < nxs; k++) printf(" M%d:%lld", xs[k], LS[xs[k]].n); printf("  total=%lld  (%.1fs)\n", totL, now() - T0); fflush(stdout);
  // generators of PAut(M_a)
  int gens[16][12], ng = 0; { int na = npaut[g_a]; int (*grp)[12] = malloc(na * sizeof(int[12])); int gs = 1; for (int j = 0; j < 12; j++) grp[0][j] = j;
    for (int k = 0; k < na && gs < na; k++) { int in = 0; for (int q = 0; q < gs; q++) if (!memcmp(grp[q], paut[g_a][k], sizeof(int[12]))) { in = 1; break; } if (in) continue;
      memcpy(gens[ng++], paut[g_a][k], sizeof(int[12]));
      // closure
      gs = 1; for (int j = 0; j < 12; j++) grp[0][j] = j;
      for (int q = 0; q < gs; q++) for (int g = 0; g < ng; g++) { int h[12]; for (int j = 0; j < 12; j++) h[j] = gens[g][grp[q][j]];
        int in2 = 0; for (int r = 0; r < gs; r++) if (!memcmp(grp[r], h, sizeof h)) { in2 = 1; break; } if (!in2) memcpy(grp[gs++], h, sizeof h); } }
    if (gs != na) { printf("FATAL generators\n"); return 1; } free(grp); }
  printf("PAut(M%d): %d elements, %d generators\n", g_a, npaut[g_a], ng);
  // orbits of PAut(M_a) on each L_x (BFS from smallest unvisited index)
  long long totreps = 0;
  for (int k = 0; k < nxs; k++) { int x = xs[k]; List *L = &LS[x]; L->orb = malloc(L->n * sizeof(int)); for (long long i = 0; i < L->n; i++) L->orb[i] = -1;
    long long *queue = malloc(L->n * sizeof(long long)); L->norb = 0; L->orbrep = malloc(L->n * sizeof(int));
    for (long long i = 0; i < L->n; i++) if (L->orb[i] < 0) { long long qh = 0, qt = 0; queue[qt++] = i; L->orb[i] = L->norb; L->orbrep[L->norb] = i;
      while (qh < qt) { long long cur = queue[qh++];
        for (int g = 0; g < ng; g++) { int p[12]; for (int j = 0; j < 12; j++) p[j] = gens[g][(int)L->perm[cur][j]];
          Bits X = {{0}}; for (int q = 0; q < nS6[x]; q++) setbit(&X, RANK6[mapmask(p, S6[x][q])]);
          long long id = lookup(L, &X); if (id < 0) { printf("FATAL orbit image not in list\n"); return 1; }
          if (L->orb[id] < 0) { L->orb[id] = L->norb; queue[qt++] = id; } } }
      L->norb++; }
    free(queue); totreps += L->norb; }
  // inversion map on L_a
  { List *L = &LS[g_a]; invorb[g_a] = malloc(L->n * sizeof(int));
    for (long long i = 0; i < L->n; i++) { int p[12], pi[12]; for (int j = 0; j < 12; j++) p[j] = L->perm[i][j]; for (int j = 0; j < 12; j++) pi[p[j]] = j;
      Bits X = {{0}}; for (int q = 0; q < nS6[g_a]; q++) setbit(&X, RANK6[mapmask(pi, S6[g_a][q])]);
      long long id = lookup(L, &X); if (id < 0) { printf("FATAL inverse not in list\n"); return 1; } invorb[g_a][i] = L->orb[id]; } }
  printf("orbit reps per class:"); for (int k = 0; k < nxs; k++) printf(" M%d:%d", xs[k], LS[xs[k]].norb); printf("  total=%lld (%.1fs)\n", totreps, now() - T0); fflush(stdout);
  // minor tables
  if (g_mode) { nmj = 0;
    for (int k = 0; k < nxs; k++) { List *L = &LS[xs[k]]; L->m = malloc(L->n * 924);
      for (long long lo = 0; lo < L->n; lo += 20000) { mjobs[nmj].x = xs[k]; mjobs[nmj].lo = lo; mjobs[nmj].hi = lo + 20000 < L->n ? lo + 20000 : L->n; nmj++; } }
    atomic_store(&next_item, 0); for (int t = 0; t < g_nth; t++) pthread_create(&th[t], 0, th_minors, 0); for (int t = 0; t < g_nth; t++) pthread_join(th[t], 0);
    printf("minor tables done (%.1fs)\n", now() - T0); fflush(stdout); }
  // items: orbit reps
  nitems = 0; items = malloc(totreps * sizeof(Item));
  for (int k = 0; k < nxs; k++) { List *L = &LS[xs[k]]; for (int o = 0; o < L->norb; o++) { items[nitems].bi = k; items[nitems].s = L->orbrep[o]; nitems++; } }
  // shuffle items for load balance (deterministic)
  srandom(12345); for (long long i = nitems - 1; i > 0; i--) { long long j = random() % (i + 1); Item t = items[i]; items[i] = items[j]; items[j] = t; }
  atomic_store(&next_item, 0); double T1 = now();
  for (int t = 0; t < g_nth; t++) pthread_create(&th[t], 0, th_solve, 0); for (int t = 0; t < g_nth; t++) pthread_join(th[t], 0);
  long long all = 0, allsw = 0; for (int i = 0; i < nxs; i++) for (int j = i; j < nxs; j++) { all += cellcnt[i][j]; allsw += cellcnt_search[i][j]; }
  printf("u=%d a=M%d: triples(no inversion reduction)=%lld  triples(search-style reduction)=%lld\n", g_u, g_a, all, allsw);
  if (g_mode) printf("u=%d SOLVED %lld triples (search-style set), solutions=%lld, dead=%lld, avg_nodes=%.1f, leaves=%lld, solve_time=%.1fs, total=%.1fs\n", g_u, tot_solved, tot_sols, tot_dead, tot_solved ? (double)tot_nodes / tot_solved : 0, tot_leaves, now() - T1, now() - T0);
  sprintf(fn, "logs/row%02d_cells.txt", g_u); FILE *cf = fopen(fn, "w");
  for (int i = 0; i < nxs; i++) for (int j = i; j < nxs; j++) fprintf(cf, "u=%d v=%d w=%d (M%d,M%d,M%d) triples_noinv=%lld triples_reduced=%lld\n", g_u, g_u + i, g_u + j, g_a, xs[i], xs[j], cellcnt[i][j], cellcnt_search[i][j]);
  fclose(cf); fclose(solf);
  return 0;
}
