// Auditor's random MI-triple sampler + independent solver.
// Usage: triples G31.txt seed ntriples [a b c]   (a,b,c = class ids, or random if omitted)
// For each sample: C1 = M_a; C2 = sigma(M_b); C3 = tau(M_c) with sigma, tau random permutations
// (randomized DFS) such that the three codes are pairwise mutually intersecting
// (no weight-6 support of one equals the complement of a weight-6 support of another).
// Then counts scalings d in (F5^*)^12/F5^* making C3*diag(d) a valid third mode (solver.h).
// Also counts sampled triples that fail MI (should not be produced) as a sanity check.
#include <stdio.h>
#include <stdlib.h>
#include "solver.h"
static int G[31][6][12];
static int S6[31][200], nS6[31];
static unsigned rng = 1; static unsigned rnd(void) { rng = rng * 1103515245u + 12345u; return (rng >> 8); }
static void s6(int c) {
  nS6[c] = 0; int seen[4096] = {0};
  for (int m = 1; m < 15625; m++) {
    int x[6], t = m; for (int i = 0; i < 6; i++) { x[i] = t % 5; t /= 5; }
    int mask = 0, w = 0;
    for (int j = 0; j < 12; j++) { int s = 0; for (int i = 0; i < 6; i++) s += x[i] * G[c][i][j]; if (s % 5) { mask |= 1 << j; w++; } }
    if (w == 6 && !seen[mask]) { seen[mask] = 1; S6[c][nS6[c]++] = mask; }
  }
}
static int forbid[4096]; // masks forbidden as images (complements of S6 of the fixed codes)
static int perm[12], used[12]; static int bmask_by_max[12][200], nb[12]; static long long budget;
static int pmask(int m) { int r = 0; for (int j = 0; j < 12; j++) if (m >> j & 1) r |= 1 << perm[j]; return r; }
static int dfs(int i) {
  if (--budget < 0) return 0;
  if (i == 12) return 1;
  int vals[12], nv = 0; for (int v = 0; v < 12; v++) if (!used[v]) vals[nv++] = v;
  for (int k = nv - 1; k > 0; k--) { int r = rnd() % (k + 1); int t = vals[k]; vals[k] = vals[r]; vals[r] = t; }
  for (int k = 0; k < nv; k++) {
    perm[i] = vals[k]; used[vals[k]] = 1; int ok = 1;
    for (int q = 0; q < nb[i]; q++) if (forbid[pmask(bmask_by_max[i][q])]) { ok = 0; break; }
    if (ok && dfs(i + 1)) return 1;
    used[vals[k]] = 0;
  }
  return 0;
}
static int random_mi_perm(int c, int *out) {
  for (int j = 0; j < 12; j++) nb[j] = 0;
  for (int q = 0; q < nS6[c]; q++) { int m = S6[c][q], mx = 31 - __builtin_clz(m); bmask_by_max[mx][nb[mx]++] = m; }
  for (int tries = 0; tries < 50; tries++) {
    for (int j = 0; j < 12; j++) used[j] = 0;
    budget = 200000;
    if (dfs(0)) { for (int j = 0; j < 12; j++) out[j] = perm[j]; return 1; }
  }
  return 0;
}
static Solver S;
int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "r");
  for (int c = 0; c < 31; c++) for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) fscanf(f, "%d", &G[c][i][j]);
  for (int c = 0; c < 31; c++) s6(c);
  rng = atoi(argv[2]); int N = atoi(argv[3]);
  long long xmis = 0; long long tot_sol = 0, tot_nodes = 0, fails = 0, done = 0, mi_viol = 0;
  for (int it = 0; it < N; it++) {
    int a, b, c;
    if (argc > 6) { a = atoi(argv[4]); b = atoi(argv[5]); c = atoi(argv[6]); }
    else { a = rnd() % 31; b = rnd() % 31; c = rnd() % 31; }
    int sig[12], tau[12];
    memset(forbid, 0, sizeof forbid);
    for (int q = 0; q < nS6[a]; q++) forbid[4095 ^ S6[a][q]] = 1;
    if (!random_mi_perm(b, sig)) { fails++; continue; }
    for (int q = 0; q < nS6[b]; q++) { int m = 0; for (int j = 0; j < 12; j++) if (S6[b][q] >> j & 1) m |= 1 << sig[j]; forbid[4095 ^ m] = 1; }
    if (!random_mi_perm(c, tau)) { fails++; continue; }
    int G1[MAXN][MAXR] = {{0}}, G2[MAXN][MAXR] = {{0}}, G3[MAXN][MAXR] = {{0}};
    for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) { G1[i][j] = G[a][i][j]; G2[i][sig[j]] = G[b][i][j]; G3[i][tau[j]] = G[c][i][j]; }
    solver_setup(&S, 6, 12, G1, G2, G3); S.stop_after = 0; S.fast = 0;
    // sanity: weight-6 words of C3 must give nonzero det (MI); count violations
    int dd[MAXR]; for (int j = 0; j < 12; j++) dd[j] = 1;
    for (int q = 0; q < S.ncw; q++) { int w = 0; for (int j = 0; j < 12; j++) w += S.cw[q][j] != 0; if (w == 6 && !check_word(&S, S.cw[q], dd)) mi_viol++; }
    long long sol = solver_run(&S);
    if (getenv("XCHECK")) { long long n0 = S.nodes; solver_fast_setup(&S); long long sol2 = solver_run(&S); if (sol2 != sol || S.nodes != n0) xmis++; S.fast = 0; }
    tot_sol += sol; tot_nodes += S.nodes; done++;
    if (sol) { printf("SOLUTION a=%d b=%d c=%d sol=%lld\n", a, b, c, sol); fflush(stdout); }
  }
  printf("xcheck_mismatch=%lld ", xmis); printf("seed=%s done=%lld gen_fail=%lld mi_violations=%lld total_solutions=%lld avg_nodes=%.1f\n", argv[2], done, fails, mi_viol, tot_sol, done ? (double)tot_nodes / done : 0.0);
  return 0;
}
