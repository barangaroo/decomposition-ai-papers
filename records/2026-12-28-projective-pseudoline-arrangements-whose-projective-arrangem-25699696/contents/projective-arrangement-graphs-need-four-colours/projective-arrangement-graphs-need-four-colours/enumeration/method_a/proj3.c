/* Exhaustive 3-colourability check of projective arrangement graphs.
   Enumerates commutation classes of reduced words of w0 on m wires (lex-min normal form);
   each gives a projective arrangement of n=m+1 pseudolines (line m = line at infinity).
   Usage: proj3 m K id [prefixdepth]  -- worker id of K handles prefixes with index%K==id.
   Output: counts; any non-3-colourable word is printed in full. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 13
#define MAXV (MAXN*(MAXN-1)/2)
static int m, n, total, K, ID, PD, TRI, seen1 = 0;
static int pos[MAXN], word[MAXV], wl = 0;
static int seq[MAXN][MAXN], sl[MAXN];
static long long nclasses = 0, nbad = 0, prefixidx = 0;
static int vid[MAXN][MAXN], NV;
static int adj[MAXV][4], deg[MAXV];
static int col[MAXV], order[MAXV];

static void addedge(int u, int w) {
  for (int t = 0; t < deg[u]; t++) if (adj[u][t] == w) return;
  adj[u][deg[u]++] = w; adj[w][deg[w]++] = u;
}
static int bt(int k) {
  if (k == NV) return 1;
  int v = order[k], used = 0;
  for (int t = 0; t < deg[v]; t++) { int c = col[adj[v][t]]; if (c >= 0) used |= 1 << c; }
  for (int c = 0; c < 3; c++) if (!(used >> c & 1)) {
    col[v] = c; if (bt(k + 1)) return 1;
  }
  col[v] = -1; return 0;
}
static int check_colouring(void) {
  for (int v = 0; v < NV; v++) { if (col[v] < 0 || col[v] > 2) return 0;
    for (int t = 0; t < deg[v]; t++) if (col[adj[v][t]] == col[v]) return 0; }
  return 1;
}
static void leaf(void) {
  nclasses++;
  /* local sequences: line i<m: [m, crossings...]; line m: 0..m-1 */
  for (int v = 0; v < NV; v++) { deg[v] = 0; col[v] = -1; }
  for (int l = 0; l < n; l++) {
    int k = sl[l];
    for (int t = 0; t < k; t++) {
      int a = seq[l][t], b = seq[l][(t + 1) % k];
      addedge(vid[l][a], vid[l][b]);
    }
  }
  /* BFS order from vertex 0 */
  int seen[MAXV] = {0}, h = 0, q = 0;
  order[q++] = 0; seen[0] = 1;
  while (h < q) { int v = order[h++];
    for (int t = 0; t < deg[v]; t++) { int w = adj[v][t]; if (!seen[w]) { seen[w] = 1; order[q++] = w; } } }
  if (q != NV) { fprintf(stderr, "disconnected?\n"); exit(2); }
  col[order[0]] = 0; /* wlog */
  int ok = bt(1);
  if (ok) { if (!check_colouring()) { fprintf(stderr, "BAD COLOURING\n"); exit(3); } }
  else {
    nbad++;
    printf("NON3COL");
    for (int i = 0; i < wl; i++) printf(" %d", word[i]);
    printf("\n"); fflush(stdout);
  }
}
static void rec(void) {
  if (wl == PD) { long long my = prefixidx++; if (my % K != ID) return; }
  if (wl == total) { leaf(); return; }
  for (int r = 1; r < m; r++) {
    if (pos[r - 1] < pos[r]) {
      int ok = 1;
      for (int i = wl - 1; i >= 0; i--) { int s = word[i];
        if (abs(s - r) <= 1) break; if (s > r) { ok = 0; break; } }
      if (!ok) continue;
      if (TRI && r == 2 && !seen1) continue; /* cell (L,w0,w1) at left must be a triangle */
      int s1 = seen1; if (r == 1) seen1 = 1;
      int a = pos[r - 1], b = pos[r];
      word[wl++] = r; pos[r - 1] = b; pos[r] = a;
      seq[a][sl[a]++] = b; seq[b][sl[b]++] = a;
      rec();
      sl[a]--; sl[b]--;
      pos[r - 1] = a; pos[r] = b; wl--; seen1 = s1;
    }
  }
}
int main(int argc, char **argv) {
  m = atoi(argv[1]); K = argc > 2 ? atoi(argv[2]) : 1; ID = argc > 3 ? atoi(argv[3]) : 0;
  PD = argc > 4 ? atoi(argv[4]) : 0;
  TRI = argc > 5 ? atoi(argv[5]) : 0;
  n = m + 1; total = m * (m - 1) / 2;
  if (K == 1) PD = -1;
  NV = 0;
  for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) { vid[i][j] = vid[j][i] = NV++; }
  for (int i = 0; i < m; i++) { pos[i] = i; sl[i] = 1; seq[i][0] = m; }
  sl[m] = m; for (int i = 0; i < m; i++) seq[m][i] = i;
  rec();
  printf("tri=%d m=%d n=%d K=%d id=%d classes=%lld non3col=%lld\n", TRI, m, n, K, ID, nclasses, nbad);
  return 0;
}
