// Auditor's independent count of normalized systematic generator matrices
// G = [I6 | P] of [12,6,>=6]_5 codes with P row0 = (0,1,1,1,1,1),
// P[i][0] = 1 (i=1..5), rows 1..5 strictly increasing (base-5 integer of cols 1..5).
// Expected (if their classification is right): |N|/120 = 882213120/120 = 7351776.
// No symmetry reduction beyond row ordering; checks EVERY nonzero codeword (full span).
#include <stdio.h>
#include <stdint.h>
#include <string.h>
typedef struct { uint8_t v[6]; int wi; } CW;   // P-part, info weight
static int rows[6][6];
static CW span[7][15625]; static int nspan[7];
static long long count = 0, nodes = 0;
static int ok_with(int lvl, const int *x) {
  // check all c + a*x, c in span[lvl] (span of rows 0..lvl-1), a=1..4
  for (int a = 1; a < 5; a++) {
    for (int k = 0; k < nspan[lvl]; k++) {
      CW *c = &span[lvl][k];
      int w = c->wi + 1;
      for (int j = 0; j < 6; j++) if ((c->v[j] + a * x[j]) % 5) w++;
      if (w < 6) return 0;
    }
  }
  return 1;
}
static void build(int lvl) { // span[lvl+1] from span[lvl] and rows[lvl]
  int n = 0;
  for (int a = 0; a < 5; a++)
    for (int k = 0; k < nspan[lvl]; k++) {
      CW *c = &span[lvl][k]; CW *d = &span[lvl + 1][n++];
      d->wi = c->wi + (a != 0);
      for (int j = 0; j < 6; j++) d->v[j] = (c->v[j] + a * rows[lvl][j]) % 5;
    }
  nspan[lvl + 1] = n;
}
// candidate pruning is monotone: if x fails against span[lvl] it fails against span[lvl+1]
static int cand[7][3125]; static int ncand[7];
static void dfs(int lvl) {
  nodes++;
  if (lvl == 6) { count++; return; }
  // filter candidates against current span (all codewords c + a x)
  int good[3125], ng = 0;
  for (int i = 0; i < ncand[lvl]; i++) {
    int code = cand[lvl][i]; int x[6]; x[0] = 1; int t = code;
    for (int j = 5; j >= 1; j--) { x[j] = t % 5; t /= 5; }
    if (ok_with(lvl, x)) good[ng++] = code;
  }
  for (int i = 0; i < ng; i++) {
    int code = good[i]; int x[6]; x[0] = 1; int t = code;
    for (int j = 5; j >= 1; j--) { x[j] = t % 5; t /= 5; }
    memcpy(rows[lvl], x, sizeof x);
    build(lvl);
    ncand[lvl + 1] = 0;
    for (int k = i + 1; k < ng; k++) cand[lvl + 1][ncand[lvl + 1]++] = good[k];
    dfs(lvl + 1);
  }
}
#include <stdlib.h>
int main(int argc, char **argv) {
  nspan[0] = 1; memset(&span[0][0], 0, sizeof(CW));
  int r0[6] = {0, 1, 1, 1, 1, 1};
  if (!ok_with(0, r0)) { printf("row0 fails\n"); return 1; }
  memcpy(rows[0], r0, sizeof r0); build(0);
  if (argc > 1) { // fix row 1 to code argv[1]; rows 2..5 strictly increasing, any relation to row 1
    int code = atoi(argv[1]); int x[6]; x[0] = 1; int t = code;
    for (int j = 5; j >= 1; j--) { x[j] = t % 5; t /= 5; }
    if (!ok_with(1, x)) { printf("row1 %d invalid\n", code); return 0; }
    memcpy(rows[1], x, sizeof x); build(1);
    ncand[2] = 0; for (int i = 0; i < 3125; i++) if (i != code) cand[2][ncand[2]++] = i;
    dfs(2);
    printf("row1=%d solutions(rows2..5 increasing)=%lld\n", code, count); return 0;
  }
  ncand[1]=3125; for(int i=0;i<3125;i++) cand[1][i]=i;
  dfs(1);
  printf("nodes=%lld count_rows_increasing=%lld  x120=%lld\n", nodes, count, count * 120);
  return 0;
}
