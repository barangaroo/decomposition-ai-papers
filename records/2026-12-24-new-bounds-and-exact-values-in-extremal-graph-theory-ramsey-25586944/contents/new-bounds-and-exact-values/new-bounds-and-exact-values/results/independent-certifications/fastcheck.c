/* fastcheck.c -- the speed-critical half of the fresh checker of this package (driven by check.py).
 * Written from scratch for this package; shares no code with cake_lpr, lrat-trim, drat-trim or
 * with any search/encoder program used to produce the results.
 *
 * Mode 1:  fastcheck lrat FORMULA.cnf PROOF.lrat      ("-" for PROOF reads stdin)
 *   Small LRAT (RUP-only) proof checker.
 * Prints  "s VERIFIED UNSAT" and exits 0 iff the proof derives the empty clause and every
 * added clause is a reverse-unit-propagation consequence of the hinted clauses.
 *
 * Proof lines (text LRAT):   id l1 .. lk 0 h1 .. hm 0     (add clause, hints = clause ids)
 *                            id d c1 .. cr 0              (delete clauses)
 * Negative hints (RAT steps) are rejected: CaDiCaL emits pure RUP LRAT for these formulas.
 * Rules enforced: a hint must name a live clause; a hint clause must have no true literal and at
 * most one unassigned literal under the current partial assignment (which is then propagated);
 * the hint chain must end in a falsified clause; a new id must not overwrite a live clause.
 *
 * Mode 2:  fastcheck heil n T [stopfirst]
 *   Exhaustive search for n points of the n x n grid {0..n-1}^2 such that every triple has
 *   |det| = twice the triangle area >= T.  Prints the number of such point sets (or the first
 *   one with stopfirst).  "0 sets" for T = a+1 proves A248866(n) <= a.
 *   Points are chosen row by row (a row holds at most 2 points, since 3 collinear points give
 *   det 0 < T).  A cell stays "available" only if it forms |det| >= T with every chosen pair.
 *   Pruning (both valid upper bounds on how many more points can be placed): sum over the
 *   remaining rows of min(2, available cells in the row), and the same over columns with the
 *   column's remaining capacity 2 - (points already in it).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static void die(const char *m, long long a) { printf("s FAILED: %s (%lld)\n", m, a); exit(1); }

/* ---- buffered reader ---- */
typedef struct { FILE *f; unsigned char buf[1 << 20]; size_t n, i; int eof; } R;
static R *ropen(const char *p) {
  R *r = calloc(1, sizeof(R));
  r->f = strcmp(p, "-") ? fopen(p, "rb") : stdin;
  if (!r->f) die("cannot open file", 0);
  return r;
}
static inline int rget(R *r) {
  if (r->i == r->n) { if (r->eof) return EOF; r->n = fread(r->buf, 1, sizeof r->buf, r->f); r->i = 0;
    if (r->n == 0) { r->eof = 1; return EOF; } }
  return r->buf[r->i++];
}
static void skipline(R *r) { int c; while ((c = rget(r)) != EOF && c != '\n'); }
/* read next token: returns 1 for integer (stored in *v), 2 for 'd', 0 for EOF; skips 'c' comment lines */
static int rtok(R *r, long long *v) {
  int c;
  for (;;) {
    c = rget(r);
    if (c == EOF) return 0;
    if (c == ' ' || c == '\n' || c == '\r' || c == '\t') continue;
    if (c == 'c') { skipline(r); continue; }
    break;
  }
  if (c == 'd') return 2;
  int neg = 0; if (c == '-') { neg = 1; c = rget(r); }
  if (c < '0' || c > '9') die("bad character in input", c);
  long long x = 0;
  while (c >= '0' && c <= '9') { x = x * 10 + (c - '0'); c = rget(r); }
  *v = neg ? -x : x;
  return 1;
}

static int **cls; static long long ncap;
static int nvars;
static signed char *val;   /* val[v] in {-1,0,1} */
static int *trail; static int tn;

static void ensure(long long id) {
  if (id < ncap) return;
  long long nc = ncap ? ncap : 1024; while (nc <= id) nc *= 2;
  cls = realloc(cls, nc * sizeof(int *)); memset(cls + ncap, 0, (nc - ncap) * sizeof(int *)); ncap = nc;
}
static inline int litval(int l) { int v = l > 0 ? l : -l; signed char s = val[v]; return l > 0 ? s : -s; }
static inline void setlit(int l) { int v = l > 0 ? l : -l; val[v] = l > 0 ? 1 : -1; trail[tn++] = v; }
static void undo(void) { while (tn) val[trail[--tn]] = 0; }

static int heil_main(int n, int T, int stopfirst);
int main(int argc, char **argv) {
  if (argc >= 4 && !strcmp(argv[1], "heil")) return heil_main(atoi(argv[2]), atoi(argv[3]), argc > 4);
  if (argc != 4 || strcmp(argv[1], "lrat")) { fprintf(stderr, "usage: fastcheck lrat F.cnf P.lrat | fastcheck heil n T [stopfirst]\n"); return 2; }
  argv++;
  R *f = ropen(argv[1]);
  /* header */
  int c; long long ncl = 0;
  for (;;) { c = rget(f); if (c == EOF) die("no header", 0);
    if (c == 'c') { skipline(f); continue; } if (c == 'p') break; if (c==' '||c=='\n') continue; die("bad header", c); }
  { char kw[8]; int k = 0; while ((c = rget(f)) == ' '); while (c != ' ' && k < 7) { kw[k++] = c; c = rget(f); } kw[k] = 0;
    if (strcmp(kw, "cnf")) die("not cnf", 0); }
  long long t; if (rtok(f, &t) != 1) die("header", 0); nvars = (int)t;
  if (rtok(f, &ncl) != 1) die("header", 1);
  val = calloc(nvars + 1, 1); trail = malloc((nvars + 1) * sizeof(int));
  ensure(ncl + 1);
  int *tmp = malloc(sizeof(int) * (nvars + 2)); int tl = 0;
  long long id = 0;
  for (;;) {
    int k = rtok(f, &t);
    if (k == 0) break;
    if (k != 1) die("bad cnf token", 0);
    if (t == 0) { id++; ensure(id); int *p = malloc(sizeof(int) * (tl + 1)); memcpy(p, tmp, sizeof(int) * tl); p[tl] = 0; cls[id] = p; tl = 0; }
    else { if (t > nvars || -t > nvars) die("literal out of range", t); tmp[tl++] = (int)t; }
  }
  if (tl) die("unterminated clause", 0);
  if (id != ncl) die("clause count mismatch with header", id);
  fprintf(stderr, "c formula: %d vars, %lld clauses\n", nvars, ncl);

  R *p = ropen(argv[2]);
  long long added = 0, deleted = 0, last = ncl; int done = 0;
  int *lem = malloc(sizeof(int) * (nvars + 2));
  while (!done) {
    long long lid;
    int k = rtok(p, &lid);
    if (k == 0) break;
    if (k != 1 || lid <= 0) die("bad proof line id", lid);
    k = rtok(p, &t);
    if (k == 2) { /* deletion */
      for (;;) { if (rtok(p, &t) != 1) die("bad deletion", lid); if (t == 0) break;
        if (t < 0 || t >= ncap || !cls[t]) die("deleting non-live clause", t);
        free(cls[t]); cls[t] = NULL; deleted++; }
      continue;
    }
    if (k != 1) die("bad add line", lid);
    if (lid <= last) die("non-increasing clause id", lid);
    /* read lemma literals */
    int ln = 0, taut = 0;
    while (t != 0) { if (t > nvars || -t > nvars) die("lemma literal out of range", t); lem[ln++] = (int)t; if (rtok(p, &t) != 1) die("eof in lemma", lid); }
    /* falsify lemma */
    for (int i = 0; i < ln; i++) { int l = lem[i]; int s = litval(l);
      if (s == 1) taut = 1; else if (s == 0) setlit(-l); }
    int conflict = taut;
    for (;;) {
      if (rtok(p, &t) != 1) die("eof in hints", lid);
      if (t == 0) break;
      if (conflict) continue;           /* hints after the conflict are ignored */
      if (t < 0) die("RAT hint not supported", lid);
      if (t >= ncap || !cls[t]) die("hint is not a live clause", t);
      int *q = cls[t]; int un = 0, ul = 0;
      for (; *q; q++) { int s = litval(*q); if (s == 1) die("hint clause satisfied", t); if (s == 0) { un++; ul = *q; } }
      if (un == 0) conflict = 1;
      else if (un == 1) setlit(ul);
      else die("hint clause not unit", t);
    }
    undo();
    if (!conflict) die("RUP check failed for lemma", lid);
    ensure(lid);
    int *nc = malloc(sizeof(int) * (ln + 1)); memcpy(nc, lem, sizeof(int) * ln); nc[ln] = 0; cls[lid] = nc;
    last = lid; added++;
    if (ln == 0) done = 1;
  }
  fprintf(stderr, "c added %lld, deleted %lld\n", added, deleted);
  if (!done) die("empty clause not derived", added);
  printf("s VERIFIED UNSAT\n");
  return 0;
}

/* ---------------- mode 2: discrete Heilbronn exhaustive search ---------------- */
#define HW 4                       /* 256 bits >= n*n for n <= 16 */
typedef struct { uint64_t w[HW]; } BS;
static int hn, hT, hN, hstop; static BS *hbad; static BS hrow[16], hcol[16];
static int hsel[40], hcolcnt[16]; static long long hsols, hnodes;
static inline int bs_and_pop(const BS *a, const BS *b) { int s = 0; for (int i = 0; i < HW; i++) s += __builtin_popcountll(a->w[i] & b->w[i]); return s; }
static inline int bs_get(const BS *a, int p) { return (a->w[p >> 6] >> (p & 63)) & 1; }
static inline void bs_andnot(BS *a, const BS *b) { for (int i = 0; i < HW; i++) a->w[i] &= ~b->w[i]; }
static void place(BS *av, int p, int k) {           /* p becomes point number k */
  av->w[p >> 6] &= ~(1ULL << (p & 63));
  for (int i = 0; i < k; i++) bs_andnot(av, &hbad[(size_t)p * hN + hsel[i]]);
  hsel[k] = p; hcolcnt[p % hn]++;
}
static int feasible(int r, int k, const BS *av) {
  int need = hn - k, s = 0;
  for (int q = r; q < hn; q++) { int c = bs_and_pop(av, &hrow[q]); s += c < 2 ? c : 2; }
  if (s < need) return 0;
  s = 0;
  for (int q = 0; q < hn; q++) { int c = bs_and_pop(av, &hcol[q]); int cap = 2 - hcolcnt[q]; s += c < cap ? c : cap; }
  return s >= need;
}
static void hrec(int r, int k, BS av) {
  hnodes++;
  if (k == hn) {
    hsols++;
    if (hstop || hsols <= 2) { printf("set:"); for (int i = 0; i < hn; i++) printf(" (%d,%d)", hsel[i] / hn, hsel[i] % hn); printf("\n"); }
    if (hstop) { printf("heil n=%d T=%d sets>=1 nodes=%lld\n", hn, hT, hnodes); exit(0); }
    return;
  }
  if (r == hn || !feasible(r, k, &av)) return;
  int cand[16], m = 0;
  for (int c = 0; c < hn; c++) if (bs_get(&av, r * hn + c)) cand[m++] = r * hn + c;
  BS nx = av; bs_andnot(&nx, &hrow[r]);
  hrec(r + 1, k, nx);                                       /* row r empty */
  for (int i = 0; i < m && k + 1 <= hn; i++) {
    BS a1 = av; place(&a1, cand[i], k);
    BS b1 = a1; bs_andnot(&b1, &hrow[r]); hrec(r + 1, k + 1, b1);   /* one point */
    for (int j = i + 1; j < m && k + 2 <= hn; j++) {
      if (!bs_get(&a1, cand[j])) continue;
      BS a2 = a1; place(&a2, cand[j], k + 1); bs_andnot(&a2, &hrow[r]);
      hrec(r + 1, k + 2, a2);                                      /* two points */
      hcolcnt[cand[j] % hn]--;
    }
    hcolcnt[cand[i] % hn]--;
  }
}
static int heil_main(int n, int T, int stopfirst) {
  if (n < 3 || n > 16) die("n out of range", n);
  hn = n; hT = T; hN = n * n; hstop = stopfirst;
  hbad = calloc((size_t)hN * hN, sizeof(BS));
  for (int a = 0; a < hN; a++) for (int b = 0; b < hN; b++) {
    if (a == b) continue;
    long ax = a / n, ay = a % n, bx = b / n, by = b % n;
    BS *m = &hbad[(size_t)a * hN + b];
    for (int c = 0; c < hN; c++) {
      long cx = c / n, cy = c % n, d = (bx - ax) * (cy - ay) - (by - ay) * (cx - ax);
      if (d < 0) d = -d;
      if (d < T) m->w[c >> 6] |= 1ULL << (c & 63);
    }
  }
  for (int r = 0; r < n; r++) for (int c = 0; c < n; c++) {
    int p = r * n + c; hrow[r].w[p >> 6] |= 1ULL << (p & 63); hcol[c].w[p >> 6] |= 1ULL << (p & 63); }
  BS av; memset(&av, 0, sizeof av);
  for (int p = 0; p < hN; p++) av.w[p >> 6] |= 1ULL << (p & 63);
  hrec(0, 0, av);
  printf("heil n=%d T=%d sets=%lld nodes=%lld\n", n, T, hsols, hnodes);
  return 0;
}
