/* Second, independent check of Proposition 4.2 (C99, exact arithmetic mod 7).
 *
 * Input: ../logs/t5.txt, the multiplication tensor of K_+ = F_{7^5} in a normal basis
 * (125 integers, index i*25 + j*5 + k = coefficient of e_k in e_i e_j), written by verify.py.
 * Unlike verify.py this program uses all 125 equations, and it does its own gluing test.
 *
 *   cc -O2 -std=c99 -o scan scan.c && ./scan < ../logs/t5.txt
 */
#include <stdio.h>
#include <string.h>

static const int INV[7] = {0, 1, 4, 5, 2, 3, 6};
static int T[125];
static int orb[600][5], no = 0;
static int cols[600][5][125];

static int normalize(const int *v, int *o) {
    int l = 0;
    for (int i = 0; i < 5; i++) if (v[i]) { l = v[i]; break; }
    if (!l) return 0;
    for (int i = 0; i < 5; i++) o[i] = v[i] * INV[l] % 7;
    return l;
}
static int code(const int *v) { int c = 0; for (int i = 4; i >= 0; i--) c = c * 7 + v[i]; return c; }

/* Solve sum_c x_c A[c] = T. Returns nullity, or -1 if inconsistent. */
static int solve(int k, int (*A)[125], int *x) {
    static int M[125][12];
    for (int r = 0; r < 125; r++) { for (int c = 0; c < k; c++) M[r][c] = A[c][r]; M[r][k] = T[r]; }
    int piv[12], rk = 0;
    for (int c = 0; c < k; c++) {
        int p = -1;
        for (int r = rk; r < 125; r++) if (M[r][c]) { p = r; break; }
        if (p < 0) continue;
        if (p != rk) for (int t = 0; t <= k; t++) { int s = M[p][t]; M[p][t] = M[rk][t]; M[rk][t] = s; }
        int iv = INV[M[rk][c]];
        for (int t = 0; t <= k; t++) M[rk][t] = M[rk][t] * iv % 7;
        for (int r = 0; r < 125; r++) if (r != rk && M[r][c]) {
            int f = M[r][c];
            for (int t = 0; t <= k; t++) M[r][t] = ((M[r][t] - f * M[rk][t]) % 7 + 7) % 7;
        }
        piv[rk++] = c;
    }
    for (int r = rk; r < 125; r++) if (M[r][k]) return -1;
    for (int c = 0; c < k; c++) x[c] = 0;
    for (int i = 0; i < rk; i++) x[piv[i]] = M[i][k];
    return k - rk;
}

/* Canonical form of {m * S^s w : s, m in the given scalar set}, as an integer code. */
static int wclass(const int *w, const int *scal, int ns) {
    int best = 1 << 30;
    for (int s = 0; s < 5; s++) for (int t = 0; t < ns; t++) {
        int v[5];
        for (int j = 0; j < 5; j++) v[j] = scal[t] * w[(j - s + 5) % 5] % 7;
        int c = code(v);
        if (c < best) best = c;
    }
    return best;
}

int main(void) {
    for (int i = 0; i < 125; i++) if (scanf("%d", &T[i]) != 1) { fprintf(stderr, "bad input\n"); return 1; }
    static char seen[16807];
    memset(seen, 0, sizeof seen);
    int fixed = 0;
    for (int m = 1; m < 16807; m++) {
        int v[5], t = m, a[5];
        for (int i = 0; i < 5; i++) { v[i] = t % 7; t /= 7; }
        normalize(v, a);
        if (code(a) != m || seen[m]) continue;
        int cur[5], codes[5];
        memcpy(cur, a, sizeof cur);
        for (int s = 0; s < 5; s++) {
            int nn[5], nx[5];
            normalize(cur, nn);
            codes[s] = code(nn);
            seen[codes[s]] = 1;
            for (int j = 0; j < 5; j++) nx[j] = cur[(j + 4) % 5];
            memcpy(cur, nx, sizeof cur);
        }
        int is_free = 1;
        for (int s = 1; s < 5; s++) if (codes[s] == codes[0]) is_free = 0;
        if (!is_free) { fixed++; continue; }
        memcpy(orb[no++], a, sizeof a);
    }
    printf("free orbits = %d, fixed points = %d\n", no, fixed);
    for (int o = 0; o < no; o++) for (int m = 0; m < 5; m++) {
        memset(cols[o][m], 0, sizeof cols[o][m]);
        for (int s = 0; s < 5; s++) {
            int k = (m + s) % 5;
            for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) {
                int ai = orb[o][(i - s + 5) % 5], aj = orb[o][(j - s + 5) % 5];
                cols[o][m][i * 25 + j * 5 + k] = (cols[o][m][i * 25 + j * 5 + k] + ai * aj) % 7;
            }
        }
    }
    static int A[12][125];
    int x[12];
    int single = 0;
    for (int o = 0; o < no; o++) {
        for (int m = 0; m < 5; m++) memcpy(A[m], cols[o][m], sizeof A[m]);
        for (int r = 0; r < 125; r++) A[5][r] = 1;
        if (solve(6, A, x) >= 0) single++;
    }
    printf("one-orbit decompositions = %d\n", single);
    static int W1[200][5], W2[200][5];
    int ns = 0, nonunique = 0, c0 = 0;
    long pairs = 0;
    for (int o1 = 0; o1 < no; o1++) for (int o2 = o1 + 1; o2 < no; o2++) {
        pairs++;
        for (int m = 0; m < 5; m++) { memcpy(A[m], cols[o1][m], sizeof A[m]); memcpy(A[5 + m], cols[o2][m], sizeof A[m]); }
        for (int r = 0; r < 125; r++) A[10][r] = 1;
        int nul = solve(11, A, x);
        if (nul < 0) continue;
        if (nul > 0) nonunique++;
        if (x[10] == 0) c0++;
        if (ns < 200) { memcpy(W1[ns], x, 5 * sizeof(int)); memcpy(W2[ns], x + 5, 5 * sizeof(int)); }
        ns++;
    }
    printf("orbit pairs = %ld, two-orbit decompositions = %d (c = 0: %d), non-unique = %d\n", pairs, ns, c0, nonunique);
    const int SQ[3] = {1, 2, 4}, NSQ[3] = {3, 5, 6};
    int glue = 0, ctrl = 0;
    for (int a = 0; a < ns; a++) for (int b = 0; b < ns; b++) {
        int p1 = wclass(W1[b], SQ, 3), p2 = wclass(W2[b], SQ, 3);
        int n1 = wclass(W1[a], NSQ, 3), n2 = wclass(W2[a], NSQ, 3);
        int s1 = wclass(W1[a], SQ, 3), s2 = wclass(W2[a], SQ, 3);
        if ((n1 == p1 && n2 == p2) || (n1 == p2 && n2 == p1)) glue++;
        if ((s1 == p1 && s2 == p2) || (s1 == p2 && s2 == p1)) ctrl++;
    }
    printf("non-square-twist gluings = %d (square-twist control matches = %d)\n", glue, ctrl);
    int ok = (no == 560 && fixed == 1 && single == 0 && ns == 72 && nonunique == 0 && glue == 0 && ctrl > 0);
    printf(ok ? "ALL CHECKS PASSED\n" : "FAILED\n");
    return ok ? 0 : 1;
}
