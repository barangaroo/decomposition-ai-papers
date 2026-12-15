/* Exact zero-float C11 verifier for F_13^3 Radon projection exclusions
 * (paper Theorem 6: |E| = 26, Lemma 10; and Theorem 9: |E| = 39) in F_13[t].
 * Only comments were renumbered when this file was copied into the archive.
 *
 * Uses strictly integer arithmetic (no floating-point types or libm).
 * Compile: clang -O3 -std=c11 -Wall -Wextra -Werror verify_radon_f13.c -o verify_radon_f13
 */
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define P 13

static const int INV13[P] = {0, 1, 7, 9, 10, 8, 11, 2, 5, 3, 4, 6, 12};
static int POW[8][P];
static int BINOM[8][8];

typedef struct {
    int c[8];
    int vals[P];
    int max_val;
    int deg;
} Poly;

/* Centered polynomials summing to 26 (values in 0..12) */
static Poly q4_c[32];
static int n_q4 = 0;
static Poly q5_c[128];
static int n_q5 = 0;
static Poly q6_c6[512];   /* max_val <= 6 */
static int n_q6_6 = 0;
static Poly q6_c4[64];    /* max_val <= 4 */
static int n_q6_4 = 0;
static Poly q7_c4[512];   /* max_val <= 4 */
static int n_q7_4 = 0;

/* Uncentered shifted tables */
static Poly q4_u[512];
static int n_q4u = 0;
static Poly q5_u6[1024];  /* max_val <= 6 */
static int n_q5u6 = 0;
static Poly q5_u4[256];   /* max_val <= 4 */
static int n_q5u4 = 0;
static Poly q6_u4[512];   /* max_val <= 4 */
static int n_q6u4 = 0;

static void init_tables(void) {
    for (int t = 0; t < P; t++) {
        POW[0][t] = 1;
        for (int k = 1; k < 8; k++) {
            POW[k][t] = (POW[k - 1][t] * t) % P;
        }
    }
    for (int i = 0; i < 8; i++) {
        BINOM[i][0] = BINOM[i][i] = 1;
        for (int j = 1; j < i; j++) {
            BINOM[i][j] = (BINOM[i - 1][j - 1] + BINOM[i - 1][j]) % P;
        }
    }
}

static void shift_poly(const Poly *in, int sh, Poly *out) {
    memset(out->c, 0, sizeof(out->c));
    out->deg = in->deg;
    out->max_val = in->max_val;
    for (int k = 0; k <= in->deg; k++) {
        int ck = in->c[k];
        if (!ck) continue;
        for (int j = 0; j <= k; j++) {
            out->c[j] = (out->c[j] + ck * BINOM[k][j] * POW[k - j][sh]) % P;
        }
    }
    for (int t = 0; t < P; t++) {
        out->vals[t] = in->vals[(t + sh) % P];
    }
}

/* Exact PGL(2, 13) canonical bitmask representative of a subset of PG(1, 13) (bit 13 = infinity). */
static int pgl2_apply(int t, int p0, int p1, int p2) {
    if (t == p2) return 13;
    if (t == p0) return 0;
    if (t == p1) return 1;
    int num, den;
    if (p2 == 13) {
        num = (t - p0 + P) % P;
        den = (p1 - p0 + P) % P;
    } else if (p0 == 13) {
        num = (p1 - p2 + P) % P;
        den = (t - p2 + P) % P;
    } else if (p1 == 13) {
        num = (t - p0 + P) % P;
        den = (t - p2 + P) % P;
    } else if (t == 13) {
        num = (p1 - p2 + P) % P;
        den = (p1 - p0 + P) % P;
    } else {
        num = (((t - p0 + P) % P) * ((p1 - p2 + P) % P)) % P;
        den = (((t - p2 + P) % P) * ((p1 - p0 + P) % P)) % P;
    }
    return (num * INV13[den]) % P;
}

static int popcount14(int m) {
    int c = 0;
    for (int i = 0; i < 14; i++) c += (m >> i) & 1;
    return c;
}

static int pgl2_rep(int mask) {
    int pts[14], n = 0;
    for (int i = 0; i < 14; i++) {
        if ((mask >> i) & 1) pts[n++] = i;
    }
    int best = 1 << 20;
    for (int i = 0; i < n; i++)
    for (int j = 0; j < n; j++) {
        if (j == i) continue;
        for (int k = 0; k < n; k++) {
            if (k == i || k == j) continue;
            int m = 0;
            for (int r = 0; r < n; r++) {
                m |= 1 << pgl2_apply(pts[r], pts[i], pts[j], pts[k]);
            }
            assert(popcount14(m) == n);
            if (m < best) best = m;
        }
    }
    return best;
}

static void verify_orbit_cover(int k, int n_orbs, const int *orb_reps, int expected_total) {
    int covered = 0;
    for (int mask = 0; mask < (1 << 14); mask++) {
        if (popcount14(mask) != k) continue;
        int rep = pgl2_rep(mask);
        int found = 0;
        for (int oi = 0; oi < n_orbs; oi++) {
            if (orb_reps[oi] == rep) { found = 1; break; }
        }
        assert(found);
        covered++;
    }
    assert(covered == expected_total);
}

static void enum_sum26_polys(int *n_deg1, int *n_deg2, int *n_deg3) {
    *n_deg1 = 0;
    *n_deg2 = 0;
    *n_deg3 = 0;

    /* Degree 1: a*t + c0 (all nonconstant) */
    for (int a = 1; a < P; a++)
    for (int c0 = 0; c0 < P; c0++) {
        int s = 0;
        for (int t = 0; t < P; t++) s += (a * t + c0) % P;
        if (s == 26) (*n_deg1)++;
    }
    /* Degree 2 centered: a*t^2 + c0 (every quadratic translates to c1=0 since 2 != 0 mod 13) */
    for (int a = 1; a < P; a++)
    for (int c0 = 0; c0 < P; c0++) {
        int s = 0;
        for (int t = 0; t < P; t++) s += (a * POW[2][t] + c0) % P;
        if (s == 26) (*n_deg2)++;
    }
    /* Degree 3 centered: a*t^3 + c1*t + c0 */
    for (int a = 1; a < P; a++)
    for (int c1 = 0; c1 < P; c1++)
    for (int c0 = 0; c0 < P; c0++) {
        int s = 0;
        for (int t = 0; t < P; t++) s += (a * POW[3][t] + c1 * t + c0) % P;
        if (s == 26) (*n_deg3)++;
    }
    assert(*n_deg1 == 0 && *n_deg2 == 0 && *n_deg3 == 0);

    /* Degree 4 centered: a*t^4 + c2*t^2 + c1*t + c0 */
    for (int a = 1; a < P; a++)
    for (int c2 = 0; c2 < P; c2++)
    for (int c1 = 0; c1 < P; c1++) {
        int base[P], cnt[P] = {0}, s0 = 0;
        for (int t = 0; t < P; t++) {
            int v = (a * POW[4][t] + c2 * POW[2][t] + c1 * t) % P;
            base[t] = v; cnt[v]++; s0 += v;
        }
        int cur = s0;
        for (int c0 = 0; c0 < P; c0++) {
            if (c0 > 0) cur += P - P * cnt[P - c0];
            if (cur == 26) {
                assert(n_q4 < 32);
                Poly *q = &q4_c[n_q4++];
                memset(q->c, 0, sizeof(q->c));
                q->deg = 4; q->c[4] = a; q->c[2] = c2; q->c[1] = c1; q->c[0] = c0;
                int mv = 0;
                for (int t = 0; t < P; t++) {
                    int vv = base[t] + c0; if (vv >= P) vv -= P;
                    q->vals[t] = vv;
                    if (vv > mv) mv = vv;
                }
                q->max_val = mv;
                assert(mv == 6);
            }
        }
    }
    assert(n_q4 == 9);

    /* Degree 5 centered: a*t^5 + c3*t^3 + c2*t^2 + c1*t + c0 */
    int q5_m4 = 0, q5_m6 = 0, q5_m8 = 0;
    for (int a = 1; a < P; a++)
    for (int c3 = 0; c3 < P; c3++)
    for (int c2 = 0; c2 < P; c2++)
    for (int c1 = 0; c1 < P; c1++) {
        int base[P], cnt[P] = {0}, s0 = 0;
        for (int t = 0; t < P; t++) {
            int v = (a * POW[5][t] + c3 * POW[3][t] + c2 * POW[2][t] + c1 * t) % P;
            base[t] = v; cnt[v]++; s0 += v;
        }
        int cur = s0;
        for (int c0 = 0; c0 < P; c0++) {
            if (c0 > 0) cur += P - P * cnt[P - c0];
            if (cur == 26) {
                assert(n_q5 < 128);
                Poly *q = &q5_c[n_q5++];
                memset(q->c, 0, sizeof(q->c));
                q->deg = 5; q->c[5] = a; q->c[3] = c3; q->c[2] = c2; q->c[1] = c1; q->c[0] = c0;
                int mv = 0;
                for (int t = 0; t < P; t++) {
                    int vv = base[t] + c0; if (vv >= P) vv -= P;
                    q->vals[t] = vv;
                    if (vv > mv) mv = vv;
                }
                q->max_val = mv;
                if (mv == 4) q5_m4++;
                else if (mv == 6) q5_m6++;
                else if (mv == 8) q5_m8++;
                else assert(0);
            }
        }
    }
    assert(n_q5 == 48 && q5_m4 == 12 && q5_m6 == 24 && q5_m8 == 12);

    /* Degree 6 centered (c5 = 0), max_val <= 6 */
    for (int a = 1; a < P; a++)
    for (int c4 = 0; c4 < P; c4++) {
        int b64[P];
        for (int t = 0; t < P; t++) b64[t] = (a * POW[6][t] + c4 * POW[4][t]) % P;
        for (int c3 = 0; c3 < P; c3++) {
            int b643[P];
            for (int t = 0; t < P; t++) b643[t] = (b64[t] + c3 * POW[3][t]) % P;
            for (int c2 = 0; c2 < P; c2++) {
                int b6432[P];
                for (int t = 0; t < P; t++) b6432[t] = (b643[t] + c2 * POW[2][t]) % P;
                for (int c1 = 0; c1 < P; c1++) {
                    int base[P], cnt[P] = {0}, s0 = 0;
                    for (int t = 0; t < P; t++) {
                        int v = (b6432[t] + c1 * t) % P;
                        base[t] = v; cnt[v]++; s0 += v;
                    }
                    int cur = s0;
                    for (int c0 = 0; c0 < P; c0++) {
                        if (c0 > 0) cur += P - P * cnt[P - c0];
                        if (cur == 26) {
                            int mv = 0;
                            for (int t = 0; t < P; t++) {
                                int vv = base[t] + c0; if (vv >= P) vv -= P;
                                if (vv > mv) mv = vv;
                            }
                            if (mv <= 6) {
                                assert(n_q6_6 < 512);
                                Poly *q = &q6_c6[n_q6_6++];
                                memset(q->c, 0, sizeof(q->c));
                                q->deg = 6; q->c[6] = a; q->c[4] = c4; q->c[3] = c3;
                                q->c[2] = c2; q->c[1] = c1; q->c[0] = c0; q->max_val = mv;
                                for (int t = 0; t < P; t++) {
                                    int vv = base[t] + c0; q->vals[t] = vv >= P ? vv - P : vv;
                                }
                                if (mv <= 4) {
                                    assert(n_q6_4 < 64);
                                    q6_c4[n_q6_4++] = *q;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    assert(n_q6_6 == 224 && n_q6_4 == 22);

    /* Degree 7 centered (c6 = 0), max_val <= 4 */
    for (int a = 1; a < P; a++)
    for (int c5 = 0; c5 < P; c5++) {
        int b75[P];
        for (int t = 0; t < P; t++) b75[t] = (a * POW[7][t] + c5 * POW[5][t]) % P;
        for (int c4 = 0; c4 < P; c4++) {
            int b754[P];
            for (int t = 0; t < P; t++) b754[t] = (b75[t] + c4 * POW[4][t]) % P;
            for (int c3 = 0; c3 < P; c3++) {
                int b7543[P];
                for (int t = 0; t < P; t++) b7543[t] = (b754[t] + c3 * POW[3][t]) % P;
                for (int c2 = 0; c2 < P; c2++) {
                    int b75432[P];
                    for (int t = 0; t < P; t++) b75432[t] = (b7543[t] + c2 * POW[2][t]) % P;
                    for (int c1 = 0; c1 < P; c1++) {
                        int base[P], cnt[P] = {0}, s0 = 0;
                        for (int t = 0; t < P; t++) {
                            int v = (b75432[t] + c1 * t) % P;
                            base[t] = v; cnt[v]++; s0 += v;
                        }
                        int cur = s0;
                        for (int c0 = 0; c0 < P; c0++) {
                            if (c0 > 0) cur += P - P * cnt[P - c0];
                            if (cur == 26) {
                                int ok = 1;
                                for (int t = 0; t < P; t++) {
                                    int vv = base[t] + c0; if (vv >= P) vv -= P;
                                    if (vv > 4) { ok = 0; break; }
                                }
                                if (ok) {
                                    assert(n_q7_4 < 512);
                                    Poly *q = &q7_c4[n_q7_4++];
                                    memset(q->c, 0, sizeof(q->c));
                                    q->deg = 7; q->c[7] = a; q->c[5] = c5; q->c[4] = c4;
                                    q->c[3] = c3; q->c[2] = c2; q->c[1] = c1; q->c[0] = c0;
                                    int mv = 0;
                                    for (int t = 0; t < P; t++) {
                                        int vv = base[t] + c0; if (vv >= P) vv -= P;
                                        q->vals[t] = vv; if (vv > mv) mv = vv;
                                    }
                                    q->max_val = mv;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    assert(n_q7_4 == 240);

    /* Uncentered tables */
    for (int i = 0; i < n_q4; i++)
        for (int sh = 0; sh < P; sh++) shift_poly(&q4_c[i], sh, &q4_u[n_q4u++]);
    for (int i = 0; i < n_q5; i++) {
        if (q5_c[i].max_val <= 6)
            for (int sh = 0; sh < P; sh++) shift_poly(&q5_c[i], sh, &q5_u6[n_q5u6++]);
        if (q5_c[i].max_val <= 4)
            for (int sh = 0; sh < P; sh++) shift_poly(&q5_c[i], sh, &q5_u4[n_q5u4++]);
    }
    for (int i = 0; i < n_q6_4; i++)
        for (int sh = 0; sh < P; sh++) shift_poly(&q6_c4[i], sh, &q6_u4[n_q6u4++]);
    assert(n_q4u == 117 && n_q5u6 == 468 && n_q5u4 == 156 && n_q6u4 == 286);
}

/* Check K=8 (L=6) across ALL C(13, 6) = 1,716 finite 6-sets of bad slopes.
 * Verifies exact count = 156, ALL in unique PGL2 orbit [0,1,2,3,5,6,9,13],
 * unique f=2 point, and ALL six 6-point lines normalize to {1,5,8,12}. */
static void check_k8_all(int *out_hits, int *out_unique_u_rep) {
    int b4_cnt[P] = {0}, b4_idx[P][4];
    for (int i = 0; i < n_q4; i++) {
        int l = q4_c[i].c[4];
        assert(b4_cnt[l] < 4);
        b4_idx[l][b4_cnt[l]++] = i;
    }
    const int expected_rep = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 3) |
                             (1 << 5) | (1 << 6) | (1 << 9) | (1 << 13);
    int hits = 0;
    int masks_tested = 0;
    for (int s0 = 0; s0 < P; s0++)
    for (int s1 = s0 + 1; s1 < P; s1++)
    for (int s2 = s1 + 1; s2 < P; s2++)
    for (int s3 = s2 + 1; s3 < P; s3++)
    for (int s4 = s3 + 1; s4 < P; s4++)
    for (int s5 = s4 + 1; s5 < P; s5++) {
        masks_tested++;
        int bad[6] = {s0, s1, s2, s3, s4, s5};
        int ws[6];
        for (int i = 0; i < 6; i++) {
            int pr = 1;
            for (int j = 0; j < 6; j++) if (i != j) pr = (pr * ((bad[i] - bad[j] + P) % P)) % P;
            ws[i] = INV13[pr];
        }
        for (int lam = 1; lam < P; lam++) {
            int lds[6], ok = 1;
            for (int i = 0; i < 6; i++) {
                lds[i] = (lam * ws[i]) % P;
                if (b4_cnt[lds[i]] == 0) { ok = 0; break; }
            }
            if (!ok) continue;
            int idx[6] = {0}, pick[6];
            while (1) {
                for (int i = 0; i < 6; i++) pick[i] = b4_idx[lds[i]][idx[i]];
                int ok_lo = 1;
                for (int deg = 2; deg >= 0 && ok_lo; deg--) {
                    for (int pw = 0; pw <= deg && ok_lo; pw++) {
                        int sum = 0;
                        for (int i = 0; i < 6; i++) sum += POW[pw][bad[i]] * q4_c[pick[i]].c[deg];
                        int tgt = (deg == 0) ? 10 : 0;
                        if (sum % P != tgt) ok_lo = 0;
                    }
                }
                if (ok_lo) {
                    int grid[P][P];
                    int okf = 1, n2 = 0, n1 = 0, x0 = -1, y0 = -1;
                    for (int x = 0; x < P && okf; x++)
                    for (int y = 0; y < P && okf; y++) {
                        int tot = 0;
                        for (int i = 0; i < 6; i++) tot += q4_c[pick[i]].vals[(y - bad[i] * x + P * P) % P];
                        assert((tot - 10) % P == 0);
                        int fv = (tot - 10) / P;
                        if (fv < 0 || fv > 2) { okf = 0; break; }
                        grid[x][y] = fv;
                        if (fv == 2) { n2++; x0 = x; y0 = y; }
                        else if (fv == 1) n1++;
                    }
                    if (okf) {
                        hits++;
                        assert(n2 == 1 && n1 == 24);
                        int bad_m = (1 << s0) | (1 << s1) | (1 << s2) | (1 << s3) | (1 << s4) | (1 << s5);
                        int u_m = ((1 << 14) - 1) ^ bad_m;
                        assert(pgl2_rep(u_m) == expected_rep);
                        /* Verify ALL 6 bad lines through (x0, y0) have 4 f=1 pts with offsets normalizing to {1,5,8,12} */
                        for (int bi = 0; bi < 6; bi++) {
                            int sb = bad[bi];
                            int tb = (y0 - sb * x0 + P * P) % P;
                            int dx[4], nd = 0;
                            for (int x = 0; x < P; x++) {
                                int y = (sb * x + tb) % P;
                                if (grid[x][y] == 1) {
                                    assert(nd < 4);
                                    dx[nd++] = (x - x0 + P) % P;
                                }
                            }
                            assert(nd == 4);
                            int sc = INV13[dx[0]];
                            int ndx[4];
                            for (int r = 0; r < 4; r++) ndx[r] = (dx[r] * sc) % P;
                            /* Sort 4 elements */
                            for (int a = 0; a < 4; a++)
                                for (int b = a + 1; b < 4; b++)
                                    if (ndx[b] < ndx[a]) { int tmp = ndx[a]; ndx[a] = ndx[b]; ndx[b] = tmp; }
                            assert(ndx[0] == 1 && ndx[1] == 5 && ndx[2] == 8 && ndx[3] == 12);
                        }
                    }
                }
                int pos = 5;
                while (pos >= 0 && ++idx[pos] >= b4_cnt[lds[pos]]) { idx[pos] = 0; pos--; }
                if (pos < 0) break;
            }
        }
    }
    assert(masks_tested == 1716 && hits == 156);
    *out_hits = hits;
    *out_unique_u_rep = expected_rep;
}

/* Check K=7 (L=7) for fixed 7 bad slopes and max_val in {6, 7}, both deg-5 and deg-4 branches. */
static void check_k7_mask(const int bad[7], int max_val, int *h5, int *h4, long long *t5, long long *t4) {
    int ws[7];
    for (int i = 0; i < 7; i++) {
        int pr = 1;
        for (int j = 0; j < 7; j++) if (i != j) pr = (pr * ((bad[i] - bad[j] + P) % P)) % P;
        ws[i] = INV13[pr];
    }
    /* Branch 1: max deg = 5 (all 7 centered deg 5) */
    int b5_cnt[P][P], b5_idx[P][P][8];
    memset(b5_cnt, 0, sizeof(b5_cnt));
    for (int i = 0; i < n_q5; i++) {
        if (q5_c[i].max_val <= max_val) {
            int l = q5_c[i].c[5], c3 = q5_c[i].c[3];
            assert(b5_cnt[l][c3] < 8);
            b5_idx[l][c3][b5_cnt[l][c3]++] = i;
        }
    }
    *h5 = 0; *t5 = 0;
    for (int lam = 1; lam < P; lam++) {
        int lds[7];
        for (int i = 0; i < 7; i++) lds[i] = (lam * ws[i]) % P;
        for (int a = 0; a < P; a++)
        for (int b = 0; b < P; b++)
        for (int c = 0; c < P; c++) {
            int c3s[7], ok = 1;
            for (int i = 0; i < 7; i++) {
                int s = bad[i];
                c3s[i] = (ws[i] * (a + b * s + c * s * s)) % P;
                if (b5_cnt[lds[i]][c3s[i]] == 0) { ok = 0; break; }
            }
            if (!ok) continue;
            int idx[7] = {0}, pick[7];
            while (1) {
                (*t5)++;
                for (int i = 0; i < 7; i++) pick[i] = b5_idx[lds[i]][c3s[i]][idx[i]];
                int ok_lo = 1;
                for (int deg = 2; deg >= 0 && ok_lo; deg--) {
                    for (int pw = 0; pw <= deg && ok_lo; pw++) {
                        int sum = 0;
                        for (int i = 0; i < 7; i++) sum += POW[pw][bad[i]] * q5_c[pick[i]].c[deg];
                        int tgt = (deg == 0) ? 12 : 0;
                        if (sum % P != tgt) ok_lo = 0;
                    }
                }
                if (ok_lo) {
                    int okf = 1;
                    for (int x = 0; x < P && okf; x++)
                    for (int y = 0; y < P && okf; y++) {
                        int tot = 0;
                        for (int i = 0; i < 7; i++) tot += q5_c[pick[i]].vals[(y - bad[i] * x + P * P) % P];
                        assert((tot - 12) % P == 0);
                        int fv = (tot - 12) / P;
                        if (fv < 0 || fv > 2) okf = 0;
                    }
                    if (okf) (*h5)++;
                }
                int pos = 6;
                while (pos >= 0 && ++idx[pos] >= b5_cnt[lds[pos]][c3s[pos]]) { idx[pos] = 0; pos--; }
                if (pos < 0) break;
            }
        }
    }

    /* Branch 2: max deg = 4 (all 7 uncentered deg 4) */
    int b4_cnt[P][P], b4_idx[P][P][8];
    memset(b4_cnt, 0, sizeof(b4_cnt));
    for (int i = 0; i < n_q4u; i++) {
        if (q4_u[i].max_val <= max_val) {
            int l = q4_u[i].c[4], c3 = q4_u[i].c[3];
            assert(b4_cnt[l][c3] < 8);
            b4_idx[l][c3][b4_cnt[l][c3]++] = i;
        }
    }
    *h4 = 0; *t4 = 0;
    for (int a = 0; a < P; a++)
    for (int b = 0; b < P; b++) {
        if (a == 0 && b == 0) continue;
        int lds[7], ok4 = 1;
        for (int i = 0; i < 7; i++) {
            lds[i] = (ws[i] * (a + b * bad[i])) % P;
            if (lds[i] == 0) { ok4 = 0; break; }
        }
        if (!ok4) continue;
        for (int c = 0; c < P; c++) {
            int c3s[7], ok = 1;
            for (int i = 0; i < 7; i++) {
                int s = bad[i];
                c3s[i] = (ws[i] * (a != 0 ? c * s * s : c)) % P;
                if (b4_cnt[lds[i]][c3s[i]] == 0) { ok = 0; break; }
            }
            if (!ok) continue;
            int idx[7] = {0}, pick[7];
            while (1) {
                (*t4)++;
                for (int i = 0; i < 7; i++) pick[i] = b4_idx[lds[i]][c3s[i]][idx[i]];
                int ok_lo = 1;
                for (int deg = 2; deg >= 0 && ok_lo; deg--) {
                    for (int pw = 0; pw <= deg && ok_lo; pw++) {
                        int sum = 0;
                        for (int i = 0; i < 7; i++) sum += POW[pw][bad[i]] * q4_u[pick[i]].c[deg];
                        int tgt = (deg == 0) ? 12 : 0;
                        if (sum % P != tgt) ok_lo = 0;
                    }
                }
                if (ok_lo) {
                    int okf = 1;
                    for (int x = 0; x < P && okf; x++)
                    for (int y = 0; y < P && okf; y++) {
                        int tot = 0;
                        for (int i = 0; i < 7; i++) tot += q4_u[pick[i]].vals[(y - bad[i] * x + P * P) % P];
                        assert((tot - 12) % P == 0);
                        int fv = (tot - 12) / P;
                        if (fv < 0 || fv > 2) okf = 0;
                    }
                    if (okf) (*h4)++;
                }
                int pos = 6;
                while (pos >= 0 && ++idx[pos] >= b4_cnt[lds[pos]][c3s[pos]]) { idx[pos] = 0; pos--; }
                if (pos < 0) break;
            }
        }
    }
}

/* Check K=6 (L=8) for fixed 8 bad slopes and max_val in {4, 6}, all 3 branches (deg 6, 5, 4). */
static void check_k6_mask(const int bad[8], int max_val,
                          int *h6, int *h5, int *h4,
                          long long *t6, long long *t5, long long *t4) {
    int ws[8];
    for (int i = 0; i < 8; i++) {
        int pr = 1;
        for (int j = 0; j < 8; j++) if (i != j) pr = (pr * ((bad[i] - bad[j] + P) % P)) % P;
        ws[i] = INV13[pr];
    }

    /* Branch 1: max deg = 6 (all 8 centered deg 6) */
    const Poly *q6_src = (max_val <= 4) ? q6_c4 : q6_c6;
    int n_q6_src = (max_val <= 4) ? n_q6_4 : n_q6_6;
    int b6_cnt[P][P], b6_idx[P][P][16];
    memset(b6_cnt, 0, sizeof(b6_cnt));
    for (int i = 0; i < n_q6_src; i++) {
        if (q6_src[i].max_val <= max_val) {
            int l = q6_src[i].c[6], c4 = q6_src[i].c[4];
            assert(b6_cnt[l][c4] < 16);
            b6_idx[l][c4][b6_cnt[l][c4]++] = i;
        }
    }
    *h6 = 0; *t6 = 0;
    for (int lam = 1; lam < P; lam++) {
        int lds[8];
        for (int i = 0; i < 8; i++) lds[i] = (lam * ws[i]) % P;
        for (int a = 0; a < P; a++)
        for (int b = 0; b < P; b++)
        for (int c = 0; c < P; c++) {
            int c4s[8], ok = 1;
            for (int i = 0; i < 8; i++) {
                int s = bad[i];
                c4s[i] = (ws[i] * (a + b * s + c * s * s)) % P;
                if (b6_cnt[lds[i]][c4s[i]] == 0) { ok = 0; break; }
            }
            if (!ok) continue;
            int idx[8] = {0}, pick[8];
            while (1) {
                (*t6)++;
                for (int i = 0; i < 8; i++) pick[i] = b6_idx[lds[i]][c4s[i]][idx[i]];
                int ok_lo = 1;
                for (int deg = 3; deg >= 0 && ok_lo; deg--) {
                    for (int pw = 0; pw <= deg && ok_lo; pw++) {
                        int sum = 0;
                        for (int i = 0; i < 8; i++) sum += POW[pw][bad[i]] * q6_src[pick[i]].c[deg];
                        int tgt = (deg == 0) ? 1 : 0;
                        if (sum % P != tgt) ok_lo = 0;
                    }
                }
                if (ok_lo) {
                    int okf = 1;
                    for (int x = 0; x < P && okf; x++)
                    for (int y = 0; y < P && okf; y++) {
                        int tot = 0;
                        for (int i = 0; i < 8; i++) tot += q6_src[pick[i]].vals[(y - bad[i] * x + P * P) % P];
                        assert((tot - 14) % P == 0);
                        int fv = (tot - 14) / P;
                        if (fv < 0 || fv > 2) okf = 0;
                    }
                    if (okf) (*h6)++;
                }
                int pos = 7;
                while (pos >= 0 && ++idx[pos] >= b6_cnt[lds[pos]][c4s[pos]]) { idx[pos] = 0; pos--; }
                if (pos < 0) break;
            }
        }
    }

    /* Branch 2: max deg = 5 (c5_i = w_i*(a + b*s_i); at most one zero => deg 4 when max_val >= 6) */
    const Poly *q5_src = (max_val <= 4) ? q5_u4 : q5_u6;
    int n_q5_src = (max_val <= 4) ? n_q5u4 : n_q5u6;
    int b54_cnt[P][P], b54_idx[P][P][32];
    memset(b54_cnt, 0, sizeof(b54_cnt));
    for (int i = 0; i < n_q5_src; i++) {
        int l = q5_src[i].c[5], c4 = q5_src[i].c[4];
        assert(b54_cnt[l][c4] < 32);
        b54_idx[l][c4][b54_cnt[l][c4]++] = i;
    }
    if (max_val >= 6) {
        for (int i = 0; i < n_q4u; i++) {
            int c4 = q4_u[i].c[4];
            assert(b54_cnt[0][c4] < 32);
            b54_idx[0][c4][b54_cnt[0][c4]++] = ~i;
        }
    }
    *h5 = 0; *t5 = 0;
    for (int a = 0; a < P; a++)
    for (int b = 0; b < P; b++) {
        if (a == 0 && b == 0) continue;
        int c5s[8];
        for (int i = 0; i < 8; i++) c5s[i] = (ws[i] * (a + b * bad[i])) % P;
        for (int c = 0; c < P; c++) {
            int c4s[8], ok = 1;
            for (int i = 0; i < 8; i++) {
                int s = bad[i];
                c4s[i] = (ws[i] * (a != 0 ? c * s * s : c)) % P;
                if (b54_cnt[c5s[i]][c4s[i]] == 0) { ok = 0; break; }
            }
            if (!ok) continue;
            int idx[8] = {0};
            const Poly *pick[8];
            while (1) {
                (*t5)++;
                for (int i = 0; i < 8; i++) {
                    int id = b54_idx[c5s[i]][c4s[i]][idx[i]];
                    pick[i] = (id >= 0) ? &q5_src[id] : &q4_u[~id];
                }
                int ok_lo = 1;
                for (int deg = 3; deg >= 0 && ok_lo; deg--) {
                    for (int pw = 0; pw <= deg && ok_lo; pw++) {
                        int sum = 0;
                        for (int i = 0; i < 8; i++) sum += POW[pw][bad[i]] * pick[i]->c[deg];
                        int tgt = (deg == 0) ? 1 : 0;
                        if (sum % P != tgt) ok_lo = 0;
                    }
                }
                if (ok_lo) {
                    int okf = 1;
                    for (int x = 0; x < P && okf; x++)
                    for (int y = 0; y < P && okf; y++) {
                        int tot = 0;
                        for (int i = 0; i < 8; i++) tot += pick[i]->vals[(y - bad[i] * x + P * P) % P];
                        assert((tot - 14) % P == 0);
                        int fv = (tot - 14) / P;
                        if (fv < 0 || fv > 2) okf = 0;
                    }
                    if (okf) (*h5)++;
                }
                int pos = 7;
                while (pos >= 0 && ++idx[pos] >= b54_cnt[c5s[pos]][c4s[pos]]) { idx[pos] = 0; pos--; }
                if (pos < 0) break;
            }
        }
    }

    /* Branch 3: max deg = 4 (only non-empty when max_val >= 6) */
    *h4 = 0; *t4 = 0;
    if (max_val >= 6) {
        int b4_cnt[P][P], b4_idx[P][P][8];
        memset(b4_cnt, 0, sizeof(b4_cnt));
        for (int i = 0; i < n_q4u; i++) {
            int l = q4_u[i].c[4], c3 = q4_u[i].c[3];
            assert(b4_cnt[l][c3] < 8);
            b4_idx[l][c3][b4_cnt[l][c3]++] = i;
        }
        for (int a = 0; a < P; a++)
        for (int b = 0; b < P; b++)
        for (int c = 0; c < P; c++) {
            if (a == 0 && b == 0 && c == 0) continue;
            int c4s[8], ok4 = 1;
            for (int i = 0; i < 8; i++) {
                int s = bad[i];
                c4s[i] = (ws[i] * (a + b * s + c * s * s)) % P;
                if (c4s[i] == 0) { ok4 = 0; break; }
            }
            if (!ok4) continue;
            for (int ra = 0; ra < P; ra++)
            for (int rb = 0; rb < P; rb++) {
                int c3s[8], ok = 1;
                for (int i = 0; i < 8; i++) {
                    int s = bad[i], rv;
                    if (c != 0) rv = (ra + rb * s) % P;
                    else if (b != 0) rv = (ra + rb * POW[3][s]) % P;
                    else rv = (ra * POW[2][s] + rb * POW[3][s]) % P;
                    c3s[i] = (ws[i] * rv) % P;
                    if (b4_cnt[c4s[i]][c3s[i]] == 0) { ok = 0; break; }
                }
                if (!ok) continue;
                int idx[8] = {0}, pick[8];
                while (1) {
                    (*t4)++;
                    for (int i = 0; i < 8; i++) pick[i] = b4_idx[c4s[i]][c3s[i]][idx[i]];
                    int ok_lo = 1;
                    for (int deg = 2; deg >= 0 && ok_lo; deg--) {
                        for (int pw = 0; pw <= deg && ok_lo; pw++) {
                            int sum = 0;
                            for (int i = 0; i < 8; i++) sum += POW[pw][bad[i]] * q4_u[pick[i]].c[deg];
                            int tgt = (deg == 0) ? 1 : 0;
                            if (sum % P != tgt) ok_lo = 0;
                        }
                    }
                    if (ok_lo) {
                        int okf = 1;
                        for (int x = 0; x < P && okf; x++)
                        for (int y = 0; y < P && okf; y++) {
                            int tot = 0;
                            for (int i = 0; i < 8; i++) tot += q4_u[pick[i]].vals[(y - bad[i] * x + P * P) % P];
                            assert((tot - 14) % P == 0);
                            int fv = (tot - 14) / P;
                            if (fv < 0 || fv > 2) okf = 0;
                        }
                        if (okf) (*h4)++;
                    }
                    int pos = 7;
                    while (pos >= 0 && ++idx[pos] >= b4_cnt[c4s[pos]][c3s[pos]]) { idx[pos] = 0; pos--; }
                    if (pos < 0) break;
                }
            }
        }
    }
}

/* Check K=5 (L=9) for fixed 9 bad slopes at max_val <= 4 (branches deg 7, 6, 5; deg <= 4 empty). */
static void check_k5_max4(const int bad[9],
                          int *h7, int *h6, int *h5,
                          long long *t7, long long *t6, long long *t5) {
    int ws[9];
    for (int i = 0; i < 9; i++) {
        int pr = 1;
        for (int j = 0; j < 9; j++) if (i != j) pr = (pr * ((bad[i] - bad[j] + P) % P)) % P;
        ws[i] = INV13[pr];
    }

    /* Branch 1: max deg = 7 (all 9 centered deg 7) */
    int b7_cnt[P][P], b7_idx[P][P][16];
    memset(b7_cnt, 0, sizeof(b7_cnt));
    for (int i = 0; i < n_q7_4; i++) {
        int l = q7_c4[i].c[7], c5 = q7_c4[i].c[5];
        assert(b7_cnt[l][c5] < 16);
        b7_idx[l][c5][b7_cnt[l][c5]++] = i;
    }
    *h7 = 0; *t7 = 0;
    for (int lam = 1; lam < P; lam++) {
        int lds[9];
        for (int i = 0; i < 9; i++) lds[i] = (lam * ws[i]) % P;
        for (int a = 0; a < P; a++)
        for (int b = 0; b < P; b++)
        for (int c = 0; c < P; c++) {
            int c5s[9], ok = 1;
            for (int i = 0; i < 9; i++) {
                int s = bad[i];
                c5s[i] = (ws[i] * (a + b * s + c * s * s)) % P;
                if (b7_cnt[lds[i]][c5s[i]] == 0) { ok = 0; break; }
            }
            if (!ok) continue;
            int idx[9] = {0}, pick[9];
            while (1) {
                (*t7)++;
                for (int i = 0; i < 9; i++) pick[i] = b7_idx[lds[i]][c5s[i]][idx[i]];
                int ok_lo = 1;
                for (int deg = 4; deg >= 0 && ok_lo; deg--) {
                    for (int pw = 0; pw <= deg && ok_lo; pw++) {
                        int sum = 0;
                        for (int i = 0; i < 9; i++) sum += POW[pw][bad[i]] * q7_c4[pick[i]].c[deg];
                        int tgt = (deg == 0) ? 3 : 0;
                        if (sum % P != tgt) ok_lo = 0;
                    }
                }
                if (ok_lo) {
                    int okf = 1;
                    for (int x = 0; x < P && okf; x++)
                    for (int y = 0; y < P && okf; y++) {
                        int tot = 0;
                        for (int i = 0; i < 9; i++) tot += q7_c4[pick[i]].vals[(y - bad[i] * x + P * P) % P];
                        assert((tot - 16) % P == 0);
                        int fv = (tot - 16) / P;
                        if (fv < 0 || fv > 2) okf = 0;
                    }
                    if (okf) (*h7)++;
                }
                int pos = 8;
                while (pos >= 0 && ++idx[pos] >= b7_cnt[lds[pos]][c5s[pos]]) { idx[pos] = 0; pos--; }
                if (pos < 0) break;
            }
        }
    }

    /* Branch 2: max deg = 6 */
    int b65_cnt[P][P], b65_idx[P][P][32];
    memset(b65_cnt, 0, sizeof(b65_cnt));
    for (int i = 0; i < n_q6u4; i++) {
        int l = q6_u4[i].c[6], c5 = q6_u4[i].c[5];
        assert(b65_cnt[l][c5] < 32);
        b65_idx[l][c5][b65_cnt[l][c5]++] = i;
    }
    for (int i = 0; i < n_q5u4; i++) {
        int c5 = q5_u4[i].c[5];
        assert(b65_cnt[0][c5] < 32);
        b65_idx[0][c5][b65_cnt[0][c5]++] = ~i;
    }
    *h6 = 0; *t6 = 0;
    for (int a = 0; a < P; a++)
    for (int b = 0; b < P; b++) {
        if (a == 0 && b == 0) continue;
        int c6s[9];
        for (int i = 0; i < 9; i++) c6s[i] = (ws[i] * (a + b * bad[i])) % P;
        for (int c = 0; c < P; c++) {
            int c5s[9], ok = 1;
            for (int i = 0; i < 9; i++) {
                int s = bad[i];
                c5s[i] = (ws[i] * (a != 0 ? c * s * s : c)) % P;
                if (b65_cnt[c6s[i]][c5s[i]] == 0) { ok = 0; break; }
            }
            if (!ok) continue;
            int idx[9] = {0};
            const Poly *pick[9];
            while (1) {
                (*t6)++;
                for (int i = 0; i < 9; i++) {
                    int id = b65_idx[c6s[i]][c5s[i]][idx[i]];
                    pick[i] = (id >= 0) ? &q6_u4[id] : &q5_u4[~id];
                }
                int ok_lo = 1;
                for (int deg = 4; deg >= 0 && ok_lo; deg--) {
                    for (int pw = 0; pw <= deg && ok_lo; pw++) {
                        int sum = 0;
                        for (int i = 0; i < 9; i++) sum += POW[pw][bad[i]] * pick[i]->c[deg];
                        int tgt = (deg == 0) ? 3 : 0;
                        if (sum % P != tgt) ok_lo = 0;
                    }
                }
                if (ok_lo) {
                    int okf = 1;
                    for (int x = 0; x < P && okf; x++)
                    for (int y = 0; y < P && okf; y++) {
                        int tot = 0;
                        for (int i = 0; i < 9; i++) tot += pick[i]->vals[(y - bad[i] * x + P * P) % P];
                        assert((tot - 16) % P == 0);
                        int fv = (tot - 16) / P;
                        if (fv < 0 || fv > 2) okf = 0;
                    }
                    if (okf) (*h6)++;
                }
                int pos = 8;
                while (pos >= 0 && ++idx[pos] >= b65_cnt[c6s[pos]][c5s[pos]]) { idx[pos] = 0; pos--; }
                if (pos < 0) break;
            }
        }
    }

    /* Branch 3: max deg = 5 (all 9 deg 5; deg <= 4 empty at max_val <= 4) */
    int b5_cnt[P][P], b5_idx[P][P][16];
    memset(b5_cnt, 0, sizeof(b5_cnt));
    for (int i = 0; i < n_q5u4; i++) {
        int l = q5_u4[i].c[5], c4 = q5_u4[i].c[4];
        assert(b5_cnt[l][c4] < 16);
        b5_idx[l][c4][b5_cnt[l][c4]++] = i;
    }
    *h5 = 0; *t5 = 0;
    for (int a = 0; a < P; a++)
    for (int b = 0; b < P; b++)
    for (int c = 0; c < P; c++) {
        if (a == 0 && b == 0 && c == 0) continue;
        int c5s[9], ok5 = 1;
        for (int i = 0; i < 9; i++) {
            int s = bad[i];
            c5s[i] = (ws[i] * (a + b * s + c * s * s)) % P;
            if (c5s[i] == 0) { ok5 = 0; break; }
        }
        if (!ok5) continue;
        for (int ra = 0; ra < P; ra++)
        for (int rb = 0; rb < P; rb++) {
            int c4s[9], ok = 1;
            for (int i = 0; i < 9; i++) {
                int s = bad[i], rv;
                if (c != 0) rv = (ra + rb * s) % P;
                else if (b != 0) rv = (ra + rb * POW[3][s]) % P;
                else rv = (ra * POW[2][s] + rb * POW[3][s]) % P;
                c4s[i] = (ws[i] * rv) % P;
                if (b5_cnt[c5s[i]][c4s[i]] == 0) { ok = 0; break; }
            }
            if (!ok) continue;
            int idx[9] = {0}, pick[9];
            while (1) {
                (*t5)++;
                for (int i = 0; i < 9; i++) pick[i] = b5_idx[c5s[i]][c4s[i]][idx[i]];
                int ok_lo = 1;
                for (int deg = 3; deg >= 0 && ok_lo; deg--) {
                    for (int pw = 0; pw <= deg && ok_lo; pw++) {
                        int sum = 0;
                        for (int i = 0; i < 9; i++) sum += POW[pw][bad[i]] * q5_u4[pick[i]].c[deg];
                        int tgt = (deg == 0) ? 3 : 0;
                        if (sum % P != tgt) ok_lo = 0;
                    }
                }
                if (ok_lo) {
                    int okf = 1;
                    for (int x = 0; x < P && okf; x++)
                    for (int y = 0; y < P && okf; y++) {
                        int tot = 0;
                        for (int i = 0; i < 9; i++) tot += q5_u4[pick[i]].vals[(y - bad[i] * x + P * P) % P];
                        assert((tot - 16) % P == 0);
                        int fv = (tot - 16) / P;
                        if (fv < 0 || fv > 2) okf = 0;
                    }
                    if (okf) (*h5)++;
                }
                int pos = 8;
                while (pos >= 0 && ++idx[pos] >= b5_cnt[c5s[pos]][c4s[pos]]) { idx[pos] = 0; pos--; }
                if (pos < 0) break;
            }
        }
    }
}

/* Theorem 9: exact sum-39 low-degree profile check (allowing 0 -> 13 replacements!) */
static void check_sum39_theorem3(int *d1_39, int *d2_39, int *d3_39, int *d3_with13) {
    *d1_39 = 0; *d2_39 = 0; *d3_39 = 0; *d3_with13 = 0;
    for (int a = 1; a < P; a++)
    for (int c0 = 0; c0 < P; c0++) {
        int s = 0, z = 0;
        for (int t = 0; t < P; t++) {
            int v = (a * t + c0) % P;
            s += v; if (v == 0) z++;
        }
        for (int j = 0; j <= z; j++) if (s + P * j == 39) (*d1_39)++;
    }
    for (int a = 1; a < P; a++)
    for (int c0 = 0; c0 < P; c0++) {
        int s = 0, z = 0;
        for (int t = 0; t < P; t++) {
            int v = (a * POW[2][t] + c0) % P;
            s += v; if (v == 0) z++;
        }
        for (int j = 0; j <= z; j++) if (s + P * j == 39) (*d2_39)++;
    }
    int c0_mask = 0;
    for (int a = 1; a < P; a++)
    for (int c1 = 0; c1 < P; c1++)
    for (int c0 = 0; c0 < P; c0++) {
        int s = 0, z = 0, mv = 0;
        for (int t = 0; t < P; t++) {
            int v = (a * POW[3][t] + c1 * t + c0) % P;
            s += v; if (v == 0) z++; if (v > mv) mv = v;
        }
        for (int j = 0; j <= z; j++) {
            if (s + P * j == 39) {
                (*d3_39)++;
                if (j > 0) (*d3_with13)++;
                assert(mv <= 9);
                assert(c0 == 3 || c0 == 9);
                c0_mask |= 1 << c0;
            }
        }
    }
    assert(*d1_39 == 0 && *d2_39 == 0 && *d3_39 == 8 && *d3_with13 == 0);
    assert(c0_mask == ((1 << 3) | (1 << 9)));
    /* Verify no 5-fold sum from {3, 9} equals 12 mod 13 */
    for (int k = 0; k <= 5; k++) {
        int s5 = (3 * (5 - k) + 9 * k) % P;
        assert(s5 != 12);
    }
}

int main(void) {
    init_tables();

    int n_d1, n_d2, n_d3;
    enum_sum26_polys(&n_d1, &n_d2, &n_d3);

    int k8_hits = 0, k8_rep = 0;
    check_k8_all(&k8_hits, &k8_rep);

    /* K=7 on unique 7-cap(<=7) orbit U=[0,1,2,4,5,6,13], bad=[3,7,8,9,10,11,12], max_val<=7 */
    int bad7_7cap[7] = {3, 7, 8, 9, 10, 11, 12};
    int k7_cap_h5, k7_cap_h4;
    long long k7_cap_t5, k7_cap_t4;
    check_k7_mask(bad7_7cap, 7, &k7_cap_h5, &k7_cap_h4, &k7_cap_t5, &k7_cap_t4);
    assert(k7_cap_h5 == 0 && k7_cap_h4 == 0);

    /* K=7 across ALL 5 PGL(2,13) orbits of 7-subsets at max_val <= 6 */
    int u7_orbs[5][7] = {
        {0, 1, 2, 3, 4, 5, 13},
        {0, 1, 2, 3, 4, 6, 13},
        {0, 1, 2, 3, 5, 6, 13},
        {0, 1, 2, 3, 5, 8, 13},
        {0, 1, 2, 4, 5, 6, 13},
    };
    /* Verify all 5 orbit reps are distinct and cover all C(14,7)=3432 7-subsets */
    int seen_r7[5];
    for (int oi = 0; oi < 5; oi++) {
        assert(u7_orbs[oi][6] == 13);
        int m = 0;
        for (int j = 0; j < 7; j++) m |= 1 << u7_orbs[oi][j];
        seen_r7[oi] = pgl2_rep(m);
        for (int oj = 0; oj < oi; oj++) assert(seen_r7[oi] != seen_r7[oj]);
    }
    verify_orbit_cover(7, 5, seen_r7, 3432);
    int k7_all_h = 0;
    long long k7_all_t5 = 0, k7_all_t4 = 0;
    for (int oi = 0; oi < 5; oi++) {
        int bad[7], nb = 0;
        for (int s = 0; s < 13; s++) {
            int inu = 0;
            for (int j = 0; j < 6; j++) if (u7_orbs[oi][j] == s) inu = 1;
            if (!inu) bad[nb++] = s;
        }
        assert(nb == 7);
        int h5, h4; long long t5, t4;
        check_k7_mask(bad, 6, &h5, &h4, &t5, &t4);
        k7_all_h += h5 + h4;
        k7_all_t5 += t5; k7_all_t4 += t4;
    }
    assert(k7_all_h == 0);

    /* K=6 on unique 5/6-cap orbit U=[0,1,2,3,8,13], bad=[4,5,6,7,9,10,11,12] at max_val <= 6 */
    int bad6_cap[8] = {4, 5, 6, 7, 9, 10, 11, 12};
    int k6_cap_h6, k6_cap_h5, k6_cap_h4;
    long long k6_cap_t6, k6_cap_t5, k6_cap_t4;
    check_k6_mask(bad6_cap, 6, &k6_cap_h6, &k6_cap_h5, &k6_cap_h4, &k6_cap_t6, &k6_cap_t5, &k6_cap_t4);
    assert(k6_cap_h6 == 0 && k6_cap_h5 == 0 && k6_cap_h4 == 0);

    /* K=6 across ALL 5 PGL(2,13) orbits of 6-subsets at max_val <= 4 */
    int u6_orbs[5][6] = {
        {0, 1, 2, 3, 4, 13},
        {0, 1, 2, 3, 5, 13},
        {0, 1, 2, 4, 5, 13},
        {0, 1, 3, 5, 6, 13},
        {0, 1, 2, 3, 8, 13},
    };
    int seen_r6[5];
    for (int oi = 0; oi < 5; oi++) {
        assert(u6_orbs[oi][5] == 13);
        int m = 0;
        for (int j = 0; j < 6; j++) m |= 1 << u6_orbs[oi][j];
        seen_r6[oi] = pgl2_rep(m);
        for (int oj = 0; oj < oi; oj++) assert(seen_r6[oi] != seen_r6[oj]);
    }
    verify_orbit_cover(6, 5, seen_r6, 3003);
    int k6_all4_h = 0;
    long long k6_all4_t6 = 0, k6_all4_t5 = 0;
    for (int oi = 0; oi < 5; oi++) {
        int bad[8], nb = 0;
        for (int s = 0; s < 13; s++) {
            int inu = 0;
            for (int j = 0; j < 5; j++) if (u6_orbs[oi][j] == s) inu = 1;
            if (!inu) bad[nb++] = s;
        }
        assert(nb == 8);
        int h6, h5, h4; long long t6, t5, t4;
        check_k6_mask(bad, 4, &h6, &h5, &h4, &t6, &t5, &t4);
        k6_all4_h += h6 + h5 + h4;
        k6_all4_t6 += t6; k6_all4_t5 += t5;
    }
    assert(k6_all4_h == 0);

    /* K=5 across ALL 3 PGL(2,13) orbits of 5-subsets at max_val <= 4 */
    int u5_orbs[3][5] = {
        {0, 1, 2, 3, 13},
        {0, 1, 3, 4, 13},
        {0, 1, 3, 5, 13},
    };
    int seen_r5[3];
    for (int oi = 0; oi < 3; oi++) {
        assert(u5_orbs[oi][4] == 13);
        int m = 0;
        for (int j = 0; j < 5; j++) m |= 1 << u5_orbs[oi][j];
        seen_r5[oi] = pgl2_rep(m);
        for (int oj = 0; oj < oi; oj++) assert(seen_r5[oi] != seen_r5[oj]);
    }
    verify_orbit_cover(5, 3, seen_r5, 2002);
    int k5_all4_h = 0;
    long long k5_all4_t7 = 0, k5_all4_t6 = 0, k5_all4_t5 = 0;
    for (int oi = 0; oi < 3; oi++) {
        int bad[9], nb = 0;
        for (int s = 0; s < 13; s++) {
            int inu = 0;
            for (int j = 0; j < 4; j++) if (u5_orbs[oi][j] == s) inu = 1;
            if (!inu) bad[nb++] = s;
        }
        assert(nb == 9);
        int h7, h6, h5; long long t7, t6, t5;
        check_k5_max4(bad, &h7, &h6, &h5, &t7, &t6, &t5);
        k5_all4_h += h7 + h6 + h5;
        k5_all4_t7 += t7; k5_all4_t6 += t6; k5_all4_t5 += t5;
    }
    assert(k5_all4_h == 0);

    /* Theorem 9: sum-39 check */
    int d1_39, d2_39, d3_39, d3_w13;
    check_sum39_theorem3(&d1_39, &d2_39, &d3_39, &d3_w13);

    /* Emit strict JSON to stdout for verify_all.py */
    printf("{\n");
    printf("  \"sum26_deg1_2_3\": [%d, %d, %d],\n", n_d1, n_d2, n_d3);
    printf("  \"sum26_q4_centered\": %d,\n", n_q4);
    printf("  \"sum26_q5_centered\": %d,\n", n_q5);
    printf("  \"sum26_q6_max6\": %d,\n", n_q6_6);
    printf("  \"sum26_q6_max4\": %d,\n", n_q6_4);
    printf("  \"sum26_q7_max4\": %d,\n", n_q7_4);
    printf("  \"k8_all_1716_hits\": %d,\n", k8_hits);
    printf("  \"k8_unique_u_rep_mask\": %d,\n", k8_rep);
    printf("  \"k7_7cap_max7_hits\": %d,\n", k7_cap_h5 + k7_cap_h4);
    printf("  \"k7_7cap_max7_tuples\": [%lld, %lld],\n", k7_cap_t5, k7_cap_t4);
    printf("  \"k7_all5_max6_hits\": %d,\n", k7_all_h);
    printf("  \"k7_all5_max6_tuples\": [%lld, %lld],\n", k7_all_t5, k7_all_t4);
    printf("  \"k6_cap_max6_hits\": %d,\n", k6_cap_h6 + k6_cap_h5 + k6_cap_h4);
    printf("  \"k6_cap_max6_tuples\": [%lld, %lld, %lld],\n", k6_cap_t6, k6_cap_t5, k6_cap_t4);
    printf("  \"k6_all5_max4_hits\": %d,\n", k6_all4_h);
    printf("  \"k6_all5_max4_tuples\": [%lld, %lld],\n", k6_all4_t6, k6_all4_t5);
    printf("  \"k5_all3_max4_hits\": %d,\n", k5_all4_h);
    printf("  \"k5_all3_max4_tuples\": [%lld, %lld, %lld],\n", k5_all4_t7, k5_all4_t6, k5_all4_t5);
    printf("  \"sum39_deg1_2_3_with13\": [%d, %d, %d, %d]\n", d1_39, d2_39, d3_39, d3_w13);
    printf("}\n");
    return 0;
}
