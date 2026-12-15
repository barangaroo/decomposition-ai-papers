/*
 * Standalone exact (integer-only) GF(27) verifier for Theorem 4 (computational corroboration):
 * Exhaustively enumerates ALL 551,881 projective points of PG(4, 27) extending the
 * 7-point normal rational curve {(1, t, t^2, t^3, t^4) : t in {0..6}} to an 8-arc G,
 * and computes exact rank_{GF(27)}(M_G^{\uparrow 1}) (70 rows, 280 columns).
 *
 * Expected theorem outcome:
 *   - Every NRC 8-arc (21 extensions: 20 affine + 1 at infinity (0,0,0,0,1)) has rank 69 (corank 1).
 *   - Every non-NRC 8-arc has full row rank 70 (corank 0).
 *
 * Non-vacuity mutation test:
 *   Pass "--mutate" to invert the expected corank check on NRC arcs (must fail with exit != 0).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef struct {
    int p, h, q;
    uint8_t add[32][32], sub[32][32], mul[32][32], inv[32];
} GF;

static void init_gf27(GF *F) {
    /* GF(27) = F_3[x] / (x^3 + 2x + 1) */
    int p = 3, h = 3, q = 27;
    int poly[4] = {1, 2, 0, 1};
    F->p = p; F->h = h; F->q = q;
    int vecs[27][3];
    for (int a = 0; a < q; a++) {
        int x = a;
        for (int i = 0; i < 3; i++) { vecs[a][i] = x % 3; x /= 3; }
    }
    for (int a = 0; a < q; a++) {
        for (int b = 0; b < q; b++) {
            int va = 0, vs = 0;
            for (int i = 2; i >= 0; i--) {
                va = va * 3 + (vecs[a][i] + vecs[b][i]) % 3;
                vs = vs * 3 + (vecs[a][i] - vecs[b][i] + 3) % 3;
            }
            F->add[a][b] = (uint8_t)va;
            F->sub[a][b] = (uint8_t)vs;
            int prod[6] = {0};
            for (int i = 0; i < 3; i++)
                for (int j = 0; j < 3; j++)
                    prod[i + j] = (prod[i + j] + vecs[a][i] * vecs[b][j]) % 3;
            for (int d = 4; d >= 3; d--) {
                int c = prod[d];
                if (c)
                    for (int j = 0; j <= 3; j++)
                        prod[d - 3 + j] = (prod[d - 3 + j] - c * poly[j] % 3 + 3) % 3;
            }
            F->mul[a][b] = (uint8_t)(prod[0] + 3 * prod[1] + 9 * prod[2]);
        }
    }
    F->inv[0] = 0;
    for (int a = 1; a < q; a++) {
        int found = 0;
        for (int b = 1; b < q; b++) {
            if (F->mul[a][b] == 1) { F->inv[a] = (uint8_t)b; found = 1; break; }
        }
        if (!found) { fprintf(stderr, "FATAL: GF(27) field check failed\n"); exit(2); }
    }
}

static GF F;
static uint8_t rows_comb[70][4];
static int comb_to_idx[256];
static uint8_t A_comb[56][3];

static uint8_t det5(const uint8_t M_in[5][5]) {
    uint8_t M[5][5];
    memcpy(M, M_in, 25);
    uint8_t d = 1;
    for (int i = 0; i < 5; i++) {
        int piv = -1;
        for (int r = i; r < 5; r++) if (M[r][i]) { piv = r; break; }
        if (piv == -1) return 0;
        if (piv != i) {
            for (int c = 0; c < 5; c++) { uint8_t t = M[i][c]; M[i][c] = M[piv][c]; M[piv][c] = t; }
            d = F.sub[0][d];
        }
        uint8_t pv = M[i][i];
        d = F.mul[d][pv];
        uint8_t ip = F.inv[pv];
        for (int r = i + 1; r < 5; r++) {
            if (M[r][i]) {
                uint8_t f = F.mul[M[r][i]][ip];
                for (int c = i; c < 5; c++) M[r][c] = F.sub[M[r][c]][F.mul[f][M[i][c]]];
            }
        }
    }
    return d;
}

static void init_combs(void) {
    int idx = 0;
    for (int a = 0; a < 8; a++)
        for (int b = a + 1; b < 8; b++)
            for (int c = b + 1; c < 8; c++)
                for (int d = c + 1; d < 8; d++) {
                    rows_comb[idx][0] = (uint8_t)a;
                    rows_comb[idx][1] = (uint8_t)b;
                    rows_comb[idx][2] = (uint8_t)c;
                    rows_comb[idx][3] = (uint8_t)d;
                    comb_to_idx[(1 << a) | (1 << b) | (1 << c) | (1 << d)] = idx;
                    idx++;
                }
    int aidx = 0;
    for (int a = 0; a < 8; a++)
        for (int b = a + 1; b < 8; b++)
            for (int c = b + 1; c < 8; c++) {
                A_comb[aidx][0] = (uint8_t)a;
                A_comb[aidx][1] = (uint8_t)b;
                A_comb[aidx][2] = (uint8_t)c;
                aidx++;
            }
}

static int rank_M1_8(const uint8_t pts[8][5], const uint8_t det_cache_7[70][8]) {
    uint8_t dc[70][8];
    memcpy(dc, det_cache_7, sizeof(dc));
    for (int ri = 0; ri < 70; ri++) {
        int mask = (1 << rows_comb[ri][0]) | (1 << rows_comb[ri][1])
                 | (1 << rows_comb[ri][2]) | (1 << rows_comb[ri][3]);
        int has7 = (mask & (1 << 7)) != 0;
        for (int u = 0; u < 8; u++) {
            if (mask & (1 << u)) continue;
            if (!has7 && u != 7) continue;
            uint8_t M[5][5];
            memcpy(M[0], pts[u], 5);
            for (int j = 0; j < 4; j++) memcpy(M[j + 1], pts[rows_comb[ri][j]], 5);
            uint8_t dv = det5(M);
            if (dv == 0) return -1;
            dc[ri][u] = dv;
        }
    }
    uint8_t basis[70][70];
    uint8_t has_piv[70] = {0};
    int rk = 0;
    uint8_t v[70];
    for (int u = 0; u < 8; u++) {
        for (int ai = 0; ai < 56; ai++) {
            int a0 = A_comb[ai][0], a1 = A_comb[ai][1], a2 = A_comb[ai][2];
            if (a0 == u || a1 == u || a2 == u) continue;
            int amask = (1 << a0) | (1 << a1) | (1 << a2);
            memset(v, 0, 70);
            int first = 70;
            for (int x = 0; x < 8; x++) {
                if (x == u || (amask & (1 << x))) continue;
                int ri = comb_to_idx[amask | (1 << x)];
                v[ri] = dc[ri][u];
                if (ri < first) first = ri;
            }
            for (int piv = first; piv < 70; piv++) {
                uint8_t val = v[piv];
                if (!val) continue;
                if (has_piv[piv]) {
                    uint8_t *b = basis[piv];
                    for (int c = piv; c < 70; c++)
                        if (b[c]) v[c] = F.sub[v[c]][F.mul[val][b[c]]];
                } else {
                    uint8_t ip = F.inv[val];
                    memset(basis[piv], 0, (size_t)piv);
                    for (int c = piv; c < 70; c++) basis[piv][c] = F.mul[v[c]][ip];
                    has_piv[piv] = 1;
                    rk++;
                    break;
                }
            }
            if (rk == 70) return 70;
        }
    }
    return rk;
}

static int is_on_nrc(const uint8_t pt[5]) {
    if (pt[0] == 1) {
        uint8_t t = pt[1];
        uint8_t t2 = F.mul[t][t];
        uint8_t t3 = F.mul[t2][t];
        uint8_t t4 = F.mul[t3][t];
        return (pt[2] == t2 && pt[3] == t3 && pt[4] == t4);
    }
    return (pt[0] == 0 && pt[1] == 0 && pt[2] == 0 && pt[3] == 0 && pt[4] == 1);
}

int main(int argc, char **argv) {
    int mutate = (argc > 1 && strcmp(argv[1], "--mutate") == 0);
    init_gf27(&F);
    init_combs();

    uint8_t pts[8][5];
    for (int t = 0; t < 7; t++) {
        pts[t][0] = 1;
        uint8_t cur = 1;
        for (int j = 1; j < 5; j++) { cur = F.mul[cur][t]; pts[t][j] = cur; }
    }

    uint8_t det_cache_7[70][8];
    memset(det_cache_7, 0, sizeof(det_cache_7));
    for (int ri = 0; ri < 70; ri++) {
        int mask = (1 << rows_comb[ri][0]) | (1 << rows_comb[ri][1])
                 | (1 << rows_comb[ri][2]) | (1 << rows_comb[ri][3]);
        if (mask & (1 << 7)) continue;
        for (int u = 0; u < 7; u++) {
            if (mask & (1 << u)) continue;
            uint8_t M[5][5];
            memcpy(M[0], pts[u], 5);
            for (int j = 0; j < 4; j++) memcpy(M[j + 1], pts[rows_comb[ri][j]], 5);
            det_cache_7[ri][u] = det5(M);
            if (det_cache_7[ri][u] == 0) { fprintf(stderr, "FATAL: base 7-arc invalid\n"); exit(2); }
        }
    }

    /* Precompute 35 hyperplane normals of 4-subsets of {0..6} for exact arc filtering */
    uint8_t normals[35][5];
    int nnorm = 0;
    for (int ri = 0; ri < 70; ri++) {
        int mask = (1 << rows_comb[ri][0]) | (1 << rows_comb[ri][1])
                 | (1 << rows_comb[ri][2]) | (1 << rows_comb[ri][3]);
        if (mask & (1 << 7)) continue;
        uint8_t M[4][5];
        for (int j = 0; j < 4; j++) memcpy(M[j], pts[rows_comb[ri][j]], 5);
        int pivc[4], r = 0, used[5] = {0};
        for (int c = 0; c < 5 && r < 4; c++) {
            int piv = -1;
            for (int i = r; i < 4; i++) if (M[i][c]) { piv = i; break; }
            if (piv == -1) continue;
            for (int j = 0; j < 5; j++) { uint8_t t = M[r][j]; M[r][j] = M[piv][j]; M[piv][j] = t; }
            uint8_t ip = F.inv[M[r][c]];
            for (int j = 0; j < 5; j++) M[r][j] = F.mul[M[r][j]][ip];
            for (int i = 0; i < 4; i++) if (i != r && M[i][c]) {
                uint8_t f = M[i][c];
                for (int j = 0; j < 5; j++) M[i][j] = F.sub[M[i][j]][F.mul[f][M[r][j]]];
            }
            pivc[r++] = c; used[c] = 1;
        }
        int fc = 0; for (int c = 0; c < 5; c++) if (!used[c]) fc = c;
        memset(normals[nnorm], 0, 5);
        normals[nnorm][fc] = 1;
        for (int i = 0; i < 4; i++) normals[nnorm][pivc[i]] = F.sub[0][M[i][fc]];
        nnorm++;
    }
    if (nnorm != 35) { fprintf(stderr, "FATAL: expected 35 normals\n"); exit(2); }

    long total_pg4_pts = 0;
    long total_valid = 0, total_nrc = 0, total_non_nrc = 0;
    long nrc_rank69 = 0, non_nrc_rank70 = 0;
    long unexpected = 0;

    /* Enumerate ALL projective points of PG(4, 27) by first nonzero coordinate pos in 0..4 */
    for (int pos = 0; pos < 5; pos++) {
        int lim[5];
        for (int i = 0; i < 5; i++) lim[i] = (i <= pos) ? 1 : 27;
        for (int c0 = 0; c0 < lim[0]; c0++)
        for (int c1 = 0; c1 < lim[1]; c1++)
        for (int c2 = 0; c2 < lim[2]; c2++)
        for (int c3 = 0; c3 < lim[3]; c3++)
        for (int c4 = 0; c4 < lim[4]; c4++) {
            uint8_t pt[5] = {(uint8_t)c0, (uint8_t)c1, (uint8_t)c2, (uint8_t)c3, (uint8_t)c4};
            pt[pos] = 1;
            total_pg4_pts++;

            int ok = 1;
            for (int ni = 0; ni < 35; ni++) {
                uint8_t *nv = normals[ni];
                uint8_t s = 0;
                for (int j = 0; j < 5; j++) s = F.add[s][F.mul[pt[j]][nv[j]]];
                if (s == 0) { ok = 0; break; }
            }
            if (!ok) continue;

            total_valid++;
            int nrc = is_on_nrc(pt);
            memcpy(pts[7], pt, 5);
            int rk = rank_M1_8(pts, det_cache_7);
            if (rk < 0) {
                fprintf(stderr, "FATAL: normal filter mismatch\n");
                exit(2);
            }
            int expected_rk = nrc ? (mutate ? 70 : 69) : 70;
            if (nrc) {
                total_nrc++;
                if (rk == 69) nrc_rank69++;
            } else {
                total_non_nrc++;
                if (rk == 70) non_nrc_rank70++;
            }
            if (rk != expected_rk) {
                unexpected++;
                if (mutate) {
                    fprintf(stderr, "MUTATION_CAUGHT: NRC arc had rank %d != mutated expected %d\n",
                            rk, expected_rk);
                    return 1;
                }
            }
        }
    }

    printf("PG(4,27) full projective sweep: pts=%ld valid_8arcs=%ld nrc=%ld (rk69=%ld) non_nrc=%ld (rk70=%ld) unexpected=%ld\n",
           total_pg4_pts, total_valid, total_nrc, nrc_rank69, total_non_nrc, non_nrc_rank70, unexpected);

    if (total_pg4_pts != 551881L || total_nrc != 21L || nrc_rank69 != 21L ||
        non_nrc_rank70 != total_non_nrc || unexpected != 0L) {
        fprintf(stderr, "ASSERTION_FAILED in cert_pg4_27_exhaustive\n");
        return 1;
    }
    printf("VERIFIED_C99_PG4_27_EXHAUSTIVE: all assertions hold (551881 projective points, 21/21 NRC rk=69, %ld/%ld non-NRC rk=70).\n",
           non_nrc_rank70, total_non_nrc);
    return 0;
}
