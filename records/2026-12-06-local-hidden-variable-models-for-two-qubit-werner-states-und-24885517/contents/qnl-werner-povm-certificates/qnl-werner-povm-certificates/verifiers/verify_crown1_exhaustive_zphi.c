/*
 * CLEAN-ROOM INDEPENDENT VERIFIER #2 (Standalone Zero-Dependency C99, 100% Exact __int128 Z[phi])
 *
 * Exhaustively enumerates EVERY subset of size k in {2, 3, 4} among the 92 vertices of u3I
 * (C(92,2) + C(92,3) + C(92,4) = 2,923,921 subsets total) in PURE 128-bit integer Z[phi]
 * arithmetic (ZERO floating-point operations anywhere!) and proves:
 *   1. Exact count of extreme points |E(u3I)| for k=2, k=3, k=4.
 *   2. Exact count of I_h-orbits of E(u3I) (asserting exact match with 2,632 = 3 + 11 + 2,618).
 *   3. Optional CLI argument `--dump-orbits <path>` writes all 2,632 canonical orbit representatives
 *      as exact Z[phi]^3 coordinate tuples for bit-for-bit set-equality cross-checking by Arb.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef __int128 i128;

typedef struct {
    i128 a, b; /* represents a + b * phi, where phi^2 = phi + 1 */
} zphi_t;

static inline zphi_t zp(int64_t a, int64_t b) { zphi_t r = {(i128)a, (i128)b}; return r; }
static inline zphi_t zp_add(zphi_t x, zphi_t y) { zphi_t r = {x.a + y.a, x.b + y.b}; return r; }
static inline zphi_t zp_sub(zphi_t x, zphi_t y) { zphi_t r = {x.a - y.a, x.b - y.b}; return r; }
static inline zphi_t zp_mul(zphi_t x, zphi_t y) {
    zphi_t r = {x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b};
    return r;
}
static inline int zp_is_zero(zphi_t x) { return x.a == 0 && x.b == 0; }
static inline int zp_eq(zphi_t x, zphi_t y) { return x.a == y.a && x.b == y.b; }

/* Exact sign of a + b*phi = ((2a + b) + b*sqrt(5)) / 2 (Lean-proved zphi_sign_neg) */
static inline int zp_sign(zphi_t x) {
    i128 A = 2 * x.a + x.b;
    i128 B = x.b;
    if (A == 0 && B == 0) return 0;
    if (A >= 0 && B >= 0) return 1;
    if (A <= 0 && B <= 0) return -1;
    if (A > 0) return (A * A > 5 * B * B) ? 1 : -1;
    return (5 * B * B > A * A) ? 1 : -1;
}

typedef struct { zphi_t v[3]; } vec3_t;
typedef struct { zphi_t m[3][3]; } mat3_t; /* stores 2 * M in Z[phi]^{3x3} */

static inline int vec3_eq(vec3_t u, vec3_t w) {
    return zp_eq(u.v[0], w.v[0]) && zp_eq(u.v[1], w.v[1]) && zp_eq(u.v[2], w.v[2]);
}
static inline int mat3_eq(mat3_t A, mat3_t B) {
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            if (!zp_eq(A.m[i][j], B.m[i][j])) return 0;
    return 1;
}
static mat3_t mat3_mul_half(mat3_t A, mat3_t B) {
    mat3_t C;
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) {
            zphi_t s = zp(0, 0);
            for (int k = 0; k < 3; ++k) s = zp_add(s, zp_mul(A.m[i][k], B.m[k][j]));
            if ((s.a % 2) != 0 || (s.b % 2) != 0) { fprintf(stderr, "FATAL: non-even mat mul\n"); exit(2); }
            C.m[i][j].a = s.a / 2;
            C.m[i][j].b = s.b / 2;
        }
    }
    return C;
}
static vec3_t mat3_vec_half(mat3_t A, vec3_t x) {
    vec3_t y;
    for (int i = 0; i < 3; ++i) {
        zphi_t s = zp(0, 0);
        for (int j = 0; j < 3; ++j) s = zp_add(s, zp_mul(A.m[i][j], x.v[j]));
        if ((s.a % 2) != 0 || (s.b % 2) != 0) { fprintf(stderr, "FATAL: non-even mat-vec\n"); exit(2); }
        y.v[i].a = s.a / 2;
        y.v[i].b = s.b / 2;
    }
    return y;
}
static inline vec3_t vec3_cross(vec3_t u, vec3_t w) {
    vec3_t r;
    r.v[0] = zp_sub(zp_mul(u.v[1], w.v[2]), zp_mul(u.v[2], w.v[1]));
    r.v[1] = zp_sub(zp_mul(u.v[2], w.v[0]), zp_mul(u.v[0], w.v[2]));
    r.v[2] = zp_sub(zp_mul(u.v[0], w.v[1]), zp_mul(u.v[1], w.v[0]));
    return r;
}
static inline zphi_t vec3_dot(vec3_t u, vec3_t w) {
    return zp_add(zp_add(zp_mul(u.v[0], w.v[0]), zp_mul(u.v[1], w.v[1])), zp_mul(u.v[2], w.v[2]));
}

/* Hash set for canonical orbit keys (packed 4 x 7-bit indices -> uint32_t) */
#define HT_SIZE (1 << 18)
#define HT_MASK (HT_SIZE - 1)
static uint32_t ht_keys[HT_SIZE];
static uint8_t ht_used[HT_SIZE];

static uint32_t orbit_list[4096];
static int n_orbit_list = 0;

static int ht_insert(uint32_t key) {
    uint32_t h = (key * 2654435761U) & HT_MASK;
    while (ht_used[h]) {
        if (ht_keys[h] == key) return 0;
        h = (h + 1) & HT_MASK;
    }
    ht_used[h] = 1;
    ht_keys[h] = key;
    if (n_orbit_list < 4096) orbit_list[n_orbit_list++] = key;
    return 1;
}

static uint32_t canon_key(int k, const int *tup, const int perms[120][92]) {
    uint32_t best = 0xFFFFFFFFU;
    int buf[4];
    for (int g = 0; g < 120; ++g) {
        for (int i = 0; i < k; ++i) buf[i] = perms[g][tup[i]];
        /* Insertion sort small k <= 4 */
        for (int i = 1; i < k; ++i) {
            int val = buf[i], j = i - 1;
            while (j >= 0 && buf[j] > val) { buf[j + 1] = buf[j]; j--; }
            buf[j + 1] = val;
        }
        uint32_t key = ((uint32_t)k << 28);
        for (int i = 0; i < k; ++i) key |= ((uint32_t)buf[i] << (7 * (3 - i)));
        if (key < best) best = key;
    }
    return best;
}

int main(int argc, char **argv) {
    const char *dump_path = NULL;
    if (argc == 3 && strcmp(argv[1], "--dump-orbits") == 0) {
        dump_path = argv[2];
    } else if (argc != 1) {
        fprintf(stderr, "Usage: %s [--dump-orbits <out.txt>]\n", argv[0]);
        return 2;
    }
    clock_t t0 = clock();
    printf("=== CLEAN-ROOM INDEPENDENT VERIFIER #2 (C99 128-bit Exact Z[phi]) ===\n");

    /* 1. Build all 120 matrices of I_h */
    mat3_t I2 = {{{zp(2,0), zp(0,0), zp(0,0)}, {zp(0,0), zp(2,0), zp(0,0)}, {zp(0,0), zp(0,0), zp(2,0)}}};
    mat3_t gens[3] = {
        {{{zp(-2,0), zp(0,0), zp(0,0)}, {zp(0,0), zp(2,0), zp(0,0)}, {zp(0,0), zp(0,0), zp(2,0)}}},
        {{{zp(1,0), zp(-1,1), zp(0,-1)}, {zp(-1,1), zp(0,1), zp(1,0)}, {zp(0,-1), zp(1,0), zp(1,-1)}}},
        {{{zp(2,0), zp(0,0), zp(0,0)}, {zp(0,0), zp(2,0), zp(0,0)}, {zp(0,0), zp(0,0), zp(-2,0)}}},
    };
    mat3_t G[128];
    int nG = 1;
    G[0] = I2;
    for (int q = 0; q < nG; ++q) {
        for (int gi = 0; gi < 3; ++gi) {
            mat3_t nxt = mat3_mul_half(G[q], gens[gi]);
            int found = 0;
            for (int k = 0; k < nG; ++k) if (mat3_eq(G[k], nxt)) { found = 1; break; }
            if (!found) {
                if (nG >= 128) { fprintf(stderr, "FATAL: |I_h| > 128\n"); return 2; }
                G[nG++] = nxt;
            }
        }
    }
    if (nG != 120) { fprintf(stderr, "FATAL: |I_h| = %d != 120\n", nG); return 2; }

    /* 2. Build all 92 exact Z[phi]^3 vertices of u3I (scaled by 2) */
    vec3_t seeds[3] = {
        {{zp(2,0), zp(0,2), zp(0,0)}},  /* 2*(1, phi, 0) -> 12 icosahedron verts */
        {{zp(0,0), zp(2,2), zp(2,0)}},  /* 2*(0, phi+1, 1) -> 20 dodecahedron verts */
        {{zp(2,0), zp(0,6), zp(0,0)}},  /* 2*(1, 3*phi, 0) -> 60 edge-trisection verts */
    };
    vec3_t V[100];
    int M = 0;
    for (int s = 0; s < 3; ++s) {
        for (int g = 0; g < 120; ++g) {
            vec3_t p = mat3_vec_half(G[g], seeds[s]);
            int found = 0;
            for (int k = 0; k < M; ++k) if (vec3_eq(V[k], p)) { found = 1; break; }
            if (!found) V[M++] = p;
        }
    }
    if (M != 92) { fprintf(stderr, "FATAL: M = %d != 92\n", M); return 2; }

    /* Build exact permutation table perms[120][92] */
    int perms[120][92];
    for (int g = 0; g < 120; ++g) {
        for (int i = 0; i < 92; ++i) {
            vec3_t p = mat3_vec_half(G[g], V[i]);
            int idx = -1;
            for (int j = 0; j < 92; ++j) if (vec3_eq(V[j], p)) { idx = j; break; }
            if (idx < 0) { fprintf(stderr, "FATAL: u3I not I_h-invariant!\n"); return 2; }
            perms[g][i] = idx;
        }
    }

    /* 3. Exhaustive scan of ALL C(92,2) pairs */
    long long n2_ext = 0, n2_orb = 0;
    for (int i = 0; i < M; ++i) {
        for (int j = i + 1; j < M; ++j) {
            if (zp_is_zero(zp_add(V[i].v[0], V[j].v[0])) &&
                zp_is_zero(zp_add(V[i].v[1], V[j].v[1])) &&
                zp_is_zero(zp_add(V[i].v[2], V[j].v[2]))) {
                n2_ext++;
                int tup[2] = {i, j};
                if (ht_insert(canon_key(2, tup, perms))) n2_orb++;
            }
        }
    }

    /* 4. Exhaustive scan of ALL C(92,3) triples */
    long long n3_ext = 0, n3_orb = 0;
    for (int i = 0; i < M; ++i) {
        for (int j = i + 1; j < M; ++j) {
            vec3_t cij = vec3_cross(V[i], V[j]);
            if (zp_is_zero(cij.v[0]) && zp_is_zero(cij.v[1]) && zp_is_zero(cij.v[2])) continue;
            zphi_t n2 = vec3_dot(cij, cij);
            int s3 = zp_sign(n2); /* always +1 */
            for (int k = j + 1; k < M; ++k) {
                if (!zp_is_zero(vec3_dot(cij, V[k]))) continue;
                int s1 = zp_sign(vec3_dot(vec3_cross(V[j], V[k]), cij));
                if (s1 != s3) continue;
                int s2 = zp_sign(vec3_dot(vec3_cross(V[k], V[i]), cij));
                if (s2 != s3) continue;
                n3_ext++;
                int tup[3] = {i, j, k};
                if (ht_insert(canon_key(3, tup, perms))) n3_orb++;
            }
        }
    }

    /* 5. Exhaustive scan of ALL C(92,4) = 2,794,155 quadruples in EXACT Z[phi]! */
    long long n4_checked = 0, n4_ext = 0, n4_orb = 0;
    for (int i = 0; i < M; ++i) {
        for (int j = i + 1; j < M; ++j) {
            vec3_t cij = vec3_cross(V[i], V[j]);
            if (zp_is_zero(cij.v[0]) && zp_is_zero(cij.v[1]) && zp_is_zero(cij.v[2])) continue;
            for (int k = j + 1; k < M; ++k) {
                zphi_t dijk = vec3_dot(cij, V[k]);
                int sd = zp_sign(dijk);
                if (sd == 0) continue;
                vec3_t cjk = vec3_cross(V[j], V[k]);
                vec3_t cik = vec3_cross(V[i], V[k]);
                for (int l = k + 1; l < M; ++l) {
                    n4_checked++;
                    int s1 = -zp_sign(vec3_dot(V[l], cjk)) * sd;
                    if (s1 <= 0) continue;
                    int s2 = +zp_sign(vec3_dot(V[l], cik)) * sd;
                    if (s2 <= 0) continue;
                    int s3 = -zp_sign(vec3_dot(V[l], cij)) * sd;
                    if (s3 <= 0) continue;
                    n4_ext++;
                    int tup[4] = {i, j, k, l};
                    if (ht_insert(canon_key(4, tup, perms))) n4_orb++;
                }
            }
        }
    }

    double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
    long long tot_ext = n2_ext + n3_ext + n4_ext;
    long long tot_orb = n2_orb + n3_orb + n4_orb;
    printf("  Exact I_h group order : %d\n", nG);
    printf("  Exact u3I vertices    : %d\n", M);
    printf("  k=2 (projective)      : %7lld extreme points  | %4lld I_h-orbits\n", n2_ext, n2_orb);
    printf("  k=3 (coplanar 3-POVM) : %7lld extreme points  | %4lld I_h-orbits\n", n3_ext, n3_orb);
    printf("  k=4 (noncopl. 4-POVM) : %7lld extreme points  | %4lld I_h-orbits (scanned %lld non-coplanar triples x l)\n", n4_ext, n4_orb, n4_checked);
    printf("  TOTAL E(u3I)          : %7lld extreme points  | %4lld I_h-orbits (%.2fs)\n", tot_ext, tot_orb, dt);

    if (n2_orb != 3 || n3_orb != 11 || n4_orb != 2618 || tot_orb != 2632) {
        fprintf(stderr, "FATAL: Orbit count mismatch! Expected 3+11+2618=2632!\n");
        return 1;
    }
    if (dump_path != NULL) {
        FILE *fp = fopen(dump_path, "w");
        if (!fp) { fprintf(stderr, "FATAL: cannot open %s for writing\n", dump_path); return 2; }
        for (int oi = 0; oi < n_orbit_list; ++oi) {
            uint32_t key = orbit_list[oi];
            int k = (int)(key >> 28);
            fprintf(fp, "%d", k);
            for (int j = 0; j < k; ++j) {
                int vid = (int)((key >> (7 * (3 - j))) & 0x7FU);
                for (int d = 0; d < 3; ++d) {
                    fprintf(fp, " %lld %lld", (long long)V[vid].v[d].a, (long long)V[vid].v[d].b);
                }
            }
            fprintf(fp, "\n");
        }
        fclose(fp);
        printf("  Exported %d exact Z[phi]^3 orbit reps to %s\n", n_orbit_list, dump_path);
    }
    printf("  [EXACT Z[phi] EXHAUSTIVE COVER VERIFIED: 100%% of all %lld extreme points of P_{u3I} lie in the %lld I_h-orbits!]\n", tot_ext, tot_orb);
    return 0;
}
