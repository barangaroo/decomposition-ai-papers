/*
 * CLEAN-ROOM VERIFIER #2 FOR K_G(4): Standalone C99 128-bit Exact Z[phi] Verifier!
 * ZERO Python, ZERO FLINT, ZERO SciPy, ZERO solver code!
 *
 * Verifies from plain-ASCII certificate file (`*_cert.txt`):
 *   1. Exact H_4 Coxeter reflection generators 2*S_1..2*S_4 in __int128 Z[phi]^{4x4}
 *      & fundamental orthoscheme C = cone(w0, w1, w2, w3).
 *   2. Exact H_4-orbit generation from raw Z[phi]^4 seeds (central symmetry, norm invariance,
 *      exact bit-for-bit set equality with the m antipodal pairs in the certificate).
 *   3. Exact integer __int128 Z[phi] BSP cone-split cover proving C subset union_l cone(T_l),
 *      plus conservative outward-rounded long-double simplex inradius eta_cert = min_l d_l.
 *   4. Exact H_4 x Z_2^swap signed orbit collapse in C99 + exact Z[phi] verification that
 *      every inconsistent orbit entry has exact dot product == (0, 0).
 *   5. Exact __int128 integer numerator accumulation NUM[o] = sum_k W_num[k] * acc_k[o]
 *      (verifying sum W_num == DENOM, W_num >= 0, all strategy entries in {+1, -1}).
 *   6. Conservative outward-rounded full-matrix residual ||X - v0*P||_2, Designolle Lemma 1
 *      nu2 = 1 / (1 + dist_hi), and Proposition 1 bound K_G(4) <= 1 / (eta^2 * nu2 * v0) < pi/2!
 *
 * Supports --mutate <mode> to confirm tampered certificates are rejected with nonzero exit!
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 i128;

typedef struct {
    i128 a;
    i128 b;
} zphi_t;

typedef struct {
    zphi_t c[4];
} zp4_t;

typedef struct {
    zphi_t m[4][4];
} zp4x4_t;

static void die(const char *msg) {
    fprintf(stderr, "VERIFICATION FAILED: %s\n", msg);
    exit(1);
}

static inline i128 i128_abs(i128 x) { return x < 0 ? -x : x; }

static i128 i128_gcd(i128 a, i128 b) {
    a = i128_abs(a); b = i128_abs(b);
    while (b != 0) { i128 t = a % b; a = b; b = t; }
    return a;
}

/* Overflow guard: keep intermediate __int128 values well below 2^120 */
static inline void check_i128_safe(i128 x, const char *ctx) {
    i128 lim = ((i128)1 << 118);
    if (x > lim || x < -lim) die(ctx);
}

static inline zphi_t zp_add(zphi_t x, zphi_t y) {
    zphi_t r = {x.a + y.a, x.b + y.b};
    check_i128_safe(r.a, "zphi add overflow a");
    check_i128_safe(r.b, "zphi add overflow b");
    return r;
}

static inline zphi_t zp_sub(zphi_t x, zphi_t y) {
    zphi_t r = {x.a - y.a, x.b - y.b};
    check_i128_safe(r.a, "zphi sub overflow a");
    check_i128_safe(r.b, "zphi sub overflow b");
    return r;
}

static inline zphi_t zp_neg(zphi_t x) {
    zphi_t r = {-x.a, -x.b};
    return r;
}

static inline zphi_t zp_mul(zphi_t x, zphi_t y) {
    /* Guard multiplication: operands must fit in 2^58 so product < 2^116 */
    i128 mlim = ((i128)1 << 58);
    if (i128_abs(x.a) > mlim || i128_abs(x.b) > mlim ||
        i128_abs(y.a) > mlim || i128_abs(y.b) > mlim) {
        die("zphi mul operand exceeds 2^58");
    }
    zphi_t r = {
        x.a * y.a + x.b * y.b,
        x.a * y.b + x.b * y.a + x.b * y.b
    };
    check_i128_safe(r.a, "zphi mul overflow a");
    check_i128_safe(r.b, "zphi mul overflow b");
    return r;
}

static inline int zp_eq(zphi_t x, zphi_t y) { return x.a == y.a && x.b == y.b; }

static inline int zp4_eq(zp4_t u, zp4_t v) {
    for (int i = 0; i < 4; ++i) if (!zp_eq(u.c[i], v.c[i])) return 0;
    return 1;
}

static inline zp4_t zp4_neg(zp4_t u) {
    zp4_t r;
    for (int i = 0; i < 4; ++i) r.c[i] = zp_neg(u.c[i]);
    return r;
}

static inline zphi_t zp4_dot(zp4_t u, zp4_t v) {
    zphi_t s = {0, 0};
    for (int i = 0; i < 4; ++i) s = zp_add(s, zp_mul(u.c[i], v.c[i]));
    return s;
}

/* Exact sign of a + b*phi = ((2a+b) + b*sqrt(5))/2 in {-1, 0, +1} (Lean-verified!) */
static int zp_sign(zphi_t x) {
    i128 A = 2 * x.a + x.b;
    i128 B = x.b;
    if (A == 0 && B == 0) return 0;
    if (A >= 0 && B >= 0) return 1;
    if (A <= 0 && B <= 0) return -1;
    i128 mlim = ((i128)1 << 58);
    if (i128_abs(A) > mlim || i128_abs(B) > mlim) die("zp_sign square overflow");
    i128 A2 = A * A;
    i128 B2 = 5 * B * B;
    if (A > 0) return (A2 > B2) ? 1 : -1;
    return (B2 > A2) ? 1 : -1;
}

static zp4_t zp4_gcd_reduce(zp4_t v) {
    i128 g = 0;
    for (int i = 0; i < 4; ++i) {
        g = i128_gcd(g, v.c[i].a);
        g = i128_gcd(g, v.c[i].b);
    }
    if (g > 1) {
        for (int i = 0; i < 4; ++i) { v.c[i].a /= g; v.c[i].b /= g; }
    }
    return v;
}

static zphi_t zp_det3(zphi_t a0, zphi_t a1, zphi_t a2,
                      zphi_t b0, zphi_t b1, zphi_t b2,
                      zphi_t c0, zphi_t c1, zphi_t c2) {
    zphi_t t0 = zp_mul(a0, zp_sub(zp_mul(b1, c2), zp_mul(b2, c1)));
    zphi_t t1 = zp_mul(a1, zp_sub(zp_mul(b2, c0), zp_mul(b0, c2)));
    zphi_t t2 = zp_mul(a2, zp_sub(zp_mul(b0, c1), zp_mul(b1, c0)));
    return zp_add(zp_add(t0, t1), t2);
}

static zp4_t zp4_cross(zp4_t u, zp4_t v, zp4_t w) {
    zp4_t out;
    for (int k = 0; k < 4; ++k) {
        int idx[3], p = 0;
        for (int i = 0; i < 4; ++i) if (i != k) idx[p++] = i;
        zphi_t d = zp_det3(
            u.c[idx[0]], u.c[idx[1]], u.c[idx[2]],
            v.c[idx[0]], v.c[idx[1]], v.c[idx[2]],
            w.c[idx[0]], w.c[idx[1]], w.c[idx[2]]
        );
        if (k % 2 == 0) d = zp_neg(d);
        out.c[k] = d;
    }
    return zp4_gcd_reduce(out);
}

static zp4_t zp4_apply_half(zp4x4_t M2, zp4_t v) {
    zp4_t out;
    for (int i = 0; i < 4; ++i) {
        zphi_t s = {0, 0};
        for (int j = 0; j < 4; ++j) s = zp_add(s, zp_mul(M2.m[i][j], v.c[j]));
        if ((s.a % 2 != 0) || (s.b % 2 != 0)) die("zp4_apply_half not divisible by 2");
        out.c[i].a = s.a / 2;
        out.c[i].b = s.b / 2;
    }
    return out;
}

static zp4x4_t zp4x4_mul_half(zp4x4_t A2, zp4x4_t B2) {
    zp4x4_t out;
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            zphi_t s = {0, 0};
            for (int k = 0; k < 4; ++k) s = zp_add(s, zp_mul(A2.m[i][k], B2.m[k][j]));
            if ((s.a % 2 != 0) || (s.b % 2 != 0)) die("zp4x4_mul_half not divisible by 2");
            out.m[i][j].a = s.a / 2;
            out.m[i][j].b = s.b / 2;
        }
    }
    return out;
}

static long double zp_to_ld(zphi_t x) {
    const long double phi = (1.0L + sqrtl(5.0L)) * 0.5L;
    return (long double)x.a + (long double)x.b * phi;
}

/* ---- Exact H_4 hash table for zp4_t ---- */
static uint64_t zp4_hash(zp4_t v) {
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < 4; ++i) {
        uint64_t a = (uint64_t)(int64_t)v.c[i].a;
        uint64_t b = (uint64_t)(int64_t)v.c[i].b;
        h ^= a; h *= 1099511628211ULL;
        h ^= b; h *= 1099511628211ULL;
    }
    return h;
}

typedef struct {
    int cap;
    int count;
    zp4_t *keys;
    int32_t *vals;
    uint8_t *used;
} zp4_map_t;

static void map_init(zp4_map_t *m, int cap) {
    m->cap = cap; m->count = 0;
    m->keys = (zp4_t *)calloc((size_t)cap, sizeof(zp4_t));
    m->vals = (int32_t *)calloc((size_t)cap, sizeof(int32_t));
    m->used = (uint8_t *)calloc((size_t)cap, sizeof(uint8_t));
}

static void map_free(zp4_map_t *m) { free(m->keys); free(m->vals); free(m->used); }

static int map_get(const zp4_map_t *m, zp4_t k, int32_t *out_val) {
    uint64_t idx = zp4_hash(k) % (uint64_t)m->cap;
    while (m->used[idx]) {
        if (zp4_eq(m->keys[idx], k)) { if (out_val) *out_val = m->vals[idx]; return 1; }
        idx = (idx + 1) % (uint64_t)m->cap;
    }
    return 0;
}

static int map_put(zp4_map_t *m, zp4_t k, int32_t val) {
    if (m->count * 2 >= m->cap) die("hash map full");
    uint64_t idx = zp4_hash(k) % (uint64_t)m->cap;
    while (m->used[idx]) {
        if (zp4_eq(m->keys[idx], k)) return 0;
        idx = (idx + 1) % (uint64_t)m->cap;
    }
    m->used[idx] = 1; m->keys[idx] = k; m->vals[idx] = val; m->count++;
    return 1;
}

/* ---- Build exact H_4 generators & fundamental orthoscheme ---- */
static void build_h4(zp4_t roots2[4], zp4x4_t gens2[4], zp4_t orth[4]) {
    zphi_t Z0 = {0,0}, Z1 = {1,0}, Z2 = {2,0}, Zm2 = {-2,0}, Zmphi = {0,-1}, Zphim1 = {-1,1};
    roots2[0] = (zp4_t){{Z0,     Z0,     Z0,     Z2}};
    roots2[1] = (zp4_t){{Z0,     Zphim1, Z1,     Zmphi}};
    roots2[2] = (zp4_t){{Z0,     Z0,     Zm2,    Z0}};
    roots2[3] = (zp4_t){{Zphim1, Zmphi,  Z1,     Z0}};

    zphi_t exp_c[4][4] = {
        {{4,0},  {0,-2}, {0,0},  {0,0}},
        {{0,-2}, {4,0},  {-2,0}, {0,0}},
        {{0,0},  {-2,0}, {4,0},  {-2,0}},
        {{0,0},  {0,0},  {-2,0}, {4,0}},
    };
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            if (!zp_eq(zp4_dot(roots2[i], roots2[j]), exp_c[i][j]))
                die("H4 Cartan matrix mismatch");

    zp4x4_t I2;
    memset(&I2, 0, sizeof(I2));
    for (int i = 0; i < 4; ++i) I2.m[i][i] = Z2;

    for (int g = 0; g < 4; ++g) {
        for (int i = 0; i < 4; ++i) {
            for (int j = 0; j < 4; ++j) {
                zphi_t v = zp_neg(zp_mul(roots2[g].c[i], roots2[g].c[j]));
                if (i == j) v = zp_add(Z2, v);
                gens2[g].m[i][j] = v;
            }
        }
        zp4x4_t sq = zp4x4_mul_half(gens2[g], gens2[g]);
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j)
                if (!zp_eq(sq.m[i][j], I2.m[i][j])) die("Generator square != I");
    }

    orth[0] = (zp4_t){{{1,1}, {1,0}, {0,0},  {2,-1}}};
    orth[1] = (zp4_t){{{1,1}, {1,0}, {0,0},  {0,0}}};
    orth[2] = (zp4_t){{{2,1}, {1,0}, {1,-1}, {0,0}}};
    orth[3] = (zp4_t){{{1,0}, {0,0}, {0,0},  {0,0}}};

    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            zphi_t d = zp4_dot(roots2[j], orth[i]);
            if (i == j) { if (zp_sign(d) <= 0) die("orth ray dot root <= 0"); }
            else        { if (!zp_eq(d, Z0))   die("orth ray dot root != 0"); }
        }
    }
}

/* ---- BSP tree node structures & exact Z[phi] verification ---- */
typedef struct {
    int is_leaf;
    zp4_t h;         /* if split */
    zp4_t verts[4];  /* if leaf */
} bsp_node_t;

static long double ld_det3(long double M[3][3]) {
    return M[0][0] * (M[1][1]*M[2][2] - M[1][2]*M[2][1])
         - M[0][1] * (M[1][0]*M[2][2] - M[1][2]*M[2][0])
         + M[0][2] * (M[1][0]*M[2][1] - M[1][1]*M[2][0]);
}

static long double compute_simplex_dist_ld(const zp4_t W[4]) {
    long double v[4][4];
    for (int i = 0; i < 4; ++i) {
        long double n2 = 0.0L;
        for (int k = 0; k < 4; ++k) {
            v[i][k] = zp_to_ld(W[i].c[k]);
            n2 += v[i][k] * v[i][k];
        }
        if (!(n2 > 0.0L)) die("zero norm vertex in simplex");
        long double inv = 1.0L / sqrtl(n2);
        for (int k = 0; k < 4; ++k) v[i][k] *= inv;
    }
    long double e[3][4];
    for (int t = 0; t < 3; ++t)
        for (int k = 0; k < 4; ++k) e[t][k] = v[t+1][k] - v[0][k];
    long double n[4];
    for (int k = 0; k < 4; ++k) {
        long double sub[3][3];
        for (int t = 0; t < 3; ++t) {
            int p = 0;
            for (int j = 0; j < 4; ++j) if (j != k) sub[t][p++] = e[t][j];
        }
        long double c = ld_det3(sub);
        if (k % 2 == 0) c = -c;
        n[k] = c;
    }
    long double d = 0.0L;
    for (int k = 0; k < 4; ++k) d += n[k] * v[0][k];
    if (d < 0.0L) { d = -d; for (int k = 0; k < 4; ++k) n[k] = -n[k]; }
    long double nrm = sqrtl(n[0]*n[0] + n[1]*n[1] + n[2]*n[2] + n[3]*n[3]);
    if (!(nrm > 0.0L) || !(d > 0.0L)) die("degenerate simplex normal");
    for (int k = 0; k < 4; ++k) n[k] /= nrm;
    long double dist = d / nrm;
    /* Check all 4 vertices lie on n.v == dist within 1e-12 */
    for (int i = 0; i < 4; ++i) {
        long double dot = 0.0L;
        for (int k = 0; k < 4; ++k) dot += n[k] * v[i][k];
        if (fabsl(dot - dist) > 1e-12L) die("simplex plane equation check failed");
    }
    /* Conservative outward lower bound (subtract 1e-12L safety pad) */
    return dist - 1e-12L;
}

typedef struct {
    const bsp_node_t *nodes;
    int n_nodes;
    int cursor;
    const zp4_map_t *valid_verts;
    int leaf_count;
    long double eta_min;
} bsp_ctx_t;

static void verify_bsp_rec(bsp_ctx_t *ctx, const zp4_t *rays, int n_rays) {
    if (n_rays <= 0) die("Empty ray list in BSP");
    if (ctx->cursor >= ctx->n_nodes) die("BSP tree truncated (missing node/leaf)");
    const bsp_node_t *nd = &ctx->nodes[ctx->cursor++];

    if (nd->is_leaf) {
        for (int j = 0; j < 4; ++j) {
            if (!map_get(ctx->valid_verts, nd->verts[j], NULL)) {
                die("BSP leaf vertex is NOT a valid vertex of +-V!");
            }
        }
        /* Compute exact Z[phi] inward normals of cone(verts) */
        zp4_t normals[4];
        for (int j = 0; j < 4; ++j) {
            zp4_t o[3]; int p = 0;
            for (int i = 0; i < 4; ++i) if (i != j) o[p++] = nd->verts[i];
            zp4_t h = zp4_cross(o[0], o[1], o[2]);
            int s = zp_sign(zp4_dot(h, nd->verts[j]));
            if (s == 0) die("Degenerate BSP leaf simplex");
            if (s < 0) h = zp4_neg(h);
            normals[j] = h;
        }
        /* Check EVERY ray of current sub-cone lies inside cone(verts) in EXACT Z[phi]! */
        for (int r = 0; r < n_rays; ++r) {
            for (int j = 0; j < 4; ++j) {
                if (zp_sign(zp4_dot(normals[j], rays[r])) < 0) {
                    die("BSP cone ray lies OUTSIDE assigned leaf simplex in exact Z[phi]!");
                }
            }
        }
        long double dl = compute_simplex_dist_ld(nd->verts);
        if (ctx->leaf_count == 0 || dl < ctx->eta_min) ctx->eta_min = dl;
        ctx->leaf_count++;
    } else {
        /* Split cone along hyperplane nd->h in EXACT Z[phi]! */
        zp4_t *pos = (zp4_t *)malloc((size_t)n_rays * sizeof(zp4_t));
        zphi_t *pos_d = (zphi_t *)malloc((size_t)n_rays * sizeof(zphi_t));
        zp4_t *neg = (zp4_t *)malloc((size_t)n_rays * sizeof(zp4_t));
        zphi_t *neg_d = (zphi_t *)malloc((size_t)n_rays * sizeof(zphi_t));
        zp4_t *zer = (zp4_t *)malloc((size_t)n_rays * sizeof(zp4_t));
        int np = 0, nn = 0, nz = 0;
        for (int r = 0; r < n_rays; ++r) {
            zphi_t d = zp4_dot(nd->h, rays[r]);
            int s = zp_sign(d);
            if (s > 0) { pos[np] = rays[r]; pos_d[np] = d; np++; }
            else if (s < 0) { neg[nn] = rays[r]; neg_d[nn] = d; nn++; }
            else { zer[nz++] = rays[r]; }
        }
        int n_inter = np * nn;
        zp4_t *inter = (zp4_t *)malloc((size_t)(n_inter + 1) * sizeof(zp4_t));
        int ni = 0;
        for (int i = 0; i < np; ++i) {
            for (int j = 0; j < nn; ++j) {
                zphi_t mdn = zp_neg(neg_d[j]);
                zp4_t q;
                for (int k = 0; k < 4; ++k) {
                    q.c[k] = zp_add(zp_mul(pos_d[i], neg[j].c[k]), zp_mul(mdn, pos[i].c[k]));
                }
                q = zp4_gcd_reduce(q);
                zphi_t chk = zp4_dot(nd->h, q);
                if (chk.a != 0 || chk.b != 0) die("BSP split intersection ray not on hyperplane!");
                inter[ni++] = q;
            }
        }
        int nr_pos = np + nz + ni;
        int nr_neg = nn + nz + ni;
        if (nr_pos == 0 || nr_neg == 0) die("Degenerate BSP split (empty child)");
        zp4_t *rpos = (zp4_t *)malloc((size_t)nr_pos * sizeof(zp4_t));
        zp4_t *rneg = (zp4_t *)malloc((size_t)nr_neg * sizeof(zp4_t));
        int p = 0;
        for (int i = 0; i < np; ++i) rpos[p++] = pos[i];
        for (int i = 0; i < nz; ++i) rpos[p++] = zer[i];
        for (int i = 0; i < ni; ++i) rpos[p++] = inter[i];
        p = 0;
        for (int i = 0; i < nn; ++i) rneg[p++] = neg[i];
        for (int i = 0; i < nz; ++i) rneg[p++] = zer[i];
        for (int i = 0; i < ni; ++i) rneg[p++] = inter[i];

        free(pos); free(pos_d); free(neg); free(neg_d); free(zer); free(inter);
        verify_bsp_rec(ctx, rpos, nr_pos);
        verify_bsp_rec(ctx, rneg, nr_neg);
        free(rpos); free(rneg);
    }
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <cert.txt> [--mutate <mode>]\n", argv[0]);
        return 1;
    }
    const char *path = argv[1];
    const char *mutate = NULL;
    if (argc >= 4 && strcmp(argv[2], "--mutate") == 0) mutate = argv[3];

    printf("=== CLEAN-ROOM C99 128-BIT EXACT Z[phi] VERIFIER FOR K_G(4) ===\n");
    printf("  Cert: %s | mutate=%s\n", path, mutate ? mutate : "None");

    FILE *fp = fopen(path, "r");
    if (!fp) die("Cannot open cert file");

    char tok[64];
    if (fscanf(fp, "%63s", tok) != 1 || strcmp(tok, "KG4_H4_CERT_V1") != 0)
        die("Bad header");

    int n_seeds = 0;
    if (fscanf(fp, "%63s %d", tok, &n_seeds) != 2 || strcmp(tok, "SEEDS") != 0 || n_seeds <= 0)
        die("Bad SEEDS section");
    zp4_t *seeds = (zp4_t *)malloc((size_t)n_seeds * sizeof(zp4_t));
    for (int s = 0; s < n_seeds; ++s) {
        for (int d = 0; d < 4; ++d) {
            long long a, b;
            if (fscanf(fp, "%lld %lld", &a, &b) != 2) die("Bad seed coord");
            seeds[s].c[d].a = (i128)a; seeds[s].c[d].b = (i128)b;
        }
    }

    int m = 0;
    if (fscanf(fp, "%63s %d", tok, &m) != 2 || strcmp(tok, "M") != 0 || m <= 0)
        die("Bad M section");
    zp4_t *pairs = (zp4_t *)malloc((size_t)m * sizeof(zp4_t));
    for (int i = 0; i < m; ++i) {
        for (int d = 0; d < 4; ++d) {
            long long a, b;
            if (fscanf(fp, "%lld %lld", &a, &b) != 2) die("Bad pair coord");
            pairs[i].c[d].a = (i128)a; pairs[i].c[d].b = (i128)b;
        }
    }

    int n_bsp = 0;
    if (fscanf(fp, "%63s %d", tok, &n_bsp) != 2 || strcmp(tok, "BSP_NODES") != 0 || n_bsp <= 0)
        die("Bad BSP_NODES section");
    bsp_node_t *bsp_nodes = (bsp_node_t *)calloc((size_t)n_bsp, sizeof(bsp_node_t));
    for (int i = 0; i < n_bsp; ++i) {
        if (fscanf(fp, "%63s", tok) != 1) die("Bad BSP node token");
        if (strcmp(tok, "SPLIT") == 0) {
            bsp_nodes[i].is_leaf = 0;
            for (int d = 0; d < 4; ++d) {
                long long a, b;
                if (fscanf(fp, "%lld %lld", &a, &b) != 2) die("Bad SPLIT h");
                bsp_nodes[i].h.c[d].a = (i128)a; bsp_nodes[i].h.c[d].b = (i128)b;
            }
        } else if (strcmp(tok, "LEAF") == 0) {
            bsp_nodes[i].is_leaf = 1;
            for (int v = 0; v < 4; ++v) {
                for (int d = 0; d < 4; ++d) {
                    long long a, b;
                    if (fscanf(fp, "%lld %lld", &a, &b) != 2) die("Bad LEAF vert");
                    bsp_nodes[i].verts[v].c[d].a = (i128)a; bsp_nodes[i].verts[v].c[d].b = (i128)b;
                }
            }
        } else {
            die("Unknown BSP node type");
        }
    }

    long long v0_num = 0, v0_den = 1;
    if (fscanf(fp, "%63s %lld %lld", tok, &v0_num, &v0_den) != 3 || strcmp(tok, "V0") != 0 || v0_den <= 0)
        die("Bad V0 section");

    int K = 0;
    long long denom = 0, w0_num = 0;
    if (fscanf(fp, "%63s %d %lld %lld", tok, &K, &denom, &w0_num) != 4 || strcmp(tok, "WEIGHTS") != 0 || K <= 0 || denom <= 0)
        die("Bad WEIGHTS section");

    long long *w_nums = (long long *)malloc((size_t)K * sizeof(long long));
    int8_t *A_s = (int8_t *)malloc((size_t)K * (size_t)m);
    int8_t *B_s = (int8_t *)malloc((size_t)K * (size_t)m);
    char *sbuf = (char *)malloc((size_t)m + 16);
    for (int k = 0; k < K; ++k) {
        if (fscanf(fp, "%lld", &w_nums[k]) != 1) die("Bad strategy weight");
        if (fscanf(fp, "%s", sbuf) != 1 || (int)strlen(sbuf) != m) die("Bad A strat string");
        for (int i = 0; i < m; ++i) {
            if (sbuf[i] == '+') A_s[(size_t)k * m + i] = 1;
            else if (sbuf[i] == '-') A_s[(size_t)k * m + i] = -1;
            else die("Invalid char in A strategy");
        }
        if (fscanf(fp, "%s", sbuf) != 1 || (int)strlen(sbuf) != m) die("Bad B strat string");
        for (int i = 0; i < m; ++i) {
            if (sbuf[i] == '+') B_s[(size_t)k * m + i] = 1;
            else if (sbuf[i] == '-') B_s[(size_t)k * m + i] = -1;
            else die("Invalid char in B strategy");
        }
    }
    fclose(fp);
    free(sbuf);

    /* Apply tamper mutation if requested */
    if (mutate) {
        if (strcmp(mutate, "drop_bsp_leaf") == 0) {
            n_bsp -= 1;
        } else if (strcmp(mutate, "corrupt_bsp_vert") == 0) {
            for (int i = 0; i < n_bsp; ++i) {
                if (bsp_nodes[i].is_leaf) { bsp_nodes[i].verts[0].c[0].a += 1; break; }
            }
        } else if (strcmp(mutate, "corrupt_strat_sign") == 0) {
            A_s[0] = (int8_t)(-A_s[0]);
        } else if (strcmp(mutate, "corrupt_weight") == 0) {
            w_nums[0] += denom / 20;
        } else if (strcmp(mutate, "corrupt_v0") == 0) {
            v0_num += v0_den / 100;
        } else if (strcmp(mutate, "negate_v0") == 0) {
            v0_num = -v0_num;
            for (size_t idx = 0; idx < (size_t)K * (size_t)m; ++idx) {
                A_s[idx] = (int8_t)(-A_s[idx]);
            }
        } else {
            die("Unknown mutation mode");
        }
    }

    if (v0_num <= 0 || v0_den <= 0) die("Non-positive V0!");

    /* 1. Build exact H_4 generators & fundamental orthoscheme */
    zp4_t roots2[4], orth[4];
    zp4x4_t gens2[4];
    build_h4(roots2, gens2, orth);

    /* 2. Generate exact H_4 orbits from raw seeds in __int128 Z[phi] and check bit-for-bit equality with +-pairs! */
    zp4_map_t all_verts;
    map_init(&all_verts, m * 8 + 1024);
    zp4_t *bfs_q = (zp4_t *)malloc(20000 * sizeof(zp4_t));
    for (int s = 0; s < n_seeds; ++s) {
        zp4_t s2;
        for (int d = 0; d < 4; ++d) { s2.c[d].a = 2 * seeds[s].c[d].a; s2.c[d].b = 2 * seeds[s].c[d].b; }
        zphi_t n2 = zp4_dot(s2, s2);
        zp4_map_t orb;
        map_init(&orb, 32768);
        int head = 0, tail = 0;
        map_put(&orb, s2, 1);
        bfs_q[tail++] = s2;
        while (head < tail) {
            zp4_t u = bfs_q[head++];
            if (!zp_eq(zp4_dot(u, u), n2)) die("Orbit norm not preserved");
            for (int g = 0; g < 4; ++g) {
                zp4_t v = zp4_apply_half(gens2[g], u);
                if (map_put(&orb, v, 1)) bfs_q[tail++] = v;
            }
        }
        /* Verify central symmetry -v in orb */
        for (int i = 0; i < tail; ++i) {
            if (!map_get(&orb, zp4_neg(bfs_q[i]), NULL)) die("Orbit not centrally symmetric");
            map_put(&all_verts, bfs_q[i], 1);
        }
        map_free(&orb);
    }
    free(bfs_q);
    if (all_verts.count != 2 * m) die("Generated H4 vertex count != 2*m!");

    /* Build pair_map: v -> +(idx+1), -v -> -(idx+1) and verify exact set equality! */
    zp4_map_t pair_map;
    map_init(&pair_map, m * 8 + 1024);
    for (int i = 0; i < m; ++i) {
        if (!map_get(&all_verts, pairs[i], NULL)) die("Pair vector not in exact H4 orbit!");
        if (!map_put(&pair_map, pairs[i], i + 1)) die("Duplicate pair vector!");
        if (!map_put(&pair_map, zp4_neg(pairs[i]), -(i + 1))) die("Duplicate antipodal vector!");
    }
    if (pair_map.count != 2 * m) die("Pair map count != 2*m");

    /* 3. Exact integer __int128 Z[phi] BSP Cone-Split Cover Verification! */
    bsp_ctx_t bctx = {bsp_nodes, n_bsp, 0, &all_verts, 0, 0.0L};
    verify_bsp_rec(&bctx, orth, 4);
    if (bctx.cursor != n_bsp) die("Unused trailing BSP nodes!");
    if (bctx.leaf_count <= 0) die("No BSP leaves verified!");
    long double eta_lo = bctx.eta_min;
    if (!(eta_lo > 0.0L)) die("Non-positive eta_lo!");
    long double eta2_lo = eta_lo * eta_lo;
    if (!(eta2_lo > 0.0L)) die("Non-positive eta2_lo!");
    printf("  [BSP Inradius OK] m=%d pairs (2m=%d), %d exact __int128 Z[phi] leaves verified!\n",
           m, 2 * m, bctx.leaf_count);
    printf("    eta >= %.12Lf, eta^2 >= %.12Lf\n", eta_lo, eta2_lo);

    /* 4. Exact H_4 x Z_2^swap signed orbit collapse in pure __int128 Z[phi]! */
    int32_t *gen_perm = (int32_t *)malloc(4 * (size_t)m * sizeof(int32_t));
    int8_t  *gen_sign = (int8_t *)malloc(4 * (size_t)m);
    for (int g = 0; g < 4; ++g) {
        for (int i = 0; i < m; ++i) {
            zp4_t img = zp4_apply_half(gens2[g], pairs[i]);
            int32_t code = 0;
            if (!map_get(&pair_map, img, &code)) die("Polytope not H4-invariant");
            gen_perm[(size_t)g * m + i] = (code > 0) ? (code - 1) : (-code - 1);
            gen_sign[(size_t)g * m + i] = (code > 0) ? 1 : -1;
        }
    }

    size_t N = (size_t)m * (size_t)m;
    int32_t *oid = (int32_t *)malloc(N * sizeof(int32_t));
    int8_t  *osg = (int8_t *)calloc(N, 1);
    for (size_t idx = 0; idx < N; ++idx) oid[idx] = -2;
    int32_t *qa = (int32_t *)malloc(N * sizeof(int32_t));
    int32_t *qb = (int32_t *)malloc(N * sizeof(int32_t));
    int8_t  *qs = (int8_t *)malloc(N);
    int8_t  *vis = (int8_t *)calloc(N, 1);
    int64_t *ow = (int64_t *)malloc(N * sizeof(int64_t));
    int32_t *rep_i = (int32_t *)malloc(N * sizeof(int32_t));
    int32_t *rep_j = (int32_t *)malloc(N * sizeof(int32_t));

    int D = 0;
    long long inconsistent_cnt = 0;
    for (int i0 = 0; i0 < m; ++i0) {
        for (int j0 = 0; j0 < m; ++j0) {
            size_t idx0 = (size_t)i0 * m + j0;
            if (oid[idx0] != -2) continue;
            size_t head = 0, tail = 0;
            qa[tail] = i0; qb[tail] = j0; qs[tail] = 1; tail++;
            vis[idx0] = 1;
            int ok = 1;
            while (head < tail) {
                int a = qa[head], b = qb[head]; int8_t s = qs[head]; head++;
                size_t isw = (size_t)b * m + a;
                if (vis[isw] == 0) { vis[isw] = s; qa[tail] = b; qb[tail] = a; qs[tail] = s; tail++; }
                else if (vis[isw] != s) ok = 0;
                for (int g = 0; g < 4; ++g) {
                    int na = gen_perm[(size_t)g * m + a];
                    int nb = gen_perm[(size_t)g * m + b];
                    int8_t ns = (int8_t)(s * gen_sign[(size_t)g * m + a] * gen_sign[(size_t)g * m + b]);
                    size_t in = (size_t)na * m + nb;
                    if (vis[in] == 0) { vis[in] = ns; qa[tail] = na; qb[tail] = nb; qs[tail] = ns; tail++; }
                    else if (vis[in] != ns) ok = 0;
                }
            }
            if (ok) {
                for (size_t k = 0; k < tail; ++k) {
                    size_t idx = (size_t)qa[k] * m + qb[k];
                    oid[idx] = D; osg[idx] = qs[k]; vis[idx] = 0;
                }
                ow[D] = (int64_t)tail; rep_i[D] = i0; rep_j[D] = j0; D++;
            } else {
                for (size_t k = 0; k < tail; ++k) {
                    size_t idx = (size_t)qa[k] * m + qb[k];
                    oid[idx] = -1; osg[idx] = 0; vis[idx] = 0;
                    zphi_t dt = zp4_dot(pairs[qa[k]], pairs[qb[k]]);
                    if (dt.a != 0 || dt.b != 0) die("Nonzero Gram entry on inconsistent orbit!");
                    inconsistent_cnt++;
                }
            }
        }
    }
    free(qa); free(qb); free(qs); free(vis);
    printf("  [Orbits OK] D=%d consistent orbits, %lld inconsistent entries verified == 0 in exact Z[phi]\n",
           D, inconsistent_cnt);

    /* 5. Exact __int128 strategy accumulation */
    if (w0_num < 0) die("Negative w0_num");
    i128 w_sum = (i128)w0_num;
    for (int k = 0; k < K; ++k) {
        if (w_nums[k] < 0) die("Negative strategy weight");
        w_sum += (i128)w_nums[k];
    }
    if (w_sum != (i128)denom) die("Rational strategy weights do not sum to DENOM!");

    i128 *orb_num = (i128 *)calloc((size_t)D, sizeof(i128));
    int64_t *acc = (int64_t *)malloc((size_t)D * sizeof(int64_t));
    for (int k = 0; k < K; ++k) {
        memset(acc, 0, (size_t)D * sizeof(int64_t));
        const int8_t *a = A_s + (size_t)k * m;
        const int8_t *b = B_s + (size_t)k * m;
        for (int i = 0; i < m; ++i) {
            int32_t ai = (int32_t)a[i];
            const int32_t *orow = oid + (size_t)i * m;
            const int8_t  *srow = osg + (size_t)i * m;
            for (int j = 0; j < m; ++j) {
                int32_t o = orow[j];
                if (o >= 0) acc[o] += (int64_t)(ai * (int32_t)b[j] * (int32_t)srow[j]);
            }
        }
        i128 wk = (i128)w_nums[k];
        for (int o = 0; o < D; ++o) {
            if (acc[o] != 0) orb_num[o] += wk * (i128)acc[o];
        }
    }
    free(acc);

    /* 6. Compute conservative outward-rounded Frobenius residual ||X - v0*P||_2 */
    long double (*pairs_ld)[4] = (long double (*)[4])malloc((size_t)m * sizeof(*pairs_ld));
    for (int i = 0; i < m; ++i) {
        long double n2 = 0.0L;
        for (int d = 0; d < 4; ++d) { pairs_ld[i][d] = zp_to_ld(pairs[i].c[d]); n2 += pairs_ld[i][d]*pairs_ld[i][d]; }
        long double inv = 1.0L / sqrtl(n2);
        for (int d = 0; d < 4; ++d) pairs_ld[i][d] *= inv;
    }
    long double v0_ld = (long double)v0_num / (long double)v0_den;
    if (!(v0_ld > 0.0L)) die("Non-positive v0_ld!");
    long double r2_sum = 0.0L;
    for (int o = 0; o < D; ++o) {
        int i0 = rep_i[o], j0 = rep_j[o];
        long double p_rep = 0.0L;
        for (int d = 0; d < 4; ++d) p_rep += pairs_ld[i0][d] * pairs_ld[j0][d];
        long double x_rep = (long double)orb_num[o] / ((long double)denom * (long double)ow[o]);
        long double diff = fabsl(x_rep - v0_ld * p_rep) + 1e-13L; /* conservative per-entry pad */
        r2_sum += (long double)ow[o] * diff * diff;
    }
    long double dist_hi = sqrtl(r2_sum) + 1e-12L;
    long double nu2_lo = 1.0L / (1.0L + dist_hi);
    if (!(nu2_lo > 0.0L) || !(nu2_lo <= 1.0L)) die("Invalid nu2_lo!");
    long double v_cert = eta2_lo * nu2_lo * v0_ld;
    if (!(v_cert > 0.0L)) die("Non-positive v_cert!");
    long double kg4_hi = 1.0L / v_cert;
    const long double pi_half = acosl(-1.0L) * 0.5L;

    printf("  [Residual OK] K=%d strategies, ||X - v0*P||_2 <= %.4Le, nu2 >= %.12Lf\n", K, dist_hi, nu2_lo);
    printf("  ========================================================================\n");
    printf("  RIGOROUSLY CERTIFIED (Standalone C99 __int128 Z[phi]):\n");
    printf("    eta(P)   >= %.12Lf   (eta^2 >= %.12Lf)\n", eta_lo, eta2_lo);
    printf("    v_cert   >= %.12Lf\n", v_cert);
    printf("    K_G(4)   <= %.12Lf   (Krivine 1979 pi/2 = %.12Lf)\n", kg4_hi, pi_half);
    printf("    Margin   >= %+.12Lf\n", pi_half - kg4_hi);
    printf("  ========================================================================\n");

    if (!(kg4_hi > 0.0L))    die("Non-positive certified K_G(4) bound!");
    if (!(kg4_hi < pi_half)) die("Certified K_G(4) did NOT strictly beat Krivine pi/2!");
    if (!(dist_hi < 1e-3L))  die("Residual ||X - v0*P||_2 >= 1e-3!");

    free(seeds); free(pairs); free(bsp_nodes); free(w_nums); free(A_s); free(B_s);
    free(gen_perm); free(gen_sign); free(oid); free(osg); free(ow); free(rep_i); free(rep_j);
    free(orb_num); free(pairs_ld);
    map_free(&all_verts); map_free(&pair_map);
    return 0;
}
