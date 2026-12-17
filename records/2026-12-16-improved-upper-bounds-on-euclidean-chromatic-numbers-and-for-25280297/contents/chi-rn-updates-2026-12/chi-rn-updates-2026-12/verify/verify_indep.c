/*
 * Independent exact verifier (Verifier 2: pure C99, __int128 rational arithmetic,
 * zero floating point, zero external libraries).
 *
 * Independently checks all five JSON certificates in <certs_dir> (default ../certs):
 *   1. cert_e8_delaunay.json         (E8 2-orbit Delaunay tiling, vol sum = 8!, DH in (1/2) E8)
 *   2. cert_d9_ell2_k327680.json     (chi(R^9,  [1, 2])   <= 327,680)
 *   3. cert_d12_k367416.json         (chi(R^12)           <= 367,416)
 *   4. cert_d10_ell1p5_k331776.json  (chi(R^10, [1, 3/2]) <= 331,776)
 *   5. cert_d10_ell2_k1638400.json   (chi(R^10, [1, 2])   <= 1,638,400)
 *
 * For all non-simplex Delaunay cells (E8, d=10 ell=3/2, d=10 ell=2), this verifier
 * IGNORES any precomputed triangulation stored in the JSON and independently computes
 * exact integer volumes from scratch via BOTH forward and reverse placing triangulations
 * with integral-current boundary-cancellation, boundary-support, and degree-1 checks.
 */

#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

#define MAX_DIM 12
#define MAX_PTS 32
#define MAX_SIMP 65536
#define MAX_FACES 750000
#define MAX_WIN 4096
#define MAX_GENS 16
#define MAX_ORBITS 512

static void die(const char *msg) {
    fprintf(stderr, "VERIFICATION FAILED: %s\n", msg);
    exit(1);
}

/* ==================== Exact __int128 arithmetic with overflow checks ==================== */

static i128 i128_abs(i128 x) { return x < 0 ? -x : x; }

static i128 i128_add(i128 a, i128 b) {
    i128 r;
    if (__builtin_add_overflow(a, b, &r)) die("i128 add overflow");
    return r;
}

static i128 i128_sub(i128 a, i128 b) {
    i128 r;
    if (__builtin_sub_overflow(a, b, &r)) die("i128 sub overflow");
    return r;
}

static i128 i128_mul_at(i128 a, i128 b, int line) {
    i128 r;
    if (__builtin_mul_overflow(a, b, &r)) {
        fprintf(stderr, "VERIFICATION FAILED: i128 mul overflow at line %d\n", line);
        exit(1);
    }
    return r;
}
#define i128_mul(a, b) i128_mul_at((a), (b), __LINE__)

static i128 i128_gcd(i128 a, i128 b) {
    a = i128_abs(a);
    b = i128_abs(b);
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

static i128 i128_lcm(i128 a, i128 b) {
    if (a == 0 || b == 0) return 0;
    return i128_mul(a / i128_gcd(a, b), b);
}

static i128 i128_isqrt(i128 n) {
    if (n < 0) die("isqrt of negative");
    if (n == 0) return 0;
    u128 u = (u128)n;
    u128 x = (u128)1 << 63;
    while (x > u / x) x = (x + u / x) >> 1;
    while ((x + 1) <= u / (x + 1)) x++;
    return (i128)x;
}

static i128 floor_div(i128 a, i128 b) {
    if (b <= 0) die("floor_div non-positive denom");
    i128 q = a / b, r = a % b;
    if (r < 0) q--;
    return q;
}

static i128 ceil_div(i128 a, i128 b) {
    if (b <= 0) die("ceil_div non-positive denom");
    i128 q = a / b, r = a % b;
    if (r > 0) q++;
    return q;
}

typedef struct { i128 n, d; } Q;

static Q q_norm(i128 n, i128 d) {
    if (d == 0) die("zero denominator");
    if (d < 0) { n = -n; d = -d; }
    if (n == 0) return (Q){0, 1};
    i128 g = i128_gcd(n, d);
    return (Q){n / g, d / g};
}
static Q q_int(i128 n) { return (Q){n, 1}; }
static Q q_add(Q a, Q b) {
    i128 g = i128_gcd(a.d, b.d);
    i128 ad = a.d / g, bd = b.d / g;
    return q_norm(i128_add(i128_mul(a.n, bd), i128_mul(b.n, ad)), i128_mul(ad, b.d));
}
static Q q_sub(Q a, Q b) { return q_add(a, (Q){-b.n, b.d}); }
static Q q_mul(Q a, Q b) {
    if (a.n == 0 || b.n == 0) return (Q){0, 1};
    i128 g1 = i128_gcd(a.n, b.d);
    i128 g2 = i128_gcd(b.n, a.d);
    return q_norm(i128_mul(a.n / g1, b.n / g2), i128_mul(a.d / g2, b.d / g1));
}
static Q q_div(Q a, Q b) {
    if (b.n == 0) die("q_div by zero");
    return q_mul(a, (Q){b.d, b.n});
}
static int q_cmp(Q a, Q b) {
    i128 lhs = i128_mul(a.n, b.d), rhs = i128_mul(b.n, a.d);
    return (lhs > rhs) - (lhs < rhs);
}
static int q_eq(Q a, Q b) { return a.n == b.n && a.d == b.d; }

/* ==================== Minimal self-contained JSON parser ==================== */

typedef enum { J_NULL, J_BOOL, J_INT, J_STR, J_ARR, J_OBJ } JType;
typedef struct JVal JVal;
struct JVal {
    JType type;
    int64_t ival;
    char *sval;
    JVal **items;
    char **keys;
    size_t len, cap;
};

static const char *jp_skip(const char *p) {
    while (*p && (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r')) p++;
    return p;
}

static JVal *jp_parse(const char **pp);

static char *jp_str(const char **pp) {
    const char *p = jp_skip(*pp);
    if (*p != '"') die("JSON expected string");
    p++;
    const char *start = p;
    while (*p && *p != '"') {
        if (*p == '\\') { p++; if (!*p) die("JSON bad escape"); }
        p++;
    }
    if (*p != '"') die("JSON unterminated string");
    size_t n = (size_t)(p - start);
    char *s = malloc(n + 1);
    if (!s) die("oom");
    memcpy(s, start, n);
    s[n] = '\0';
    *pp = p + 1;
    return s;
}

static JVal *jp_parse(const char **pp) {
    const char *p = jp_skip(*pp);
    JVal *v = calloc(1, sizeof(JVal));
    if (!v) die("oom");
    if (*p == '"') {
        v->type = J_STR;
        v->sval = jp_str(&p);
    } else if (*p == '[') {
        v->type = J_ARR;
        p = jp_skip(p + 1);
        if (*p != ']') {
            for (;;) {
                if (v->len == v->cap) {
                    v->cap = v->cap ? v->cap * 2 : 8;
                    v->items = realloc(v->items, v->cap * sizeof(JVal *));
                }
                v->items[v->len++] = jp_parse(&p);
                p = jp_skip(p);
                if (*p == ',') { p++; continue; }
                if (*p == ']') break;
                die("JSON bad array");
            }
        }
        p++;
    } else if (*p == '{') {
        v->type = J_OBJ;
        p = jp_skip(p + 1);
        if (*p != '}') {
            for (;;) {
                if (v->len == v->cap) {
                    v->cap = v->cap ? v->cap * 2 : 8;
                    v->keys = realloc(v->keys, v->cap * sizeof(char *));
                    v->items = realloc(v->items, v->cap * sizeof(JVal *));
                }
                v->keys[v->len] = jp_str(&p);
                p = jp_skip(p);
                if (*p != ':') die("JSON expected :");
                p++;
                v->items[v->len] = jp_parse(&p);
                v->len++;
                p = jp_skip(p);
                if (*p == ',') { p++; continue; }
                if (*p == '}') break;
                die("JSON bad object");
            }
        }
        p++;
    } else if (*p == '-' || isdigit((unsigned char)*p)) {
        v->type = J_INT;
        int neg = 0;
        if (*p == '-') { neg = 1; p++; }
        if (!isdigit((unsigned char)*p)) die("JSON bad int");
        int64_t x = 0;
        while (isdigit((unsigned char)*p)) {
            x = x * 10 + (*p - '0');
            p++;
        }
        if (*p == '.' || *p == 'e' || *p == 'E') die("JSON floats forbidden in exact cert");
        v->ival = neg ? -x : x;
    } else if (strncmp(p, "true", 4) == 0) {
        v->type = J_BOOL; v->ival = 1; p += 4;
    } else if (strncmp(p, "false", 5) == 0) {
        v->type = J_BOOL; v->ival = 0; p += 5;
    } else if (strncmp(p, "null", 4) == 0) {
        v->type = J_NULL; p += 4;
    } else {
        die("JSON unexpected token");
    }
    *pp = p;
    return v;
}

static void j_free(JVal *v) {
    if (!v) return;
    free(v->sval);
    for (size_t i = 0; i < v->len; i++) {
        if (v->keys) free(v->keys[i]);
        j_free(v->items[i]);
    }
    free(v->keys);
    free(v->items);
    free(v);
}

static JVal *j_get(const JVal *obj, const char *key) {
    if (!obj || obj->type != J_OBJ) die("j_get non-object");
    for (size_t i = 0; i < obj->len; i++)
        if (strcmp(obj->keys[i], key) == 0) return obj->items[i];
    return NULL;
}

static JVal *j_req(const JVal *obj, const char *key) {
    JVal *v = j_get(obj, key);
    if (!v) { fprintf(stderr, "Missing JSON key: %s\n", key); exit(1); }
    return v;
}

static Q j_frac(const JVal *v) {
    if (!v || v->type != J_ARR || v->len != 2 ||
        v->items[0]->type != J_INT || v->items[1]->type != J_INT)
        die("bad fraction pair");
    if (v->items[1]->ival <= 0) die("non-positive fraction denom");
    return q_norm(v->items[0]->ival, v->items[1]->ival);
}

static JVal *load_json_file(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { fprintf(stderr, "Cannot open %s\n", path); exit(1); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *buf = malloc((size_t)sz + 1);
    if (!buf) die("oom");
    if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) die("fread");
    buf[sz] = '\0';
    fclose(f);
    const char *p = buf;
    JVal *root = jp_parse(&p);
    p = jp_skip(p);
    if (*p != '\0') die("trailing garbage in JSON");
    free(buf);
    return root;
}

/* ==================== Exact linear algebra & Fincke-Pohst ==================== */

static i128 det_bareiss(int n, const i128 A_in[MAX_DIM][MAX_DIM]) {
    i128 A[MAX_DIM][MAX_DIM];
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) A[i][j] = A_in[i][j];
    int sign = 1;
    i128 prev = 1;
    for (int k = 0; k < n; k++) {
        int piv = -1;
        for (int r = k; r < n; r++) if (A[r][k] != 0) { piv = r; break; }
        if (piv < 0) return 0;
        if (piv != k) {
            sign = -sign;
            for (int c = k; c < n; c++) { i128 t = A[k][c]; A[k][c] = A[piv][c]; A[piv][c] = t; }
        }
        i128 pk = A[k][k];
        for (int i = k + 1; i < n; i++) {
            for (int j = k + 1; j < n; j++) {
                i128 num = i128_sub(i128_mul(A[i][j], pk), i128_mul(A[i][k], A[k][j]));
                if (num % prev != 0) die("Bareiss inexact division");
                A[i][j] = num / prev;
            }
            A[i][k] = 0;
        }
        prev = pk;
    }
    return sign * A[n - 1][n - 1];
}

/* Exact LDL^T on symmetric Q matrix G[n][n]; asserts SPD and verifies reconstruction. */
static void exact_ldl(int n, const Q G[MAX_DIM][MAX_DIM], Q L[MAX_DIM][MAX_DIM], Q D[MAX_DIM]) {
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (!q_eq(G[i][j], G[j][i])) die("Gram matrix not symmetric");
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) L[i][j] = (i == j) ? q_int(1) : q_int(0);
    for (int j = 0; j < n; j++) {
        Q s = G[j][j];
        for (int k = 0; k < j; k++)
            s = q_sub(s, q_mul(q_mul(L[j][k], L[j][k]), D[k]));
        if (s.n <= 0) die("Gram matrix not positive definite");
        D[j] = s;
        for (int i = j + 1; i < n; i++) {
            Q num = G[i][j];
            for (int k = 0; k < j; k++)
                num = q_sub(num, q_mul(q_mul(L[i][k], L[j][k]), D[k]));
            L[i][j] = q_div(num, s);
        }
    }
    /* Reconstruction cross-check */
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < n; j++) {
            Q v = q_int(0);
            int lim = i < j ? i : j;
            for (int k = 0; k <= lim; k++)
                v = q_add(v, q_mul(q_mul(L[i][k], D[k]), L[j][k]));
            if (!q_eq(v, G[i][j])) die("LDL reconstruction mismatch");
        }
    }
}

typedef struct {
    int n;
    int exclude_zero;
    Q L[MAX_DIM][MAX_DIM];
    Q D[MAX_DIM];
    Q c[MAX_DIM];
    Q r2;
    int y[MAX_DIM];
    int (*out)[MAX_DIM];
    Q *out_d2;
    int count;
    int cap;
} FPEnumQ;

static void fp_dfs(FPEnumQ *e, int i, Q rem) {
    /* ctr = c[i] - sum_{k>i} L[k][i] * (y[k] - c[k]) */
    Q ctr = e->c[i];
    for (int k = i + 1; k < e->n; k++) {
        Q diff = q_sub(q_int(e->y[k]), e->c[k]);
        ctr = q_sub(ctr, q_mul(e->L[k][i], diff));
    }
    /* Need D[i] * (y_i - ctr)^2 <= rem  <=>  (ctr.d * y_i - ctr.n)^2 <= floor(ctr.d^2 * (rem / D[i])) */
    Q bound_q = q_div(rem, e->D[i]);
    if (bound_q.n < 0) return;
    i128 B = ctr.d;
    i128 rhs = i128_mul(i128_mul(B, B), bound_q.n) / bound_q.d;
    i128 M = i128_isqrt(rhs);
    i128 lo = ceil_div(i128_sub(ctr.n, M), B);
    i128 hi = floor_div(i128_add(ctr.n, M), B);
    for (i128 v = lo; v <= hi; v++) {
        Q diff = q_sub(q_int(v), ctr);
        Q term = q_mul(e->D[i], q_mul(diff, diff));
        Q nrem = q_sub(rem, term);
        if (nrem.n < 0) continue;
        e->y[i] = (int)v;
        if (i == 0) {
            int nz = 0;
            for (int k = 0; k < e->n; k++) if (e->y[k] != 0) { nz = 1; break; }
            if (!e->exclude_zero || nz) {
                if (e->count >= e->cap) die("FP output cap exceeded");
                memcpy(e->out[e->count], e->y, (size_t)e->n * sizeof(int));
                e->out_d2[e->count] = q_sub(e->r2, nrem);
                e->count++;
            }
        } else {
            fp_dfs(e, i - 1, nrem);
        }
    }
    e->y[i] = 0;
}

static int fp_sphere_q(int n, const Q G[MAX_DIM][MAX_DIM], const Q c[MAX_DIM], Q r2,
                       int exclude_zero, int (*out)[MAX_DIM], Q *out_d2, int cap) {
    FPEnumQ e;
    memset(&e, 0, sizeof(e));
    e.n = n;
    e.exclude_zero = exclude_zero;
    exact_ldl(n, G, e.L, e.D);
    for (int i = 0; i < n; i++) e.c[i] = c[i];
    e.r2 = r2;
    e.out = out;
    e.out_d2 = out_d2;
    e.cap = cap;
    fp_dfs(&e, n - 1, r2);
    return e.count;
}

/* ==================== Independent forward & reverse placing triangulation ==================== */

static i128 orient_pts(int n, const int pts[MAX_PTS][MAX_DIM], const int f[MAX_DIM], const int p[MAX_DIM]) {
    i128 M[MAX_DIM][MAX_DIM];
    for (int i = 0; i < n - 1; i++)
        for (int j = 0; j < n; j++)
            M[i][j] = (i128)(pts[f[i + 1]][j] - pts[f[0]][j]);
    for (int j = 0; j < n; j++)
        M[n - 1][j] = (i128)(p[j] - pts[f[0]][j]);
    return det_bareiss(n, M);
}

static int affrank_pts(int n, const int pts[MAX_PTS][MAX_DIM], const int idx[], int k) {
    if (k <= 1) return 0;
    int r = k - 1;
    i128 M[MAX_DIM + 1][MAX_DIM];
    for (int i = 0; i < r; i++)
        for (int j = 0; j < n; j++)
            M[i][j] = (i128)(pts[idx[i + 1]][j] - pts[idx[0]][j]);
    int row = 0;
    for (int col = 0; col < n && row < r; col++) {
        int piv = -1;
        for (int i = row; i < r; i++) if (M[i][col] != 0) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != row) {
            for (int j = col; j < n; j++) { i128 t = M[row][j]; M[row][j] = M[piv][j]; M[piv][j] = t; }
        }
        for (int i = row + 1; i < r; i++) {
            if (M[i][col] == 0) continue;
            i128 g0 = i128_gcd(M[row][col], M[i][col]);
            i128 a = M[row][col] / g0, b = M[i][col] / g0;
            i128 rg = 0;
            for (int j = col; j < n; j++) {
                M[i][j] = i128_sub(i128_mul(M[i][j], a), i128_mul(M[row][j], b));
                if (M[i][j] != 0) rg = (rg == 0) ? i128_abs(M[i][j]) : i128_gcd(rg, M[i][j]);
            }
            if (rg > 1) for (int j = col; j < n; j++) M[i][j] /= rg;
        }
        row++;
    }
    return row;
}

typedef struct { uint32_t mask; int face[MAX_DIM]; int opp_pos; } FaceRec;
static int face_cmp_mask(const void *a, const void *b) {
    uint32_t ma = ((const FaceRec *)a)->mask, mb = ((const FaceRec *)b)->mask;
    return (ma > mb) - (ma < mb);
}

static i128 placing_vol_certified(int n, const int pts[MAX_PTS][MAX_DIM], int m, int reverse_order) {
    if (m < n + 1 || m > MAX_PTS) die("bad vertex count in cell");
    if (m == n + 1) {
        i128 M[MAX_DIM][MAX_DIM];
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                M[i][j] = (i128)(pts[i + 1][j] - pts[0][j]);
        i128 d = i128_abs(det_bareiss(n, M));
        if (d == 0) die("degenerate simplex");
        return d;
    }
    int order[MAX_PTS];
    for (int i = 0; i < m; i++) order[i] = reverse_order ? (m - 1 - i) : i;
    int S[MAX_DIM + 1], sn = 1, in_S[MAX_PTS] = {0};
    S[0] = order[0]; in_S[S[0]] = 1;
    for (int k = 1; k < m && sn < n + 1; k++) {
        S[sn] = order[k];
        if (affrank_pts(n, pts, S, sn + 1) == sn) { in_S[order[k]] = 1; sn++; }
    }
    if (sn != n + 1) die("non-simplex cell affine rank < n");

    int (*simps)[MAX_DIM + 1] = malloc(MAX_SIMP * sizeof(*simps));
    FaceRec *bnd = malloc(MAX_FACES * sizeof(FaceRec));
    FaceRec *vis = malloc(MAX_FACES * sizeof(FaceRec));
    FaceRec *allf = malloc(MAX_FACES * sizeof(FaceRec));
    if (!simps || !bnd || !vis || !allf) die("oom");
    int n_simp = 1, n_bnd = 0;
    memcpy(simps[0], S, (size_t)(n + 1) * sizeof(int));

    #define TOGGLE_F(F_ARR, OPP_IDX) do { \
        int _f[MAX_DIM]; memcpy(_f, (F_ARR), (size_t)n * sizeof(int)); \
        for (int _a = 1; _a < n; _a++) { \
            int _v = _f[_a], _b = _a - 1; \
            while (_b >= 0 && _f[_b] > _v) { _f[_b + 1] = _f[_b]; _b--; } \
            _f[_b + 1] = _v; \
        } \
        uint32_t _mask = 0; \
        for (int _a = 0; _a < n; _a++) _mask |= (1u << _f[_a]); \
        int _found = -1; \
        for (int _a = 0; _a < n_bnd; _a++) if (bnd[_a].mask == _mask) { _found = _a; break; } \
        if (_found >= 0) { bnd[_found] = bnd[--n_bnd]; } \
        else { \
            if (n_bnd >= MAX_FACES) die("MAX_FACES"); \
            i128 _o = orient_pts(n, pts, _f, pts[OPP_IDX]); \
            if (_o == 0) die("degenerate face in placing"); \
            bnd[n_bnd].mask = _mask; memcpy(bnd[n_bnd].face, _f, (size_t)n * sizeof(int)); \
            bnd[n_bnd].opp_pos = (_o > 0); n_bnd++; \
        } \
    } while (0)

    for (int k = 0; k < n + 1; k++) {
        int f[MAX_DIM], fi = 0;
        for (int j = 0; j < n + 1; j++) if (j != k) f[fi++] = S[j];
        TOGGLE_F(f, S[k]);
    }
    for (int idx = 0; idx < m; idx++) {
        int p = order[idx];
        if (in_S[p]) continue;
        int n_vis = 0, wi = 0;
        for (int b = 0; b < n_bnd; b++) {
            i128 o = orient_pts(n, pts, bnd[b].face, pts[p]);
            if (o != 0 && (o > 0) != bnd[b].opp_pos) vis[n_vis++] = bnd[b];
            else bnd[wi++] = bnd[b];
        }
        n_bnd = wi;
        if (n_vis == 0) die("vertex not in convex position");
        for (int v = 0; v < n_vis; v++) {
            if (n_simp >= MAX_SIMP) die("MAX_SIMP");
            for (int j = 0; j < n; j++) simps[n_simp][j] = vis[v].face[j];
            simps[n_simp][n] = p;
            n_simp++;
        }
        for (int v = 0; v < n_vis; v++) {
            for (int q = 0; q < n; q++) {
                int sub[MAX_DIM], si = 0;
                for (int j = 0; j < n; j++) if (j != q) sub[si++] = vis[v].face[j];
                sub[n - 1] = p;
                TOGGLE_F(sub, vis[v].face[q]);
            }
        }
    }
    #undef TOGGLE_F

    /* Self-certifying integral-current check + degree-1 barycenter separation */
    i128 vol_sum = 0;
    int af = 0;
    int bary0[MAX_DIM] = {0};
    for (int t = 0; t < n_simp; t++) {
        int sv[MAX_DIM + 1];
        memcpy(sv, simps[t], (size_t)(n + 1) * sizeof(int));
        for (int a = 1; a < n + 1; a++) {
            int v = sv[a], b = a - 1;
            while (b >= 0 && sv[b] > v) { sv[b + 1] = sv[b]; b--; }
            sv[b + 1] = v;
        }
        memcpy(simps[t], sv, (size_t)(n + 1) * sizeof(int));
        i128 M[MAX_DIM][MAX_DIM];
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                M[i][j] = (i128)(pts[sv[i + 1]][j] - pts[sv[0]][j]);
        i128 d = i128_abs(det_bareiss(n, M));
        if (d == 0) die("zero-volume simplex");
        vol_sum = i128_add(vol_sum, d);
        if (t == 0) {
            for (int j = 0; j < n; j++) {
                int s = 0;
                for (int k = 0; k < n + 1; k++) s += pts[sv[k]][j];
                bary0[j] = s;
            }
        }
        for (int k = 0; k < n + 1; k++) {
            int f[MAX_DIM], fi = 0; uint32_t mask = 0;
            for (int j = 0; j < n + 1; j++) if (j != k) { f[fi++] = sv[j]; mask |= (1u << sv[j]); }
            i128 o = orient_pts(n, pts, f, pts[sv[k]]);
            if (o == 0) die("deg simplex face");
            if (af >= MAX_FACES) die("MAX_FACES cert");
            allf[af].mask = mask; memcpy(allf[af].face, f, (size_t)n * sizeof(int));
            allf[af].opp_pos = (o > 0);
            af++;
        }
    }
    qsort(allf, (size_t)af, sizeof(FaceRec), face_cmp_mask);
    int i = 0;
    while (i < af) {
        int j = i + 1;
        while (j < af && allf[j].mask == allf[i].mask) j++;
        if (j - i == 2) {
            if (allf[i].opp_pos == allf[i + 1].opp_pos) die("interior face does not cancel");
        } else if (j - i == 1) {
            for (int p = 0; p < m; p++) {
                if (allf[i].mask & (1u << p)) continue;
                i128 o = orient_pts(n, pts, allf[i].face, pts[p]);
                if (o != 0 && (o > 0) != allf[i].opp_pos) die("boundary face not supporting");
            }
        } else {
            die("face multiplicity >= 3");
        }
        i = j;
    }
    /* Degree-1 check: bary0 (scaled by n+1) strictly outside every simps[t] for t >= 1 */
    for (int t = 1; t < n_simp; t++) {
        int out_flag = 0;
        for (int k = 0; k < n + 1; k++) {
            int f[MAX_DIM], fi = 0;
            for (int j = 0; j < n + 1; j++) if (j != k) f[fi++] = simps[t][j];
            i128 o_opp = orient_pts(n, pts, f, pts[simps[t][k]]);
            /* Scaled orient(f, bary0/(n+1)): row n-1 is bary0 - (n+1)*pts[f[0]] */
            i128 M[MAX_DIM][MAX_DIM];
            for (int r = 0; r < n - 1; r++)
                for (int c = 0; c < n; c++)
                    M[r][c] = (i128)(pts[f[r + 1]][c] - pts[f[0]][c]);
            for (int c = 0; c < n; c++)
                M[n - 1][c] = (i128)(bary0[c] - (n + 1) * pts[f[0]][c]);
            i128 o_b = det_bareiss(n, M);
            if (o_b != 0 && ((o_b > 0) != (o_opp > 0))) { out_flag = 1; break; }
        }
        if (!out_flag) die("barycenter of T_0 not separated from T_t");
    }

    free(simps); free(bnd); free(vis); free(allf);
    return vol_sum;
}

/* ==================== Exact orbit BFS mod D in C ==================== */

typedef struct {
    int D;
    int v[MAX_DIM];
} TorusKey;

static int tkey_cmp(int n, const TorusKey *a, const TorusKey *b) {
    if (a->D != b->D) return (a->D > b->D) - (a->D < b->D);
    for (int i = 0; i < n; i++)
        if (a->v[i] != b->v[i]) return (a->v[i] > b->v[i]) - (a->v[i] < b->v[i]);
    return 0;
}

static TorusKey canonical_tkey(int n, const Q c[MAX_DIM]) {
    i128 D = 1;
    Q fr[MAX_DIM];
    for (int i = 0; i < n; i++) {
        i128 fl = floor_div(c[i].n, c[i].d);
        fr[i] = q_sub(c[i], q_int(fl));
        D = i128_lcm(D, fr[i].d);
    }
    TorusKey tk;
    i128 g = D;
    for (int i = 0; i < n; i++) {
        i128 num = i128_mul(fr[i].n, D / fr[i].d) % D;
        if (num < 0) num += D;
        tk.v[i] = (int)num;
        g = i128_gcd(g, num);
    }
    tk.D = (int)(D / g);
    for (int i = 0; i < n; i++) tk.v[i] = (int)(tk.v[i] / g);
    return tk;
}

/* Open-addressed hash set for orbit BFS */
typedef struct {
    int n;
    size_t cap, count;
    int (*slots)[MAX_DIM];
    uint8_t *used;
} VecSet;

static uint64_t hash_vec(int n, const int v[MAX_DIM]) {
    uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < n; i++) {
        h ^= (uint64_t)(uint32_t)v[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static void vset_init(VecSet *s, int n, size_t cap) {
    s->n = n; s->cap = cap; s->count = 0;
    s->slots = calloc(cap, sizeof(*s->slots));
    s->used = calloc(cap, 1);
    if (!s->slots || !s->used) die("oom vset");
}

static void vset_free(VecSet *s) { free(s->slots); free(s->used); }

static int vset_insert(VecSet *s, const int v[MAX_DIM]) {
    if (s->count * 2 >= s->cap) {
        size_t ncap = s->cap * 2;
        VecSet ns;
        vset_init(&ns, s->n, ncap);
        for (size_t i = 0; i < s->cap; i++)
            if (s->used[i]) vset_insert(&ns, s->slots[i]);
        vset_free(s);
        *s = ns;
    }
    size_t mask = s->cap - 1;
    size_t idx = (size_t)hash_vec(s->n, v) & mask;
    while (s->used[idx]) {
        if (memcmp(s->slots[idx], v, (size_t)s->n * sizeof(int)) == 0) return 0;
        idx = (idx + 1) & mask;
    }
    s->used[idx] = 1;
    memcpy(s->slots[idx], v, (size_t)s->n * sizeof(int));
    s->count++;
    return 1;
}

static int orbit_bfs_c(int n, TorusKey start, int n_gens, const int gens[MAX_GENS][MAX_DIM][MAX_DIM], TorusKey *min_out) {
    int D = start.D;
    VecSet seen;
    vset_init(&seen, n, 1024);
    size_t qcap = 1024, qh = 0, qt = 0;
    int (*queue)[MAX_DIM] = malloc(qcap * sizeof(*queue));
    if (!queue) die("oom queue");

    vset_insert(&seen, start.v);
    memcpy(queue[qt++], start.v, (size_t)n * sizeof(int));
    TorusKey best = start;

    while (qh < qt) {
        int cur[MAX_DIM];
        memcpy(cur, queue[qh++], (size_t)n * sizeof(int));
        for (int g = 0; g < n_gens; g++) {
            int nxt[MAX_DIM];
            for (int i = 0; i < n; i++) {
                int64_t s = 0;
                for (int j = 0; j < n; j++) s += (int64_t)gens[g][i][j] * cur[j];
                int r = (int)(s % D);
                if (r < 0) r += D;
                nxt[i] = r;
            }
            if (vset_insert(&seen, nxt)) {
                TorusKey cand; cand.D = D; memcpy(cand.v, nxt, (size_t)n * sizeof(int));
                if (tkey_cmp(n, &cand, &best) < 0) best = cand;
                if (qt == qcap) {
                    qcap *= 2;
                    queue = realloc(queue, qcap * sizeof(*queue));
                    if (!queue) die("oom queue grow");
                }
                memcpy(queue[qt++], nxt, (size_t)n * sizeof(int));
            }
        }
    }
    int sz = (int)seen.count;
    *min_out = best;
    free(queue);
    vset_free(&seen);
    return sz;
}

/* ==================== Exact Delaunay tiling verification ==================== */

static Q verify_delaunay_section(int dim, const Q G[MAX_DIM][MAX_DIM], const JVal *gens_j, const JVal *orbits_j,
                                 int *n_classes_out, int check_e8_deep_mod2) {
    int n_gens = (int)gens_j->len;
    if (n_gens <= 0 || n_gens > MAX_GENS) die("bad n_gens");
    int gens[MAX_GENS][MAX_DIM][MAX_DIM];
    for (int g = 0; g < n_gens; g++) {
        const JVal *gm = gens_j->items[g];
        if ((int)gm->len != dim) die("gen rows");
        i128 M[MAX_DIM][MAX_DIM];
        for (int i = 0; i < dim; i++) {
            if ((int)gm->items[i]->len != dim) die("gen cols");
            for (int j = 0; j < dim; j++) {
                gens[g][i][j] = (int)gm->items[i]->items[j]->ival;
                M[i][j] = gens[g][i][j];
            }
        }
        if (i128_abs(det_bareiss(dim, M)) != 1) die("generator not unimodular");
        /* Check g^T G g == G */
        for (int i = 0; i < dim; i++) {
            for (int j = 0; j < dim; j++) {
                Q s = q_int(0);
                for (int a = 0; a < dim; a++)
                    for (int b = 0; b < dim; b++)
                        if (gens[g][a][i] != 0 && gens[g][b][j] != 0)
                            s = q_add(s, q_mul(q_int((i128)gens[g][a][i] * gens[g][b][j]), G[a][b]));
                if (!q_eq(s, G[i][j])) die("generator does not preserve G");
            }
        }
    }

    int n_orb = (int)orbits_j->len;
    if (n_orb <= 0 || n_orb > MAX_ORBITS) die("bad n_orbits");
    TorusKey seen_keys[MAX_ORBITS];
    int n_seen = 0;
    i128 total_vol = 0;
    int total_classes = 0;
    Q max_r2 = q_int(0);

    int (*sph_pts)[MAX_DIM] = malloc(256 * sizeof(*sph_pts));
    Q *sph_d2 = malloc(256 * sizeof(Q));

    for (int o = 0; o < n_orb; o++) {
        const JVal *orb = orbits_j->items[o];
        const JVal *cj = j_req(orb, "c");
        Q c[MAX_DIM];
        if ((int)cj->len != dim) die("bad c len");
        for (int i = 0; i < dim; i++) c[i] = j_frac(cj->items[i]);
        Q r2 = j_frac(j_req(orb, "r2"));
        if (r2.n <= 0) die("non-positive r2");
        int osz_claimed = (int)j_req(orb, "osz")->ival;

        TorusKey tk = canonical_tkey(dim, c), mk;
        int osz = orbit_bfs_c(dim, tk, n_gens, gens, &mk);
        if (osz != osz_claimed) die("orbit size mismatch");
        for (int k = 0; k < n_seen; k++)
            if (tkey_cmp(dim, &seen_keys[k], &mk) == 0) die("duplicate orbit key");
        seen_keys[n_seen++] = mk;

        if (check_e8_deep_mod2 && q_eq(r2, q_int(1))) {
            if (2 % tk.D != 0) die("E8 deep hole not in (1/2) E8");
        }

        const JVal *pts_j = j_req(orb, "pts");
        int m = (int)pts_j->len;
        if (m < dim + 1 || m > MAX_PTS) die("bad pts count");
        int pts[MAX_PTS][MAX_DIM];
        for (int i = 0; i < m; i++)
            for (int j = 0; j < dim; j++)
                pts[i][j] = (int)pts_j->items[i]->items[j]->ival;

        /* Exact empty-sphere check via exact Fincke-Pohst */
        int n_sph = fp_sphere_q(dim, G, c, r2, 0, sph_pts, sph_d2, 256);
        if (n_sph != m) die("cospherical point count mismatch");
        for (int i = 0; i < n_sph; i++) {
            if (!q_eq(sph_d2[i], r2)) die("interior lattice point inside Delaunay sphere");
            int found = 0;
            for (int k = 0; k < m; k++)
                if (memcmp(sph_pts[i], pts[k], (size_t)dim * sizeof(int)) == 0) { found = 1; break; }
            if (!found) die("cospherical point missing from pts");
        }

        /* Independently compute exact volume via BOTH forward AND reverse placing triangulations */
        i128 vol_fwd = placing_vol_certified(dim, pts, m, 0);
        if (m > dim + 1) {
            i128 vol_rev = placing_vol_certified(dim, pts, m, 1);
            if (vol_fwd != vol_rev) die("forward vs reverse placing triangulation mismatch");
        }
        total_vol = i128_add(total_vol, i128_mul(osz, vol_fwd));
        total_classes += osz;
        if (q_cmp(r2, max_r2) > 0) max_r2 = r2;
    }

    free(sph_pts);
    free(sph_d2);

    i128 fact = 1;
    for (int k = 2; k <= dim; k++) fact *= k;
    if (total_vol != fact) die("Delaunay volume sum != dim!");
    *n_classes_out = total_classes;
    return max_r2;
}

/* ==================== E8 reference basis, distances, and separation ==================== */

static Q B_E8[8][8];
static Q G0_E8[8][8];

static void init_e8(void) {
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++) B_E8[i][j] = q_int(0);
    B_E8[0][0] = q_int(2);
    for (int i = 1; i <= 6; i++) { B_E8[i][i - 1] = q_int(-1); B_E8[i][i] = q_int(1); }
    for (int j = 0; j < 8; j++) B_E8[7][j] = (Q){1, 2};
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++) {
            Q s = q_int(0);
            for (int m = 0; m < 8; m++) s = q_add(s, q_mul(B_E8[i][m], B_E8[j][m]));
            G0_E8[i][j] = s;
        }
}

static Q exact_dist2_half_E8_c(const Q v[8]) {
    /* Solve G0_E8 * c = B_E8 * (2v) */
    Q M[8][9];
    for (int i = 0; i < 8; i++) {
        for (int j = 0; j < 8; j++) M[i][j] = G0_E8[i][j];
        Q rhs = q_int(0);
        for (int m = 0; m < 8; m++) rhs = q_add(rhs, q_mul(B_E8[i][m], q_mul(q_int(2), v[m])));
        M[i][8] = rhs;
    }
    for (int col = 0; col < 8; col++) {
        int piv = -1;
        for (int r = col; r < 8; r++) if (M[r][col].n != 0) { piv = r; break; }
        if (piv < 0) die("singular G0");
        if (piv != col)
            for (int j = col; j <= 8; j++) { Q t = M[col][j]; M[col][j] = M[piv][j]; M[piv][j] = t; }
        Q pv = M[col][col];
        for (int j = col; j <= 8; j++) M[col][j] = q_div(M[col][j], pv);
        for (int r = 0; r < 8; r++) {
            if (r == col || M[r][col].n == 0) continue;
            Q f = M[r][col];
            for (int j = col; j <= 8; j++) M[r][j] = q_sub(M[r][j], q_mul(f, M[col][j]));
        }
    }
    Q c_b[MAX_DIM];
    for (int i = 0; i < 8; i++) c_b[i] = M[i][8];
    Q G0_pad[MAX_DIM][MAX_DIM];
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++) G0_pad[i][j] = G0_E8[i][j];

    int (*pts)[MAX_DIM] = malloc(128 * sizeof(*pts));
    Q *d2s = malloc(128 * sizeof(Q));
    int cnt = fp_sphere_q(8, G0_pad, c_b, q_int(1), 0, pts, d2s, 128);
    if (cnt <= 0) die("E8 covering radius check failed");
    Q best = d2s[0];
    for (int i = 1; i < cnt; i++) if (q_cmp(d2s[i], best) < 0) best = d2s[i];
    free(pts); free(d2s);
    return q_div(best, q_int(4));
}

static void check_sheared_e8_gram_c(int dim_b, const Q G[MAX_DIM][MAX_DIM],
                                    const Q C_R8[4][8], const Q G_B[4][4]) {
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++)
            if (!q_eq(G[i][j], G0_E8[i][j])) die("E8 block mismatch");
    for (int i = 0; i < 8; i++)
        for (int k = 0; k < dim_b; k++) {
            Q exp = q_int(0);
            for (int m = 0; m < 8; m++) exp = q_add(exp, q_mul(B_E8[i][m], C_R8[k][m]));
            if (!q_eq(G[i][8 + k], exp) || !q_eq(G[8 + k][i], exp)) die("shear block mismatch");
        }
    for (int k = 0; k < dim_b; k++)
        for (int l = 0; l < dim_b; l++) {
            Q exp = G_B[k][l];
            for (int m = 0; m < 8; m++) exp = q_add(exp, q_mul(C_R8[k][m], C_R8[l][m]));
            if (!q_eq(G[8 + k][8 + l], exp)) die("base Gram mismatch");
        }
}

static void canon_sign(int dim, int z[MAX_DIM]) {
    for (int i = 0; i < dim; i++) {
        if (z[i] != 0) {
            if (z[i] < 0) for (int j = 0; j < dim; j++) z[j] = -z[j];
            return;
        }
    }
    die("zero vector canonicalized");
}

static int verify_separation_c(const JVal *cert, int dim, const Q G[MAX_DIM][MAX_DIM], Q U_4R2,
                               int64_t expected_colors, Q expected_ell, Q expected_Lw) {
    if ((int)j_req(cert, "dim")->ival != dim) die("dim mismatch against theorem");
    Q ell = j_frac(j_req(cert, "ell"));
    if (!q_eq(ell, expected_ell)) die("ell mismatch against theorem");
    int64_t colors = j_req(cert, "colors")->ival;
    if (colors != expected_colors) die("colors mismatch");
    Q Lw = j_frac(j_req(cert, "Lw"));
    if (!q_eq(Lw, expected_Lw)) die("Lw mismatch against theorem");
    Q W = j_frac(j_req(cert, "W_cutoff"));

    const JVal *Sj = j_req(cert, "S_cols");
    int S[MAX_DIM][MAX_DIM];
    i128 S128[MAX_DIM][MAX_DIM];
    if ((int)Sj->len != dim) die("S rows");
    for (int i = 0; i < dim; i++)
        for (int j = 0; j < dim; j++) {
            S[i][j] = (int)Sj->items[i]->items[j]->ival;
            S128[i][j] = S[i][j];
        }
    i128 detS = i128_abs(det_bareiss(dim, S128));
    if (detS != expected_colors) die("|det S| != colors");

    /* Strict interval inequality against theorem's expected_ell: Lw > expected_ell^2 * U */
    Q rhs_int = q_mul(q_mul(expected_ell, expected_ell), U_4R2);
    if (q_cmp(Lw, rhs_int) <= 0) die("Lw <= ell^2 * U");

    /* Cutoff check: W >= Lw + U and (W - Lw - U)^2 >= 4 * Lw * U */
    Q sum_lu = q_add(Lw, U_4R2);
    if (q_cmp(W, sum_lu) < 0) die("W < Lw + U");
    Q diff_w = q_sub(W, sum_lu);
    if (q_cmp(q_mul(diff_w, diff_w), q_mul(q_int(4), q_mul(Lw, U_4R2))) < 0) die("W cutoff too small");

    /* Build GS = S^T G S and clear common denominator D_G of G for fast integer dual checks */
    Q GS[MAX_DIM][MAX_DIM];
    i128 D_G = 1;
    for (int i = 0; i < dim; i++)
        for (int j = 0; j < dim; j++) D_G = i128_lcm(D_G, G[i][j].d);
    i128 G_int[MAX_DIM][MAX_DIM];
    for (int i = 0; i < dim; i++)
        for (int j = 0; j < dim; j++)
            G_int[i][j] = i128_mul(G[i][j].n, D_G / G[i][j].d);

    for (int i = 0; i < dim; i++)
        for (int j = 0; j < dim; j++) {
            i128 s = 0;
            for (int a = 0; a < dim; a++)
                for (int b = 0; b < dim; b++)
                    if (S[a][i] != 0 && S[b][j] != 0)
                        s = i128_add(s, i128_mul((i128)S[a][i] * S[b][j], G_int[a][b]));
            GS[i][j] = q_norm(s, D_G);
        }

    /* Exact Fincke-Pohst enumeration of ALL nonzero y in Z^dim with y^T GS y <= W */
    Q zero_c[MAX_DIM];
    for (int i = 0; i < dim; i++) zero_c[i] = q_int(0);
    int (*ys)[MAX_DIM] = malloc(MAX_WIN * sizeof(*ys));
    Q *yn2 = malloc(MAX_WIN * sizeof(Q));
    int ny = fp_sphere_q(dim, GS, zero_c, W, 1, ys, yn2, MAX_WIN);

    /* Deduplicate canonical +- pairs of z = S y */
    int (*win_z)[MAX_DIM] = malloc(MAX_WIN * sizeof(*win_z));
    int n_win = 0;
    for (int k = 0; k < ny; k++) {
        int z[MAX_DIM];
        for (int i = 0; i < dim; i++) {
            int64_t s = 0;
            for (int j = 0; j < dim; j++) s += (int64_t)S[i][j] * ys[k][j];
            z[i] = (int)s;
        }
        canon_sign(dim, z);
        int dup = 0;
        for (int u = 0; u < n_win; u++)
            if (memcmp(win_z[u], z, (size_t)dim * sizeof(int)) == 0) { dup = 1; break; }
        if (!dup) {
            if (n_win >= MAX_WIN) die("MAX_WIN exceeded");
            memcpy(win_z[n_win++], z, (size_t)dim * sizeof(int));
        }
    }
    free(ys); free(yn2);

    /* Parse all dcerts and verify every window vector is covered and satisfies D(z)^2 >= Lw */
    const JVal *dc = j_req(cert, "dcerts");
    int n_dc = (int)dc->len;
    int (*dc_z)[MAX_DIM] = malloc((size_t)(n_dc + 1) * sizeof(*dc_z));
    int *dc_sgn = malloc((size_t)(n_dc + 1) * sizeof(int));
    for (int k = 0; k < n_dc; k++) {
        const JVal *zj = j_req(dc->items[k], "z");
        if ((int)zj->len != dim) die("dcert z len");
        for (int i = 0; i < dim; i++) dc_z[k][i] = (int)zj->items[i]->ival;
        int sgn = 1;
        for (int i = 0; i < dim; i++) if (dc_z[k][i] != 0) { sgn = dc_z[k][i] < 0 ? -1 : 1; break; }
        dc_sgn[k] = sgn;
        canon_sign(dim, dc_z[k]);
    }

    for (int w_idx = 0; w_idx < n_win; w_idx++) {
        int found = -1;
        for (int k = 0; k < n_dc; k++)
            if (memcmp(dc_z[k], win_z[w_idx], (size_t)dim * sizeof(int)) == 0) { found = k; break; }
        if (found < 0) die("window vector missing from dcerts");

        const JVal *rec = dc->items[found];
        const JVal *hs_j = j_req(rec, "hs");
        const JVal *ls_j = j_req(rec, "lams");
        int nh = (int)hs_j->len;
        if (nh <= 0 || (int)ls_j->len != nh) die("bad hs/lams");

        Q lams[128];
        if (nh > 128) die("too many dual vectors");
        i128 D_lam = 1;
        for (int t = 0; t < nh; t++) {
            lams[t] = j_frac(ls_j->items[t]);
            if (lams[t].n <= 0) die("non-positive dual multiplier");
            D_lam = i128_lcm(D_lam, lams[t].d);
        }

        i128 w_vec[MAX_DIM] = {0};
        i128 gap = 0;
        int sgn = dc_sgn[found];
        for (int t = 0; t < nh; t++) {
            i128 li = i128_mul(lams[t].n, D_lam / lams[t].d);
            int h[MAX_DIM];
            for (int i = 0; i < dim; i++) h[i] = sgn * (int)hs_j->items[t]->items[i]->ival;
            i128 hz = 0, hh = 0;
            for (int i = 0; i < dim; i++) {
                if (h[i] == 0) continue;
                for (int j = 0; j < dim; j++) {
                    if (win_z[w_idx][j] != 0)
                        hz = i128_add(hz, i128_mul((i128)h[i] * win_z[w_idx][j], G_int[i][j]));
                    if (h[j] != 0)
                        hh = i128_add(hh, i128_mul((i128)h[i] * h[j], G_int[i][j]));
                }
                w_vec[i] = i128_add(w_vec[i], i128_mul(li, h[i]));
            }
            gap = i128_add(gap, i128_mul(li, i128_sub(hz, hh)));
        }
        if (gap <= 0) die("non-positive dual separation gap");
        i128 ww = 0;
        for (int i = 0; i < dim; i++) {
            if (w_vec[i] == 0) continue;
            for (int j = 0; j < dim; j++)
                if (w_vec[j] != 0)
                    ww = i128_add(ww, i128_mul(i128_mul(w_vec[i], w_vec[j]), G_int[i][j]));
        }
        if (ww <= 0) die("non-positive w^T G w");
        /* Bound is (gap / D_G)^2 / (ww / D_G) = gap^2 / (D_G * ww) >= Lw.n / Lw.d
         * Reduce gcd(gap, D_G) and gcd(gap, ww) before squaring to keep numbers small! */
        i128 lhs_n = gap, rhs_d = Lw.d;
        i128 rhs_n = Lw.n, lhs_d1 = D_G, lhs_d2 = ww;
        /* Check (gap * gap * Lw.d) >= (Lw.n * D_G * ww) using reduced Q */
        Q bnd = q_mul(q_norm(lhs_n, lhs_d1), q_norm(lhs_n, lhs_d2));
        (void)rhs_d; (void)rhs_n;
        if (q_cmp(bnd, Lw) < 0) die("dual separation bound < Lw");
    }

    free(win_z); free(dc_z); free(dc_sgn);
    return n_win;
}

static void load_gram(const JVal *G_j, int dim, Q G[MAX_DIM][MAX_DIM]) {
    if ((int)G_j->len != dim) die("Gram rows");
    for (int i = 0; i < dim; i++) {
        if ((int)G_j->items[i]->len != dim) die("Gram cols");
        for (int j = 0; j < dim; j++) G[i][j] = j_frac(G_j->items[i]->items[j]);
    }
    Q L[MAX_DIM][MAX_DIM], D[MAX_DIM];
    exact_ldl(dim, G, L, D);
}

int main(int argc, char **argv) {
    const char *cdir = (argc >= 2) ? argv[1] : "../certs";
    init_e8();
    char path[1024];
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    /* 1. Verify E8 2-orbit Delaunay tiling (Lemma B) */
    snprintf(path, sizeof(path), "%s/cert_e8_delaunay.json", cdir);
    JVal *je8 = load_json_file(path);
    Q G0[MAX_DIM][MAX_DIM];
    const JVal *g0j = j_req(je8, "G0");
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++) {
            G0[i][j] = q_int(g0j->items[i]->items[j]->ival);
            if (!q_eq(G0[i][j], G0_E8[i][j])) die("E8 G0 mismatch");
        }
    int e8_classes = 0;
    Q e8_max = verify_delaunay_section(8, G0, j_req(je8, "gens"), j_req(je8, "orbits"), &e8_classes, 1);
    if (!q_eq(e8_max, q_int(1)) || e8_classes != 2055) die("E8 Delaunay mismatch");
    /* Verify non-deep orbit has r^2 = 8/9 */
    const JVal *e8_orbs = j_req(je8, "orbits");
    Q Rd2_e8 = q_int(1), Rs2_e8 = q_int(0);
    for (size_t i = 0; i < e8_orbs->len; i++) {
        Q r2 = j_frac(j_req(e8_orbs->items[i], "r2"));
        if (q_cmp(r2, Rd2_e8) < 0 && q_cmp(r2, Rs2_e8) > 0) Rs2_e8 = r2;
    }
    if (!q_eq(Rs2_e8, (Q){8, 9})) die("E8 Rs2 != 8/9");
    j_free(je8);
    printf("C-INDEP: E8 Delaunay verified (2 orbits, 2055 classes, Rd2=1, Rs2=8/9, vol=8!)\n");

    /* 2. Verify chi(R^9, [1, 2]) <= 327,680 */
    snprintf(path, sizeof(path), "%s/cert_d9_ell2_k327680.json", cdir);
    JVal *j9 = load_json_file(path);
    Q G9[MAX_DIM][MAX_DIM];
    load_gram(j_req(j9, "G_frac"), 9, G9);
    Q C9[4][8], GB9[4][4];
    const JVal *c9j = j_req(j9, "C_R8");
    for (int m = 0; m < 8; m++) C9[0][m] = j_frac(c9j->items[0]->items[m]);
    Q tau2 = j_frac(j_req(j9, "tau2"));
    if (tau2.n <= 0) die("d9 tau2 <= 0");
    GB9[0][0] = tau2;
    check_sheared_e8_gram_c(1, G9, C9, GB9);
    Q d2_9 = exact_dist2_half_E8_c(C9[0]);
    Q d2_9_c = j_frac(j_req(j9, "delta2"));
    if (q_cmp(d2_9, d2_9_c) < 0 || d2_9_c.n <= 0) die("d9 delta2 invalid");
    if (q_cmp(d2_9_c, tau2) > 0 || q_cmp(q_sub(Rd2_e8, Rs2_e8), tau2) > 0) die("d9 Lemma C hypothesis");
    Q t9_1 = q_add(Rs2_e8, q_div(q_mul(q_add(tau2, q_sub(Rd2_e8, Rs2_e8)), q_add(tau2, q_sub(Rd2_e8, Rs2_e8))), q_mul(q_int(4), tau2)));
    Q t9_2 = q_sub(q_add(Rd2_e8, q_div(tau2, q_int(4))), q_div(d2_9_c, q_int(4)));
    Q U9_calc = q_mul(q_int(4), q_cmp(t9_1, t9_2) >= 0 ? t9_1 : t9_2);
    Q U9 = j_frac(j_req(j9, "U_4R2"));
    if (q_cmp(U9, U9_calc) < 0) die("d9 U < Lemma C bound");
    int nw9 = verify_separation_c(j9, 9, G9, U9, 327680, q_int(2), q_int(18));
    j_free(j9);
    printf("C-INDEP: chi(R^9, [1, 2]) <= 327680 verified (window=%d pairs)\n", nw9);

    /* 3. Verify chi(R^12) <= 367,416 */
    snprintf(path, sizeof(path), "%s/cert_d12_k367416.json", cdir);
    JVal *j12 = load_json_file(path);
    Q G12[MAX_DIM][MAX_DIM];
    load_gram(j_req(j12, "G_frac"), 12, G12);
    Q C12[4][8], GB12[4][4];
    const JVal *c12j = j_req(j12, "C_R8");
    for (int i = 0; i < 4; i++)
        for (int m = 0; m < 8; m++) C12[i][m] = j_frac(c12j->items[i]->items[m]);
    Q c_sc = j_frac(j_req(j12, "c_scale"));
    Q q_sp = j_frac(j_req(j12, "q_spectral"));
    if (c_sc.n <= 0 || q_sp.n <= 0) die("d12 scale/q <= 0");
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            GB12[i][j] = q_mul(c_sc, (i == j) ? (Q){4, 5} : (Q){-1, 5});
    check_sheared_e8_gram_c(4, G12, C12, GB12);

    /* Independently verify A4* simplex spectral bound M_U >= q_sp * I_5 on {sum x = 0} via 4x4 LDL */
    Q V5[5][5], z5[5], MU[5][5];
    for (int k = 0; k < 5; k++)
        for (int m = 0; m < 5; m++)
            V5[k][m] = (m < k) ? q_sub(q_int(1), (Q){k, 5}) : (Q){-k, 5};
    for (int m = 0; m < 5; m++) {
        Q s = q_int(0);
        for (int k = 0; k < 5; k++) s = q_add(s, V5[k][m]);
        z5[m] = q_div(s, q_int(5));
    }
    for (int i = 0; i < 5; i++)
        for (int j = 0; j < 5; j++) {
            Q s = q_int(0);
            for (int m = 0; m < 5; m++)
                s = q_add(s, q_mul(q_sub(V5[i][m], z5[m]), q_sub(V5[j][m], z5[m])));
            MU[i][j] = s;
        }
    Q H4[MAX_DIM][MAX_DIM], L4[MAX_DIM][MAX_DIM], D4[MAX_DIM];
    for (int a = 0; a < 4; a++)
        for (int b = 0; b < 4; b++) {
            Q term = q_add(q_sub(q_sub(MU[a][b], MU[a][4]), MU[4][b]), MU[4][4]);
            H4[a][b] = q_sub(term, q_mul(q_sp, q_int(a == b ? 2 : 1)));
        }
    exact_ldl(4, H4, L4, D4);

    /* All 15 nonempty subset sums of C12[0..3] */
    Q d2_12_min = q_int(100);
    for (int mask = 1; mask < 16; mask++) {
        Q vs[8];
        for (int m = 0; m < 8; m++) {
            Q s = q_int(0);
            for (int i = 0; i < 4; i++) if ((mask >> i) & 1) s = q_add(s, C12[i][m]);
            vs[m] = s;
        }
        Q d2_i = exact_dist2_half_E8_c(vs);
        if (q_cmp(d2_i, d2_12_min) < 0) d2_12_min = d2_i;
    }
    Q d2_12_c = j_frac(j_req(j12, "delta2"));
    if (q_cmp(d2_12_min, d2_12_c) < 0 || d2_12_c.n <= 0) die("d12 delta2 invalid");

    /* Exact 5-vertex Simplex Deep-Hole Bound over all 31 nonempty subsets */
    Q RB2 = q_mul((Q){2, 5}, c_sc);
    Q cq = q_mul(c_sc, q_sp);
    Q a0 = q_div(d2_12_c, q_mul(q_int(2), cq));
    if (a0.n <= 0 || q_cmp(a0, q_int(1)) > 0) die("d12 a0 out of (0,1]");
    Q best_F = q_add(q_add(Rs2_e8, RB2), q_mul(a0, q_sub(Rd2_e8, Rs2_e8)));
    Q f5 = q_sub(q_add(Rd2_e8, RB2), q_mul((Q){2, 5}, d2_12_c));
    if (q_cmp(f5, best_F) > 0) best_F = f5;
    for (int k = 1; k <= 4; k++) {
        Q Ak = q_sub(q_sub(Rd2_e8, Rs2_e8), q_mul((Q){k - 1, 2 * k}, d2_12_c));
        Q Bk = q_div(cq, q_int(5 * k * (5 - k)));
        Q a_star = q_div(q_add(q_int(k), q_div(Ak, q_mul(q_int(10), Bk))), q_int(5));
        if (q_cmp(a_star, a0) < 0) a_star = a0;
        if (q_cmp(a_star, q_int(1)) > 0) a_star = q_int(1);
        Q dev = q_sub(q_mul(q_int(5), a_star), q_int(k));
        Q val = q_sub(q_add(q_add(Rs2_e8, RB2), q_mul(a_star, Ak)), q_mul(Bk, q_mul(dev, dev)));
        if (q_cmp(val, best_F) > 0) best_F = val;
    }
    Q U12_calc = q_mul(q_int(4), best_F);
    Q U12 = j_frac(j_req(j12, "U_4R2"));
    if (q_cmp(U12, U12_calc) < 0) die("d12 U < Simplex5 bound");
    int nw12 = verify_separation_c(j12, 12, G12, U12, 367416, q_int(1), (Q){793, 100});
    j_free(j12);
    printf("C-INDEP: chi(R^12) <= 367416 verified (window=%d pairs)\n", nw12);

    /* 4. Verify chi(R^10, [1, 3/2]) <= 331,776 (43-orbit exact Delaunay) */
    snprintf(path, sizeof(path), "%s/cert_d10_ell1p5_k331776.json", cdir);
    JVal *j10a = load_json_file(path);
    Q G10a[MAX_DIM][MAX_DIM];
    load_gram(j_req(j10a, "G_frac"), 10, G10a);
    const JVal *da = j_req(j10a, "delaunay");
    int nc10a = 0;
    Q max10a = verify_delaunay_section(10, G10a, j_req(da, "gens"), j_req(da, "orbits"), &nc10a, 0);
    if (nc10a != (int)j_req(da, "n_classes")->ival) die("d10a n_classes");
    Q U10a = j_frac(j_req(j10a, "U_4R2"));
    if (!q_eq(U10a, q_mul(q_int(4), max10a))) die("d10a U mismatch");
    int nw10a = verify_separation_c(j10a, 10, G10a, U10a, 331776, (Q){3, 2}, (Q){32, 3});
    int no10a = (int)j_req(da, "orbits")->len;
    j_free(j10a);
    printf("C-INDEP: chi(R^10, [1, 3/2]) <= 331776 verified (%d orbits, %d classes, window=%d pairs)\n", no10a, nc10a, nw10a);

    /* 5. Verify chi(R^10, [1, 2]) <= 1,638,400 (261-orbit exact Delaunay) */
    snprintf(path, sizeof(path), "%s/cert_d10_ell2_k1638400.json", cdir);
    JVal *j10b = load_json_file(path);
    Q G10b[MAX_DIM][MAX_DIM];
    load_gram(j_req(j10b, "G_frac"), 10, G10b);
    const JVal *db = j_req(j10b, "delaunay");
    int nc10b = 0;
    Q max10b = verify_delaunay_section(10, G10b, j_req(db, "gens"), j_req(db, "orbits"), &nc10b, 0);
    if (nc10b != (int)j_req(db, "n_classes")->ival) die("d10b n_classes");
    Q U10b = j_frac(j_req(j10b, "U_4R2"));
    if (!q_eq(U10b, q_mul(q_int(4), max10b))) die("d10b U mismatch");
    int nw10b = verify_separation_c(j10b, 10, G10b, U10b, 1638400, q_int(2), q_int(18));
    int no10b = (int)j_req(db, "orbits")->len;
    j_free(j10b);
    printf("C-INDEP: chi(R^10, [1, 2]) <= 1638400 verified (%d orbits, %d classes, window=%d pairs)\n", no10b, nc10b, nw10b);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double sec = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);
    printf("C-INDEP: ALL 4 BOUNDS AND E8 LEMMA B VERIFIED INDEPENDENTLY (%.2fs)\n", sec);
    return 0;
}
