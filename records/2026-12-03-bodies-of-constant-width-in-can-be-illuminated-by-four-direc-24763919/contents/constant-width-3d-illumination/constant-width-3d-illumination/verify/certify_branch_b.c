/*
 * Zero-float C99 integer-interval certifier for Branch B of the proof that every
 * 3D convex body of constant width is illuminated by four directions.
 *
 * NOTE: the witness file stores only the OUTER 3D binary-split tree over Q_root and, for each
 * certified outer leaf, one quadruple of integer directions. The inner 6D subdivision
 * (about 98 million leaves) is NOT stored: this program re-searches it at verification time.
 *
 * TRUSTED COMPUTING BASE (ZERO search heuristics, ZERO float/double, ZERO libm/trig):
 *   1. Self-verifies all exact rational Branch B geometry constants at startup:
 *      208^2+105^2=233^2, 24^2+7^2=25^2, 7/25 < 105/233, cos(delta_0)=32239/54289 > 1/sqrt(3),
 *      R_T=233/208, z_max^2=118767/208^2, 6 fixed balls, 5 fixed slabs, and exact Q_root containment.
 *   2. Parses the binary-split certificate tree `branch_b_witnesses.txt` covering Q_root,
 *      verifying strict integer split bounds (lo < mid < hi), exact EOF, and exact 128-bit (u128)
 *      3D volume conservation across all leaves.
 *   3. Independently certifies EVERY leaf in parallel across 16 threads:
 *        - `I` leaf: exact body infeasibility (q or q_top violates a fixed ball or slab).
 *        - `C` leaf: fixed nonzero integer quadruple D = (D_0..D_3) strictly illuminates EVERY
 *          (q, d) in B_3 x ([-2,2]^2 x [0,2]) via exact zero-float 6D interval certificates
 *          (Type 0 infeasibility, Type 1 Cauchy-Schwarz exterior direct + 6-variable centered
 *          Bound A & Bound B with parent (hint_m, hint_mu) caching, Type 2/2b Cramer simplex),
 *          enforcing exact 256-bit (u256) 6D volume conservation on every certified leaf.
 *
 * Build: clang -O3 -Wall -Wextra -Werror -pthread certify_branch_b.c -o certify_branch_b
 * Run:   ./certify_branch_b [n_threads] [witness_file]
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

typedef __int128 i128;
typedef unsigned __int128 u128;
typedef struct { u128 hi, lo; } u256;

static inline u256 u256_zero(void) { u256 r = {0, 0}; return r; }
static inline int u256_eq(u256 a, u256 b) { return a.hi == b.hi && a.lo == b.lo; }
static inline u256 u256_add(u256 a, u256 b) {
    u256 r;
    r.lo = a.lo + b.lo;
    r.hi = a.hi + b.hi + (r.lo < a.lo ? (u128)1 : (u128)0);
    return r;
}
static inline u256 u256_mul128(u128 a, u128 b) {
    u128 a0 = (uint64_t)a, a1 = a >> 64, b0 = (uint64_t)b, b1 = b >> 64;
    u128 p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    u128 mid = (p00 >> 64) + (u128)(uint64_t)p01 + (u128)(uint64_t)p10;
    u256 r = { p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64),
               ((u128)(uint64_t)mid << 64) | (u128)(uint64_t)p00 };
    return r;
}

#define SCALE 1000000000LL
#define SCALE_U ((u128)1000000000ULL)

typedef struct { int64_t lo, hi; } Iv;
typedef struct { Iv x, y, z; } Vec3Iv;

static void die(const char *msg) { fprintf(stderr, "FATAL: %s\n", msg); exit(1); }
static inline int64_t i64_max(int64_t a, int64_t b) { return a > b ? a : b; }
static inline int64_t i64_abs(int64_t a) { return a < 0 ? -a : a; }

static inline int64_t div_i128_i64(i128 a, int64_t d) {
    if (a >= -(i128)9000000000000000000LL && a <= (i128)9000000000000000000LL) return (int64_t)a / d;
    return (int64_t)(a / (i128)d);
}
static inline int64_t div_floor_128(i128 a, i128 d) {
    if (d <= 0) die("div_floor_128 d <= 0");
    if (a >= -(i128)9000000000000000000LL && a <= (i128)9000000000000000000LL && d <= (i128)9000000000000000000LL) {
        int64_t a64 = (int64_t)a, d64 = (int64_t)d, q = a64 / d64, r = a64 - q * d64;
        return (r < 0) ? (q - 1) : q;
    }
    i128 q = a / d, r = a - q * d;
    if (r < 0) q -= 1;
    if (q < (i128)INT64_MIN || q > (i128)INT64_MAX) die("div_floor_128 overflow");
    return (int64_t)q;
}
static inline int64_t div_ceil_128(i128 a, i128 d) {
    if (d <= 0) die("div_ceil_128 d <= 0");
    if (a >= -(i128)9000000000000000000LL && a <= (i128)9000000000000000000LL && d <= (i128)9000000000000000000LL) {
        int64_t a64 = (int64_t)a, d64 = (int64_t)d, q = a64 / d64, r = a64 - q * d64;
        return (r > 0) ? (q + 1) : q;
    }
    i128 q = a / d, r = a - q * d;
    if (r > 0) q += 1;
    if (q < (i128)INT64_MIN || q > (i128)INT64_MAX) die("div_ceil_128 overflow");
    return (int64_t)q;
}
static inline int64_t div_floor_scale(i128 a) {
    if (a >= -(i128)9000000000000000000LL && a <= (i128)9000000000000000000LL) {
        int64_t v = (int64_t)a, q = v / 1000000000LL, r = v - q * 1000000000LL;
        return (r < 0) ? (q - 1) : q;
    }
    return div_floor_128(a, SCALE);
}
static inline int64_t div_ceil_scale(i128 a) {
    if (a >= -(i128)9000000000000000000LL && a <= (i128)9000000000000000000LL) {
        int64_t v = (int64_t)a, q = v / 1000000000LL, r = v - q * 1000000000LL;
        return (r > 0) ? (q + 1) : q;
    }
    return div_ceil_128(a, SCALE);
}
static inline u128 isqrt_floor_u128(u128 n) {
    if (n == 0) return 0;
    if (n <= (u128)UINT64_MAX) {
        uint64_t n64 = (uint64_t)n;
        int bits = 64 - __builtin_clzll(n64);
        uint64_t x = (bits >= 63) ? (1ULL << 32) : (1ULL << ((bits + 1) >> 1));
        for (;;) { uint64_t y = (x + n64 / x) >> 1; if (y >= x) break; x = y; }
        while ((u128)x * x > n) x--;
        while ((u128)(x + 1) * (x + 1) <= n) x++;
        return (u128)x;
    }
    uint64_t hi = (uint64_t)(n >> 64);
    u128 x = (u128)1 << ((128 - __builtin_clzll(hi) + 1) >> 1);
    for (;;) { u128 y = (x + n / x) >> 1; if (y >= x) break; x = y; }
    while (x * x > n) x--;
    while ((x + 1) * (x + 1) <= n) x++;
    return x;
}
static inline u128 isqrt_ceil_u128(u128 n) {
    u128 r = isqrt_floor_u128(n);
    return (r * r == n) ? r : (r + 1);
}

static inline Iv iv_const(int64_t v) { Iv r = {v, v}; return r; }
static inline Iv iv_make(int64_t lo, int64_t hi) { if (lo > hi) die("iv_make lo > hi"); Iv r = {lo, hi}; return r; }
static inline Iv iv_rat(int64_t num, int64_t den) {
    if (den <= 0) die("iv_rat den <= 0");
    Iv r = {div_floor_128((i128)num * SCALE, den), div_ceil_128((i128)num * SCALE, den)}; return r;
}
static inline Iv iv_neg(Iv a) { Iv r = {-a.hi, -a.lo}; return r; }
static inline Iv iv_add(Iv a, Iv b) { Iv r = {a.lo + b.lo, a.hi + b.hi}; return r; }
static inline Iv iv_sub(Iv a, Iv b) { Iv r = {a.lo - b.hi, a.hi - b.lo}; return r; }
static inline Iv iv_mul(Iv a, Iv b) {
    i128 p1 = (i128)a.lo * b.lo, p2 = (i128)a.lo * b.hi, p3 = (i128)a.hi * b.lo, p4 = (i128)a.hi * b.hi;
    i128 mn = p1, mx = p1;
    if (p2 < mn) mn = p2;
    if (p2 > mx) mx = p2;
    if (p3 < mn) mn = p3;
    if (p3 > mx) mx = p3;
    if (p4 < mn) mn = p4;
    if (p4 > mx) mx = p4;
    Iv r = {div_floor_scale(mn), div_ceil_scale(mx)}; return r;
}
static inline Iv iv_sq(Iv a) {
    if (a.lo >= 0) { Iv r = {div_floor_scale((i128)a.lo * a.lo), div_ceil_scale((i128)a.hi * a.hi)}; return r; }
    if (a.hi <= 0) { Iv r = {div_floor_scale((i128)a.hi * a.hi), div_ceil_scale((i128)a.lo * a.lo)}; return r; }
    int64_t m = i64_max(-a.lo, a.hi);
    Iv r = {0, div_ceil_scale((i128)m * m)}; return r;
}
static inline Iv iv_div(Iv a, Iv b) {
    if (b.lo <= 0 && b.hi >= 0) die("iv_div by 0");
    if (b.hi < 0) return iv_div(iv_neg(a), iv_neg(b));
    int64_t lo = (a.lo >= 0) ? div_floor_128((i128)a.lo * SCALE, b.hi) : div_floor_128((i128)a.lo * SCALE, b.lo);
    int64_t hi = (a.hi >= 0) ? div_ceil_128((i128)a.hi * SCALE, b.lo)  : div_ceil_128((i128)a.hi * SCALE, b.hi);
    Iv r = {lo, hi}; return r;
}
static inline Iv iv_sqrt(Iv a) {
    if (a.hi < 0) die("iv_sqrt neg");
    int64_t lo_in = a.lo < 0 ? 0 : a.lo;
    Iv r = {(int64_t)isqrt_floor_u128((u128)lo_in * SCALE_U), (int64_t)isqrt_ceil_u128((u128)a.hi * SCALE_U)};
    return r;
}
static inline Iv iv_div_const_pos(Iv a, int64_t d) { Iv r = {div_floor_128(a.lo, d), div_ceil_128(a.hi, d)}; return r; }
static inline int64_t iv_abs_hi(Iv a) { int64_t m = i64_abs(a.lo), n = i64_abs(a.hi); return m > n ? m : n; }
static inline Vec3Iv v3_sub(Vec3Iv a, Vec3Iv b) { Vec3Iv r = {iv_sub(a.x, b.x), iv_sub(a.y, b.y), iv_sub(a.z, b.z)}; return r; }
static inline Iv v3_dot(Vec3Iv a, Vec3Iv b) { return iv_add(iv_add(iv_mul(a.x, b.x), iv_mul(a.y, b.y)), iv_mul(a.z, b.z)); }
static inline Iv v3_norm2(Vec3Iv a) { return iv_add(iv_add(iv_sq(a.x), iv_sq(a.y)), iv_sq(a.z)); }

/* ============================================================================
 * Self-Verified Exact Rational Branch B Geometry Constants
 * ============================================================================ */

static Iv G_SQRT3, G_RT, G_ZMAX;
static Vec3Iv G_BALLS6[6], G_SLABS5[5];
static Iv G_SLAB_LO[5], G_SLAB_HI[5];

static void init_branch_b_constants(void) {
    if (208LL*208LL + 105LL*105LL != 233LL*233LL) die("Pythagorean triple 1 failed");
    if (24LL*24LL + 7LL*7LL != 25LL*25LL)         die("Pythagorean triple 2 failed");
    if (!(7LL * 233LL < 105LL * 25LL))            die("Arc inclusion failed");
    if (!((i128)3 * 32239LL * 32239LL > (i128)54289LL * 54289LL)) die("cos(delta_0) > 1/sqrt(3) failed");

    G_SQRT3 = iv_sqrt(iv_const(3 * SCALE));
    G_RT    = iv_rat(233, 208);
    G_ZMAX  = iv_div(iv_sqrt(iv_const(118767LL * SCALE)), iv_const(208LL * SCALE));

    Iv y12_x = iv_rat(233LL*233LL - 2LL*208LL*208LL, 208LL * 233LL);
    Iv y12_y = iv_rat(210, 233);
    Iv y34_x = iv_rat(233LL*25LL - 2LL*208LL*24LL, 208LL * 25LL);
    Iv y34_y = iv_rat(14, 25);

    G_BALLS6[0] = (Vec3Iv){G_RT, iv_const(0), iv_const(0)};
    G_BALLS6[1] = (Vec3Iv){y12_x, iv_neg(y12_y), iv_const(0)};
    G_BALLS6[2] = (Vec3Iv){y12_x, y12_y, iv_const(0)};
    G_BALLS6[3] = (Vec3Iv){iv_rat(-183, 208), iv_const(0), iv_const(0)};
    G_BALLS6[4] = (Vec3Iv){y34_x, iv_neg(y34_y), iv_const(0)};
    G_BALLS6[5] = (Vec3Iv){y34_x, y34_y, iv_const(0)};

    Iv c0 = iv_rat(208, 233), s0 = iv_rat(105, 233);
    Iv c3 = iv_rat(24, 25),   s3 = iv_rat(7, 25);
    G_SLABS5[0] = (Vec3Iv){c0, s0, iv_const(0)};                       G_SLAB_HI[0] = iv_const(SCALE);  G_SLAB_LO[0] = iv_const(-SCALE);
    G_SLABS5[1] = (Vec3Iv){c0, iv_neg(s0), iv_const(0)};               G_SLAB_HI[1] = iv_const(SCALE);  G_SLAB_LO[1] = iv_const(-SCALE);
    G_SLABS5[2] = (Vec3Iv){iv_const(SCALE), iv_const(0), iv_const(0)}; G_SLAB_HI[2] = G_RT;             G_SLAB_LO[2] = iv_rat(-183, 208);
    G_SLABS5[3] = (Vec3Iv){c3, s3, iv_const(0)};                       G_SLAB_HI[3] = iv_rat(699, 650); G_SLAB_LO[3] = iv_rat(-601, 650);
    G_SLABS5[4] = (Vec3Iv){c3, iv_neg(s3), iv_const(0)};               G_SLAB_HI[4] = iv_rat(699, 650); G_SLAB_LO[4] = iv_rat(-601, 650);

    printf("Self-verified exact Branch B constants (Zero-Float Replay Verifier, 8-ball, d=x-q, scale 10^9):\n");
    printf("  delta_0 = 2*arcsin(105/233), 208^2+105^2=233^2, 24^2+7^2=25^2, R_T = 233/208 in [%lld, %lld]\n",
           (long long)G_RT.lo, (long long)G_RT.hi);
    printf("  z_max   = sqrt(118767)/208 in [%lld, %lld]\n", (long long)G_ZMAX.lo, (long long)G_ZMAX.hi);
}

/* ============================================================================
 * Sound 6D Exact Interval Certificates (Type 0, Type 1 Direct+Centered, Type 2)
 * ============================================================================ */

typedef struct { Iv qx, qy, zlo; } BodyBox3;
typedef struct { Iv dx, dy, h; }   RelBox3;
#define MAX_ROWS 24
typedef struct { int m; Vec3Iv A[MAX_ROWS]; Iv b[MAX_ROWS]; } SysIv;

static inline u128 body_vol(const BodyBox3 *b) {
    return (u128)(b->qx.hi - b->qx.lo) * (u128)(b->qy.hi - b->qy.lo) * (u128)(b->zlo.hi - b->zlo.lo);
}
static inline u128 rel_vol(const RelBox3 *s) {
    return (u128)(s->dx.hi - s->dx.lo) * (u128)(s->dy.hi - s->dy.lo) * (u128)(s->h.hi - s->h.lo);
}

static int body_box_infeasible(const BodyBox3 *bb) {
    Vec3Iv q  = {bb->qx, bb->qy, bb->zlo};
    Vec3Iv qt = {bb->qx, bb->qy, iv_make(bb->zlo.lo + 2 * SCALE, bb->zlo.hi + 2 * SCALE)};
    for (int i = 0; i < 6; i++) {
        if (v3_norm2(v3_sub(q,  G_BALLS6[i])).lo > 4 * SCALE) return 1;
        if (v3_norm2(v3_sub(qt, G_BALLS6[i])).lo > 4 * SCALE) return 1;
    }
    for (int s = 0; s < 5; s++) {
        Iv pq = v3_dot(q, G_SLABS5[s]), pqt = v3_dot(qt, G_SLABS5[s]);
        if (pq.hi  < G_SLAB_LO[s].lo || pq.lo  > G_SLAB_HI[s].hi) return 1;
        if (pqt.hi < G_SLAB_LO[s].lo || pqt.lo > G_SLAB_HI[s].hi) return 1;
    }
    return 0;
}

static int rel_box_infeasible(const BodyBox3 *bb, const RelBox3 *rb) {
    Vec3Iv dq  = {rb->dx, rb->dy, rb->h};
    Vec3Iv dqt = {rb->dx, rb->dy, iv_make(rb->h.lo - 2 * SCALE, rb->h.hi - 2 * SCALE)};
    if (v3_norm2(dq ).lo > 4 * SCALE) return 1;
    if (v3_norm2(dqt).lo > 4 * SCALE) return 1;
    Vec3Iv xv = {iv_add(bb->qx, rb->dx), iv_add(bb->qy, rb->dy), iv_add(bb->zlo, rb->h)};
    for (int i = 0; i < 6; i++) if (v3_norm2(v3_sub(xv, G_BALLS6[i])).lo > 4 * SCALE) return 1;
    for (int s = 0; s < 5; s++) {
        Iv p = v3_dot(xv, G_SLABS5[s]);
        if (p.hi < G_SLAB_LO[s].lo || p.lo > G_SLAB_HI[s].hi) return 1;
    }
    return 0;
}

static void build_sys8_rel(const BodyBox3 *bb, const RelBox3 *rb, SysIv *sys) {
    Vec3Iv xv = {iv_add(bb->qx, rb->dx), iv_add(bb->qy, rb->dy), iv_add(bb->zlo, rb->h)};
    int k = 0;
    for (int i = 0; i < 6; i++) { Vec3Iv d = v3_sub(xv, G_BALLS6[i]); sys->A[k] = d; sys->b[k] = iv_div_const_pos(v3_norm2(d), 4); k++; }
    Vec3Iv dq = {rb->dx, rb->dy, rb->h};
    sys->A[k] = dq; sys->b[k] = iv_div_const_pos(v3_norm2(dq), 4); k++;
    Vec3Iv dqt = {rb->dx, rb->dy, iv_make(rb->h.lo - 2 * SCALE, rb->h.hi - 2 * SCALE)};
    sys->A[k] = dqt; sys->b[k] = iv_div_const_pos(v3_norm2(dqt), 4); k++;
    for (int s = 0; s < 5; s++) {
        Iv p = v3_dot(xv, G_SLABS5[s]);
        sys->A[k] = G_SLABS5[s]; sys->b[k] = iv_div_const_pos(iv_sub(p, G_SLAB_HI[s]), 2); k++;
        sys->A[k] = (Vec3Iv){iv_neg(G_SLABS5[s].x), iv_neg(G_SLABS5[s].y), iv_neg(G_SLABS5[s].z)};
        sys->b[k] = iv_div_const_pos(iv_sub(G_SLAB_LO[s], p), 2); k++;
    }
    sys->A[k] = (Vec3Iv){iv_const(0), iv_const(0), iv_const(SCALE)};
    sys->b[k] = iv_div_const_pos(iv_make(rb->h.lo - 2 * SCALE, rb->h.hi - 2 * SCALE), 2); k++;
    sys->A[k] = (Vec3Iv){iv_const(0), iv_const(0), iv_const(-SCALE)};
    sys->b[k] = iv_div_const_pos(iv_neg(rb->h), 2); k++;
    int64_t t0_lo = 2 * SCALE - rb->h.hi;
    if (t0_lo > SCALE) {
        if (t0_lo > 2 * SCALE) t0_lo = 2 * SCALE;
        Iv t0 = iv_const(t0_lo), rem = iv_sub(iv_const(4 * SCALE), iv_sq(t0));
        if (rem.lo < 0) rem.lo = 0;
        Iv rhs = iv_div_const_pos(iv_sub(t0, iv_mul(G_SQRT3, iv_sqrt(rem))), 4);
        sys->A[k] = (Vec3Iv){iv_const(0), iv_const(0), iv_const(-SCALE)}; sys->b[k] = iv_const(rhs.lo); k++;
    }
    int64_t t1_lo = rb->h.lo;
    if (t1_lo > SCALE) {
        if (t1_lo > 2 * SCALE) t1_lo = 2 * SCALE;
        Iv t1 = iv_const(t1_lo), rem = iv_sub(iv_const(4 * SCALE), iv_sq(t1));
        if (rem.lo < 0) rem.lo = 0;
        Iv rhs = iv_div_const_pos(iv_sub(t1, iv_mul(G_SQRT3, iv_sqrt(rem))), 4);
        sys->A[k] = (Vec3Iv){iv_const(0), iv_const(0), iv_const(SCALE)}; sys->b[k] = iv_const(rhs.lo); k++;
    }
    sys->m = k;
}

static int verify_mu_iv(const SysIv *ext, const int64_t *mu) {
    int K = ext->m;
    i128 lhs_lo = 0, rx_lo = 0, rx_hi = 0, ry_lo = 0, ry_hi = 0, rz_lo = 0, rz_hi = 0;
    for (int i = 0; i < K; i++) {
        if (mu[i] <= 0) continue;
        i128 w = (i128)mu[i];
        lhs_lo += w * ext->b[i].lo;
        rx_lo += w * ext->A[i].x.lo; rx_hi += w * ext->A[i].x.hi;
        ry_lo += w * ext->A[i].y.lo; ry_hi += w * ext->A[i].y.hi;
        rz_lo += w * ext->A[i].z.lo; rz_hi += w * ext->A[i].z.hi;
    }
    if (lhs_lo <= 0) return 0;
    i128 axm = rx_lo < 0 ? -rx_lo : rx_lo; if (rx_hi > axm) axm = rx_hi; if (-rx_hi > axm) axm = -rx_hi;
    i128 aym = ry_lo < 0 ? -ry_lo : ry_lo; if (ry_hi > aym) aym = ry_hi; if (-ry_hi > aym) aym = -ry_hi;
    i128 azm = rz_lo < 0 ? -rz_lo : rz_lo; if (rz_hi > azm) azm = rz_hi; if (-rz_hi > azm) azm = -rz_hi;
    i128 big = lhs_lo;
    if (axm > big) big = axm;
    if (aym > big) big = aym;
    if (azm > big) big = azm;
    while (big > (i128)500000000000000000LL) { lhs_lo >>= 1; axm = (axm + 1) >> 1; aym = (aym + 1) >> 1; azm = (azm + 1) >> 1; big >>= 1; }
    if (lhs_lo <= 0) return 0;
    return ((u128)lhs_lo * (u128)lhs_lo > (u128)axm*(u128)axm + (u128)aym*(u128)aym + (u128)azm*(u128)azm) ? 1 : 0;
}

static int verify_mu_centered_iv(const BodyBox3 *bb, const RelBox3 *rb, const SysIv *ext, const int64_t *mu) {
    int K = ext->m;
    int64_t max_mu = 0;
    for (int i = 0; i < K; i++) if (mu[i] > max_mu) max_mu = mu[i];
    if (max_mu <= 0) return 0;
    Iv w[MAX_ROWS];
    for (int i = 0; i < K; i++) w[i] = (mu[i] <= 0) ? iv_const(0) : iv_rat(mu[i], max_mu);

    int64_t dxm = rb->dx.lo + (rb->dx.hi - rb->dx.lo) / 2, rdx = i64_max(dxm - rb->dx.lo, rb->dx.hi - dxm);
    int64_t dym = rb->dy.lo + (rb->dy.hi - rb->dy.lo) / 2, rdy = i64_max(dym - rb->dy.lo, rb->dy.hi - dym);
    int64_t hm  = rb->h.lo  + (rb->h.hi  - rb->h.lo)  / 2, rh  = i64_max(hm  - rb->h.lo,  rb->h.hi  - hm);
    int64_t qxm = bb->qx.lo + (bb->qx.hi - bb->qx.lo) / 2, rqx = i64_max(qxm - bb->qx.lo, bb->qx.hi - qxm);
    int64_t qym = bb->qy.lo + (bb->qy.hi - bb->qy.lo) / 2, rqy = i64_max(qym - bb->qy.lo, bb->qy.hi - qym);
    int64_t zlm = bb->zlo.lo + (bb->zlo.hi - bb->zlo.lo) / 2, rzl = i64_max(zlm - bb->zlo.lo, bb->zlo.hi - zlm);

    Vec3Iv xmid  = {iv_const(qxm + dxm), iv_const(qym + dym), iv_const(zlm + hm)};
    Vec3Iv dmid  = {iv_const(dxm), iv_const(dym), iv_const(hm)};
    Vec3Iv dtmid = {iv_const(dxm), iv_const(dym), iv_const(hm - 2 * SCALE)};
    Iv S_d = iv_const(0), S_q = iv_const(0), L_m = iv_const(0);
    Vec3Iv r_m = {iv_const(0), iv_const(0), iv_const(0)};
    Vec3Iv g_Ld = {iv_const(0), iv_const(0), iv_const(0)}, g_Lq = {iv_const(0), iv_const(0), iv_const(0)};

    for (int i = 0; i < 6; i++) {
        if (w[i].hi == 0) continue;
        S_d = iv_add(S_d, w[i]); S_q = iv_add(S_q, w[i]);
        Vec3Iv d = v3_sub(xmid, G_BALLS6[i]);
        L_m = iv_add(L_m, iv_mul(w[i], iv_div_const_pos(v3_norm2(d), 4)));
        r_m.x = iv_add(r_m.x, iv_mul(w[i], d.x)); r_m.y = iv_add(r_m.y, iv_mul(w[i], d.y)); r_m.z = iv_add(r_m.z, iv_mul(w[i], d.z));
        Iv wh = iv_div_const_pos(w[i], 2);
        Iv gx = iv_mul(wh, d.x), gy = iv_mul(wh, d.y), gz = iv_mul(wh, d.z);
        g_Ld.x = iv_add(g_Ld.x, gx); g_Ld.y = iv_add(g_Ld.y, gy); g_Ld.z = iv_add(g_Ld.z, gz);
        g_Lq.x = iv_add(g_Lq.x, gx); g_Lq.y = iv_add(g_Lq.y, gy); g_Lq.z = iv_add(g_Lq.z, gz);
    }
    for (int i = 6; i <= 7; i++) {
        if (w[i].hi == 0) continue;
        S_d = iv_add(S_d, w[i]);
        Vec3Iv d = (i == 6) ? dmid : dtmid;
        L_m = iv_add(L_m, iv_mul(w[i], iv_div_const_pos(v3_norm2(d), 4)));
        r_m.x = iv_add(r_m.x, iv_mul(w[i], d.x)); r_m.y = iv_add(r_m.y, iv_mul(w[i], d.y)); r_m.z = iv_add(r_m.z, iv_mul(w[i], d.z));
        Iv wh = iv_div_const_pos(w[i], 2);
        g_Ld.x = iv_add(g_Ld.x, iv_mul(wh, d.x)); g_Ld.y = iv_add(g_Ld.y, iv_mul(wh, d.y)); g_Ld.z = iv_add(g_Ld.z, iv_mul(wh, d.z));
    }
    for (int s = 0; s < 5; s++) {
        int i_hi = 8 + 2 * s, i_lo = 9 + 2 * s;
        Iv p = v3_dot(xmid, G_SLABS5[s]);
        if (w[i_hi].hi > 0) {
            L_m = iv_add(L_m, iv_mul(w[i_hi], iv_div_const_pos(iv_sub(p, G_SLAB_HI[s]), 2)));
            r_m.x = iv_add(r_m.x, iv_mul(w[i_hi], G_SLABS5[s].x)); r_m.y = iv_add(r_m.y, iv_mul(w[i_hi], G_SLABS5[s].y)); r_m.z = iv_add(r_m.z, iv_mul(w[i_hi], G_SLABS5[s].z));
            Iv wh = iv_div_const_pos(w[i_hi], 2);
            Iv gx = iv_mul(wh, G_SLABS5[s].x), gy = iv_mul(wh, G_SLABS5[s].y), gz = iv_mul(wh, G_SLABS5[s].z);
            g_Ld.x = iv_add(g_Ld.x, gx); g_Ld.y = iv_add(g_Ld.y, gy); g_Ld.z = iv_add(g_Ld.z, gz);
            g_Lq.x = iv_add(g_Lq.x, gx); g_Lq.y = iv_add(g_Lq.y, gy); g_Lq.z = iv_add(g_Lq.z, gz);
        }
        if (w[i_lo].hi > 0) {
            L_m = iv_add(L_m, iv_mul(w[i_lo], iv_div_const_pos(iv_sub(G_SLAB_LO[s], p), 2)));
            r_m.x = iv_sub(r_m.x, iv_mul(w[i_lo], G_SLABS5[s].x)); r_m.y = iv_sub(r_m.y, iv_mul(w[i_lo], G_SLABS5[s].y)); r_m.z = iv_sub(r_m.z, iv_mul(w[i_lo], G_SLABS5[s].z));
            Iv wh = iv_div_const_pos(w[i_lo], 2);
            Iv gx = iv_mul(wh, G_SLABS5[s].x), gy = iv_mul(wh, G_SLABS5[s].y), gz = iv_mul(wh, G_SLABS5[s].z);
            g_Ld.x = iv_sub(g_Ld.x, gx); g_Ld.y = iv_sub(g_Ld.y, gy); g_Ld.z = iv_sub(g_Ld.z, gz);
            g_Lq.x = iv_sub(g_Lq.x, gx); g_Lq.y = iv_sub(g_Lq.y, gy); g_Lq.z = iv_sub(g_Lq.z, gz);
        }
    }
    if (w[18].hi > 0) { L_m = iv_add(L_m, iv_mul(w[18], iv_div_const_pos(iv_const(hm - 2 * SCALE), 2))); r_m.z = iv_add(r_m.z, w[18]); g_Ld.z = iv_add(g_Ld.z, iv_div_const_pos(w[18], 2)); }
    if (w[19].hi > 0) { L_m = iv_add(L_m, iv_mul(w[19], iv_div_const_pos(iv_const(-hm), 2))); r_m.z = iv_sub(r_m.z, w[19]); g_Ld.z = iv_sub(g_Ld.z, iv_div_const_pos(w[19], 2)); }
    for (int i = 20; i < K; i++) {
        if (w[i].hi == 0) continue;
        L_m = iv_add(L_m, iv_mul(w[i], iv_const(ext->b[i].lo)));
        r_m.x = iv_add(r_m.x, iv_mul(w[i], ext->A[i].x)); r_m.y = iv_add(r_m.y, iv_mul(w[i], ext->A[i].y)); r_m.z = iv_add(r_m.z, iv_mul(w[i], ext->A[i].z));
    }

    Iv nr2 = v3_norm2(r_m), nr = iv_sqrt(nr2);
    if (L_m.lo <= nr.hi) return 0;
    int64_t dd_n = (int64_t)isqrt_ceil_u128((u128)((i128)rdx*rdx + (i128)rdy*rdy + (i128)rh*rh));
    int64_t dq_n = (int64_t)isqrt_ceil_u128((u128)((i128)rqx*rqx + (i128)rqy*rqy + (i128)rzl*rzl));
    Iv delta_hi = iv_add(iv_mul(S_d, iv_const(dd_n)), iv_mul(S_q, iv_const(dq_n)));

    /* Bound A: triangle inequality ||r_m + Delta||_2 <= ||r_m||_2 + ||Delta||_2 (valid down to r_m = 0) */
    i128 err_lin_L = div_ceil_scale((i128)iv_abs_hi(g_Ld.x) * rdx) + div_ceil_scale((i128)iv_abs_hi(g_Ld.y) * rdy) + div_ceil_scale((i128)iv_abs_hi(g_Ld.z) * rh)
                   + div_ceil_scale((i128)iv_abs_hi(g_Lq.x) * rqx) + div_ceil_scale((i128)iv_abs_hi(g_Lq.y) * rqy) + div_ceil_scale((i128)iv_abs_hi(g_Lq.z) * rzl);
    if ((i128)L_m.lo - (i128)nr.hi - err_lin_L - (i128)delta_hi.hi > 0) return 1;

    /* Bound B: concavity of sqrt for linear-gradient cancellation */
    if (nr2.lo <= 1000000LL || nr.lo < 1000000LL) return 0;
    Iv rhat_x = iv_div(r_m.x, nr), rhat_y = iv_div(r_m.y, nr), rhat_z = iv_div(r_m.z, nr);
    Iv ged_x = iv_sub(g_Ld.x, iv_mul(S_d, rhat_x)), ged_y = iv_sub(g_Ld.y, iv_mul(S_d, rhat_y)), ged_z = iv_sub(g_Ld.z, iv_mul(S_d, rhat_z));
    Iv geq_x = iv_sub(g_Lq.x, iv_mul(S_q, rhat_x)), geq_y = iv_sub(g_Lq.y, iv_mul(S_q, rhat_y)), geq_z = iv_sub(g_Lq.z, iv_mul(S_q, rhat_z));
    i128 err_lin = div_ceil_scale((i128)iv_abs_hi(ged_x) * rdx) + div_ceil_scale((i128)iv_abs_hi(ged_y) * rdy) + div_ceil_scale((i128)iv_abs_hi(ged_z) * rh)
                 + div_ceil_scale((i128)iv_abs_hi(geq_x) * rqx) + div_ceil_scale((i128)iv_abs_hi(geq_y) * rqy) + div_ceil_scale((i128)iv_abs_hi(geq_z) * rzl);
    if (delta_hi.hi > 10LL * SCALE) return 0;
    Iv err_q = iv_div(iv_sq(delta_hi), iv_make(nr.lo * 2, nr.hi * 2));
    return ((i128)L_m.lo - (i128)nr.hi - err_lin - (i128)err_q.hi > 0) ? 1 : 0;
}

static Iv det3_rows_iv(Vec3Iv r0, Vec3Iv r1, Vec3Iv r2) {
    Iv t0 = iv_mul(r0.x, iv_sub(iv_mul(r1.y, r2.z), iv_mul(r1.z, r2.y)));
    Iv t1 = iv_mul(r0.y, iv_sub(iv_mul(r1.z, r2.x), iv_mul(r1.x, r2.z)));
    Iv t2 = iv_mul(r0.z, iv_sub(iv_mul(r1.x, r2.y), iv_mul(r1.y, r2.x)));
    return iv_add(iv_add(t0, t1), t2);
}
static Vec3Iv solve3_cramer_iv(Vec3Iv c0, Vec3Iv c1, Vec3Iv c2, Iv r0, Iv r1, Iv r2, Iv det) {
    Vec3Iv col_r = {r0, r1, r2}, col_x = {c0.x, c1.x, c2.x}, col_y = {c0.y, c1.y, c2.y}, col_z = {c0.z, c1.z, c2.z};
    Vec3Iv u = { iv_div(det3_rows_iv(col_r, col_y, col_z), det),
                 iv_div(det3_rows_iv(col_x, col_r, col_z), det),
                 iv_div(det3_rows_iv(col_x, col_y, col_r), det) };
    return u;
}
static int certify_simplex_4_or_5(const SysIv *ext, int r0, int r1, int r2, int r3, int allow_slice) {
    int r[4] = {r0, r1, r2, r3}, sgn[4]; Iv d[4];
    for (int k = 0; k < 4; k++) {
        d[k] = det3_rows_iv(ext->A[r[(k+1)&3]], ext->A[r[(k+2)&3]], ext->A[r[(k+3)&3]]);
        if (d[k].lo <= 10000LL && d[k].hi >= -10000LL) return 0;
        sgn[k] = (d[k].lo > 0) ? 1 : -1;
    }
    if (!(sgn[0] == -sgn[1] && sgn[1] == -sgn[2] && sgn[2] == -sgn[3])) return 0;
    Vec3Iv V[4]; int n_bad = 0, bad_k = -1;
    for (int k = 0; k < 4; k++) {
        int a = r[(k+1)&3], b = r[(k+2)&3], c = r[(k+3)&3];
        V[k] = solve3_cramer_iv(ext->A[a], ext->A[b], ext->A[c], ext->b[a], ext->b[b], ext->b[c], d[k]);
        if (iv_abs_hi(V[k].x) > 100*SCALE || iv_abs_hi(V[k].y) > 100*SCALE || iv_abs_hi(V[k].z) > 100*SCALE) return 0;
        if (iv_abs_hi(V[k].x) >= SCALE || iv_abs_hi(V[k].y) >= SCALE || iv_abs_hi(V[k].z) >= SCALE || v3_norm2(V[k]).hi >= SCALE) {
            n_bad++; bad_k = k;
        }
    }
    if (n_bad == 0) return 1;
    if (!allow_slice || n_bad > 1) return 0;
    for (int e = 0; e < ext->m; e++) {
        if (e == r0 || e == r1 || e == r2 || e == r3) continue;
        if (v3_dot(ext->A[e], V[bad_k]).hi >= ext->b[e].lo) continue;
        int ok = 1;
        for (int j = 0; j < 4 && ok; j++) {
            if (j == bad_k) continue;
            int f1 = -1, f2 = -1;
            for (int t = 0; t < 4; t++) if (t != bad_k && t != j) { if (f1 < 0) f1 = r[t]; else f2 = r[t]; }
            Iv de = det3_rows_iv(ext->A[f1], ext->A[f2], ext->A[e]);
            if (de.lo <= 10000LL && de.hi >= -10000LL) { ok = 0; break; }
            Vec3Iv W = solve3_cramer_iv(ext->A[f1], ext->A[f2], ext->A[e], ext->b[f1], ext->b[f2], ext->b[e], de);
            if (iv_abs_hi(W.x) >= SCALE || iv_abs_hi(W.y) >= SCALE || iv_abs_hi(W.z) >= SCALE || v3_norm2(W).hi >= SCALE) ok = 0;
        }
        if (ok) return 1;
    }
    return 0;
}

/* Pure-integer untrusted dual-weight proposers (soundness 100% enforced by verify_mu_iv / verify_mu_centered_iv) */
static int check_mun_iv(const BodyBox3 *bb, const RelBox3 *rb, const SysIv *ext, const int64_t *mun, const int64_t *norms) {
    int K = ext->m; i128 raw[MAX_ROWS], max_raw = 0;
    for (int i = 0; i < K; i++) {
        if (mun[i] <= 0 || norms[i] <= 0) { raw[i] = 0; continue; }
        raw[i] = (i128)div_i128_i64((i128)mun[i] * SCALE, norms[i]);
        if (raw[i] > max_raw) max_raw = raw[i];
    }
    if (max_raw <= 0) return 0;
    int64_t mu_int[MAX_ROWS]; const i128 TOP_S = 100000000LL;
    if (max_raw <= (i128)9000000000000000000LL) {
        int64_t mr64 = (int64_t)max_raw;
        for (int i = 0; i < K; i++) mu_int[i] = div_i128_i64(raw[i] * TOP_S, mr64);
    } else {
        for (int i = 0; i < K; i++) mu_int[i] = (int64_t)(raw[i] * TOP_S / max_raw);
    }
    return verify_mu_iv(ext, mu_int) || verify_mu_centered_iv(bb, rb, ext, mu_int);
}

static int try_exact_farkas4_cert(const BodyBox3 *bb, const RelBox3 *rb, const SysIv *ext) {
    int K = ext->m, r3 = K - 1;
    int64_t ax[MAX_ROWS], ay[MAX_ROWS], az[MAX_ROWS], bv[MAX_ROWS], cx[MAX_ROWS], cy[MAX_ROWS], cz[MAX_ROWS], dr3[MAX_ROWS][MAX_ROWS], mu[MAX_ROWS];
    for (int i = 0; i < K; i++) {
        ax[i] = (ext->A[i].x.lo + ext->A[i].x.hi) >> 11; ay[i] = (ext->A[i].y.lo + ext->A[i].y.hi) >> 11;
        az[i] = (ext->A[i].z.lo + ext->A[i].z.hi) >> 11; bv[i] = (ext->b[i].lo   + ext->b[i].hi)   >> 11;
    }
    for (int i = 0; i < r3; i++) {
        cx[i] = (ay[i]*az[r3] - az[i]*ay[r3]) >> 20; cy[i] = (az[i]*ax[r3] - ax[i]*az[r3]) >> 20; cz[i] = (ax[i]*ay[r3] - ay[i]*ax[r3]) >> 20;
    }
    for (int i = 0; i < r3; i++) { dr3[i][i] = 0; for (int j = i+1; j < r3; j++) { int64_t v = (ax[i]*cx[j] + ay[i]*cy[j] + az[i]*cz[j]) >> 20; dr3[i][j] = v; dr3[j][i] = -v; } }
    for (int i = 0; i < r3; i++) for (int j = i+1; j < r3; j++) {
        int64_t d2 = dr3[i][j]; if (!d2) continue;
        int64_t pijx = (ay[i]*az[j] - az[i]*ay[j]) >> 20, pijy = (az[i]*ax[j] - ax[i]*az[j]) >> 20, pijz = (ax[i]*ay[j] - ay[i]*ax[j]) >> 20;
        int sgn = d2 > 0 ? 1 : -1;
        for (int k = j+1; k < r3; k++) {
            int64_t d0 = dr3[j][k]; if ((d0 > 0 ? 1 : (d0 < 0 ? -1 : 0)) != sgn) continue;
            int64_t d1 = -dr3[i][k]; if ((d1 > 0 ? 1 : (d1 < 0 ? -1 : 0)) != sgn) continue;
            int64_t d3 = -((ax[k]*pijx + ay[k]*pijy + az[k]*pijz) >> 20);
            if ((d3 > 0 ? 1 : (d3 < 0 ? -1 : 0)) != sgn) continue;
            int64_t m0 = sgn*d0, m1 = sgn*d1, m2 = sgn*d2, m3 = sgn*d3;
            if ((i128)m0*bv[i] + (i128)m1*bv[j] + (i128)m2*bv[k] + (i128)m3*bv[r3] <= 0) continue;
            int64_t mx = i64_max(i64_max(m0, m1), i64_max(m2, m3)); if (mx <= 0) continue;
            memset(mu, 0, sizeof(mu));
            mu[i] = div_i128_i64((i128)m0*100000000LL, mx); mu[j] = div_i128_i64((i128)m1*100000000LL, mx);
            mu[k] = div_i128_i64((i128)m2*100000000LL, mx); mu[r3] = div_i128_i64((i128)m3*100000000LL, mx);
            if (verify_mu_iv(ext, mu) || verify_mu_centered_iv(bb, rb, ext, mu)) return 1;
        }
    }
    return 0;
}

static int try_exact_gram23_cert(const BodyBox3 *bb, const RelBox3 *rb, const SysIv *ext) {
    int K = ext->m, r2 = K - 1;
    int64_t ax[MAX_ROWS], ay[MAX_ROWS], az[MAX_ROWS], bv[MAX_ROWS], mu[MAX_ROWS];
    for (int i = 0; i < K; i++) {
        ax[i] = (ext->A[i].x.lo + ext->A[i].x.hi) >> 1; ay[i] = (ext->A[i].y.lo + ext->A[i].y.hi) >> 1;
        az[i] = (ext->A[i].z.lo + ext->A[i].z.hi) >> 1; bv[i] = (ext->b[i].lo   + ext->b[i].hi)   >> 1;
    }
    int64_t g11 = (int64_t)(((i128)ax[r2]*ax[r2] + (i128)ay[r2]*ay[r2] + (i128)az[r2]*az[r2]) >> 30);
    if (g11 > 1000000LL) {
        for (int i = 0; i < r2; i++) {
            if (bv[i] <= 0) continue;
            int64_t g01 = (int64_t)(((i128)ax[i]*ax[r2] + (i128)ay[i]*ay[r2] + (i128)az[i]*az[r2]) >> 30);
            if (g01 >= 0) continue;
            int64_t m0 = g11, m1 = -g01, mx = m0 > m1 ? m0 : m1;
            memset(mu, 0, sizeof(mu));
            mu[i] = div_i128_i64((i128)m0*100000000LL, mx); mu[r2] = div_i128_i64((i128)m1*100000000LL, mx);
            if (verify_mu_iv(ext, mu) || verify_mu_centered_iv(bb, rb, ext, mu)) return 1;
        }
    }
    const int64_t Q30 = (1LL << 30);
    for (int i = 0; i < r2; i++) for (int j = i+1; j < r2; j++) {
        int64_t c00 = (int64_t)(((i128)ay[j]*az[r2] - (i128)az[j]*ay[r2]) >> 30);
        int64_t c01 = (int64_t)(((i128)az[j]*ax[r2] - (i128)ax[j]*az[r2]) >> 30);
        int64_t c02 = (int64_t)(((i128)ax[j]*ay[r2] - (i128)ay[j]*ax[r2]) >> 30);
        int64_t det = (int64_t)(((i128)ax[i]*c00 + (i128)ay[i]*c01 + (i128)az[i]*c02) >> 30);
        if (det > -100000 && det < 100000) continue;
        int64_t c10 = (int64_t)(((i128)az[i]*ay[r2] - (i128)ay[i]*az[r2]) >> 30);
        int64_t c11 = (int64_t)(((i128)ax[i]*az[r2] - (i128)az[i]*ax[r2]) >> 30);
        int64_t c12 = (int64_t)(((i128)ay[i]*ax[r2] - (i128)ax[i]*ay[r2]) >> 30);
        int64_t c20 = (int64_t)(((i128)ay[i]*az[j]  - (i128)az[i]*ay[j])  >> 30);
        int64_t c21 = (int64_t)(((i128)az[i]*ax[j]  - (i128)ax[i]*az[j])  >> 30);
        int64_t c22 = (int64_t)(((i128)ax[i]*ay[j]  - (i128)ay[i]*ax[j])  >> 30);
        int64_t ux = div_i128_i64((i128)bv[i]*c00 + (i128)bv[j]*c10, det);
        int64_t uy = div_i128_i64((i128)bv[i]*c01 + (i128)bv[j]*c11, det);
        int64_t uz = div_i128_i64((i128)bv[i]*c02 + (i128)bv[j]*c12, det);
        if (ux > 3*Q30 || ux < -3*Q30 || uy > 3*Q30 || uy < -3*Q30 || uz > 3*Q30 || uz < -3*Q30) continue;
        if ((u128)((i128)ux*ux + (i128)uy*uy + (i128)uz*uz) <= ((u128)1ULL << 60)) continue;
        int64_t m0 = div_i128_i64((i128)c00*ux + (i128)c01*uy + (i128)c02*uz, det);
        int64_t m1 = div_i128_i64((i128)c10*ux + (i128)c11*uy + (i128)c12*uz, det);
        int64_t m2 = div_i128_i64((i128)c20*ux + (i128)c21*uy + (i128)c22*uz, det);
        if (m0 <= 0 || m1 <= 0 || m2 <= 0) continue;
        int64_t mx = i64_max(m0, i64_max(m1, m2)); if (mx <= 0) continue;
        memset(mu, 0, sizeof(mu));
        mu[i] = div_i128_i64((i128)m0*100000000LL, mx); mu[j] = div_i128_i64((i128)m1*100000000LL, mx); mu[r2] = div_i128_i64((i128)m2*100000000LL, mx);
        if (verify_mu_iv(ext, mu) || verify_mu_centered_iv(bb, rb, ext, mu)) return 1;
    }
    return 0;
}

static int64_t eval_mid_margin(const SysIv *ext, const int64_t *mu) {
    int K = ext->m; i128 L = 0, rx = 0, ry = 0, rz = 0;
    for (int i = 0; i < K; i++) {
        if (mu[i] <= 0) continue;
        i128 w = mu[i];
        L  += w * ((ext->b[i].lo   + ext->b[i].hi)   >> 1);
        rx += w * ((ext->A[i].x.lo + ext->A[i].x.hi) >> 1);
        ry += w * ((ext->A[i].y.lo + ext->A[i].y.hi) >> 1);
        rz += w * ((ext->A[i].z.lo + ext->A[i].z.hi) >> 1);
    }
    if (L <= 0) return -1;
    while (L > (i128)100000000000000000LL || rx > (i128)100000000000000000LL || rx < -(i128)100000000000000000LL ||
           ry > (i128)100000000000000000LL || ry < -(i128)100000000000000000LL ||
           rz > (i128)100000000000000000LL || rz < -(i128)100000000000000000LL) { L >>= 2; rx >>= 2; ry >>= 2; rz >>= 2; }
    i128 nr = (i128)isqrt_ceil_u128((u128)(rx*rx + ry*ry + rz*rz));
    return (L <= nr) ? -1 : (int64_t)(((L - nr) * 1000000LL) / (L + 1));
}

static int try_type1_cert(const BodyBox3 *bb, const RelBox3 *rb, const SysIv *sys, Vec3Iv d_m, int append_d,
                          int allow_gram, int allow_farkas, int64_t *best_mu, int *best_k, int64_t *best_mg) {
    SysIv ext = *sys;
    if (append_d) { ext.A[ext.m] = d_m; ext.b[ext.m] = iv_const(0); ext.m++; }
    int K = ext.m;
    int64_t nx[MAX_ROWS], ny[MAX_ROWS], nz[MAX_ROWS], nb[MAX_ROWS], norms[MAX_ROWS], mu_int[MAX_ROWS];
    const int64_t Q28 = (1LL << 28);
    for (int i = 0; i < K; i++) {
        int64_t ax = (ext.A[i].x.lo + ext.A[i].x.hi) >> 1, ay = (ext.A[i].y.lo + ext.A[i].y.hi) >> 1;
        int64_t az = (ext.A[i].z.lo + ext.A[i].z.hi) >> 1, bv = (ext.b[i].lo + ext.b[i].hi) >> 1;
        int64_t ni = (int64_t)isqrt_floor_u128((u128)((i128)ax*ax + (i128)ay*ay + (i128)az*az));
        if (ni < 1000) {
            norms[i] = 0; nx[i] = ny[i] = nz[i] = nb[i] = 0;
            if (ext.b[i].lo > 0) { memset(mu_int, 0, sizeof(mu_int)); mu_int[i] = 1000000LL; if (verify_mu_iv(&ext, mu_int)) return 1; }
            continue;
        }
        norms[i] = ni;
        nx[i] = div_i128_i64((i128)ax << 28, ni); ny[i] = div_i128_i64((i128)ay << 28, ni);
        nz[i] = div_i128_i64((i128)az << 28, ni); nb[i] = div_i128_i64((i128)bv << 28, ni);
        if (nb[i] > Q28) {
            memset(mu_int, 0, sizeof(mu_int)); mu_int[i] = 1000000LL;
            if (verify_mu_iv(&ext, mu_int) || verify_mu_centered_iv(bb, rb, &ext, mu_int)) return 1;
        }
    }
    int64_t mun[MAX_ROWS], mun_snap[MAX_ROWS], d_ray[MAX_ROWS];
    memset(mun, 0, sizeof(mun)); memset(mun_snap, 0, sizeof(mun_snap));
    int64_t rx = 0, ry = 0, rz = 0;
    const int64_t MU_CAP = 50000LL * Q28;
    const u128 T2_LIM2 = (u128)(263066747ULL) * 263066747ULL;
    for (int sw = 1; sw <= 50; sw++) {
        for (int i = 0; i < K; i++) {
            if (!norms[i]) continue;
            int64_t dot = (int64_t)(((i128)nx[i]*rx + (i128)ny[i]*ry + (i128)nz[i]*rz) >> 28);
            int64_t new_m = mun[i] + (nb[i] - dot);
            if (new_m < 0) new_m = 0;
            if (new_m > MU_CAP) new_m = MU_CAP;
            int64_t dm = new_m - mun[i];
            if (dm) { rx += (int64_t)(((i128)dm*nx[i]) >> 28); ry += (int64_t)(((i128)dm*ny[i]) >> 28); rz += (int64_t)(((i128)dm*nz[i]) >> 28); mun[i] = new_m; }
        }
        if (sw % 10 == 0) {
            i128 sx = 0, sy = 0, sz = 0;
            for (int i = 0; i < K; i++) if (mun[i]) { sx += (i128)mun[i]*nx[i]; sy += (i128)mun[i]*ny[i]; sz += (i128)mun[i]*nz[i]; }
            rx = (int64_t)(sx >> 28); ry = (int64_t)(sy >> 28); rz = (int64_t)(sz >> 28);
        }
        if (sw == 8 || sw == 20) memcpy(mun_snap, mun, sizeof(mun));
        if (sw == 4 || sw == 12 || sw == 25 || sw == 50) {
            if (check_mun_iv(bb, rb, &ext, mun, norms)) return 1;
            if (sw >= 12) {
                int any_pos = 0;
                for (int i = 0; i < K; i++) { d_ray[i] = mun[i] > mun_snap[i] ? (mun[i] - mun_snap[i]) : 0; if (d_ray[i]) any_pos = 1; }
                if (any_pos && check_mun_iv(bb, rb, &ext, d_ray, norms)) return 1;
                if (sw == 50 && (u128)((i128)rx*rx + (i128)ry*ry + (i128)rz*rz) < T2_LIM2) {
                    int top[MAX_ROWS], nt = 0;
                    for (int i = 0; i < K; i++) if (d_ray[i] > 0 || mun[i] > 0) top[nt++] = i;
                    for (int i = 0; i < nt; i++) for (int j = i+1; j < nt; j++) {
                        int64_t di = d_ray[top[i]], dj = d_ray[top[j]];
                        if (dj > di || (dj == di && mun[top[j]] > mun[top[i]])) { int t = top[i]; top[i] = top[j]; top[j] = t; }
                    }
                    int lim = nt < 6 ? nt : 6;
                    for (int a = 0; a < lim; a++) for (int b = a+1; b < lim; b++)
                        for (int c = b+1; c < lim; c++) for (int d = c+1; d < lim; d++)
                            if (certify_simplex_4_or_5(&ext, top[a], top[b], top[c], top[d], 1)) return 2;
                }
            }
        }
    }
    if (best_mu && best_k && best_mg) {
        const int64_t *src_v[2] = {mun, d_ray};
        for (int vi = 0; vi < 2; vi++) {
            i128 raw[MAX_ROWS], max_raw = 0;
            for (int i = 0; i < K; i++) {
                if (src_v[vi][i] <= 0 || norms[i] <= 0) { raw[i] = 0; continue; }
                raw[i] = (i128)div_i128_i64((i128)src_v[vi][i]*SCALE, norms[i]);
                if (raw[i] > max_raw) max_raw = raw[i];
            }
            if (max_raw <= 0) continue;
            int64_t tmp_mu[MAX_ROWS]; const i128 TOP_S = 100000000LL;
            if (max_raw <= (i128)9000000000000000000LL) {
                int64_t mr64 = (int64_t)max_raw;
                for (int i = 0; i < K; i++) tmp_mu[i] = div_i128_i64(raw[i]*TOP_S, mr64);
            } else {
                for (int i = 0; i < K; i++) tmp_mu[i] = (int64_t)(raw[i]*TOP_S / max_raw);
            }
            int64_t mg = eval_mid_margin(&ext, tmp_mu);
            if (mg > *best_mg) { *best_mg = mg; *best_k = K; memcpy(best_mu, tmp_mu, (size_t)K * sizeof(int64_t)); }
        }
    }
    if (allow_gram && append_d && try_exact_gram23_cert(bb, rb, &ext)) return 1;
    if (allow_farkas && append_d && try_exact_farkas4_cert(bb, rb, &ext)) return 1;
    return 0;
}

/* ============================================================================
 * Inner 6D Exact Replayer with Parent (hint_m, hint_mu) Caching & Exact u256 Vol
 * ============================================================================ */

typedef struct {
    int64_t nodes, n_infeas, n_t1, n_t2, budget;
    int max_d, max_depth, aborted;
    u256 vol6_cert;
} InnerCtx;

static void inner_recurse(const BodyBox3 *bb, const RelBox3 *rb, const Vec3Iv D[4], InnerCtx *ic, int depth,
                          int hint_m, const int64_t *hint_mu, int hint_k) {
    if (ic->aborted) return;
    ic->nodes++;
    if (ic->nodes > ic->budget) { ic->aborted = 1; return; }
    if (depth > ic->max_d) ic->max_d = depth;
    if (body_box_infeasible(bb) || rel_box_infeasible(bb, rb)) {
        ic->n_infeas++;
        ic->vol6_cert = u256_add(ic->vol6_cert, u256_mul128(body_vol(bb), rel_vol(rb)));
        return;
    }
    SysIv sys;
    build_sys8_rel(bb, rb, &sys);
    /* Fast O(1) parent (hint_m, hint_mu) cache hit */
    if (hint_mu && hint_m >= 0 && hint_m < 4 && hint_k == sys.m + 1) {
        SysIv ext = sys; ext.A[ext.m] = D[hint_m]; ext.b[ext.m] = iv_const(0); ext.m++;
        if (verify_mu_iv(&ext, hint_mu) || verify_mu_centered_iv(bb, rb, &ext, hint_mu)) {
            ic->n_t1++;
            ic->vol6_cert = u256_add(ic->vol6_cert, u256_mul128(body_vol(bb), rel_vol(rb)));
            return;
        }
    }
    int allow_gram = (depth >= 14), allow_farkas = (depth >= 24);
    int64_t best_mu[MAX_ROWS]; int best_k = 0; int64_t best_mg = 0; int best_m = hint_m;
    if (hint_m >= 0 && hint_m < 4) {
        int r = try_type1_cert(bb, rb, &sys, D[hint_m], 1, allow_gram, allow_farkas, best_mu, &best_k, &best_mg);
        if (r) { if (r == 1) ic->n_t1++; else ic->n_t2++; ic->vol6_cert = u256_add(ic->vol6_cert, u256_mul128(body_vol(bb), rel_vol(rb))); return; }
    }
    {
        int r = try_type1_cert(bb, rb, &sys, D[0], 0, 0, 0, NULL, NULL, NULL);
        if (r) { if (r == 1) ic->n_t1++; else ic->n_t2++; ic->vol6_cert = u256_add(ic->vol6_cert, u256_mul128(body_vol(bb), rel_vol(rb))); return; }
    }
    for (int m = 0; m < 4; m++) {
        if (m == hint_m) continue;
        int64_t old_mg = best_mg;
        int r = try_type1_cert(bb, rb, &sys, D[m], 1, allow_gram, allow_farkas, best_mu, &best_k, &best_mg);
        if (r) { if (r == 1) ic->n_t1++; else ic->n_t2++; ic->vol6_cert = u256_add(ic->vol6_cert, u256_mul128(body_vol(bb), rel_vol(rb))); return; }
        if (best_mg > old_mg) best_m = m;
    }
    if (depth >= ic->max_depth) { ic->aborted = 1; return; }
    int64_t wx = rb->dx.hi - rb->dx.lo, wy = rb->dy.hi - rb->dy.lo, wh = rb->h.hi - rb->h.lo;
    int64_t wqx = bb->qx.hi - bb->qx.lo, wqy = bb->qy.hi - bb->qy.lo, wzl = bb->zlo.hi - bb->zlo.lo;
    int64_t max_d = i64_max(wx, i64_max(wy, wh)), max_q = i64_max(wqx, i64_max(wqy, wzl));
    if (max_d >= max_q || max_d > 350000000LL) {
        RelBox3 c1 = *rb, c2 = *rb;
        if (wx >= wy && wx >= wh) { int64_t mid = rb->dx.lo + wx/2; c1.dx.hi = mid; c2.dx.lo = mid; }
        else if (wy >= wh)        { int64_t mid = rb->dy.lo + wy/2; c1.dy.hi = mid; c2.dy.lo = mid; }
        else                      { int64_t mid = rb->h.lo  + wh/2; c1.h.hi  = mid; c2.h.lo  = mid; }
        inner_recurse(bb, &c1, D, ic, depth+1, best_m, best_k ? best_mu : NULL, best_k);
        inner_recurse(bb, &c2, D, ic, depth+1, best_m, best_k ? best_mu : NULL, best_k);
    } else {
        BodyBox3 b1 = *bb, b2 = *bb;
        if (wqx >= wqy && wqx >= wzl) { int64_t mid = bb->qx.lo + wqx/2; b1.qx.hi = mid; b2.qx.lo = mid; }
        else if (wqy >= wzl)          { int64_t mid = bb->qy.lo + wqy/2; b1.qy.hi = mid; b2.qy.lo = mid; }
        else                          { int64_t mid = bb->zlo.lo + wzl/2; b1.zlo.hi = mid; b2.zlo.lo = mid; }
        inner_recurse(&b1, rb, D, ic, depth+1, best_m, best_k ? best_mu : NULL, best_k);
        inner_recurse(&b2, rb, D, ic, depth+1, best_m, best_k ? best_mu : NULL, best_k);
    }
}

/* ============================================================================
 * Binary-Split Certificate Tree Parser & 16-Thread Parallel Replay Engine
 * ============================================================================ */

typedef struct {
    BodyBox3 bb;
    int depth;
    int is_infeas;
    int is_regtet;
    int64_t D[4][3];
} LeafJob;

#define MAX_LEAVES 200000
static LeafJob g_leaves[MAX_LEAVES];
static int g_nleaves = 0, g_next_leaf = 0, g_done_leaves = 0;
static pthread_mutex_t g_lock = PTHREAD_MUTEX_INITIALIZER;

static int is_exact_reg_tet(const int64_t D[4][3]) {
    i128 n0 = (i128)D[0][0]*D[0][0] + (i128)D[0][1]*D[0][1] + (i128)D[0][2]*D[0][2];
    if (n0 <= 0) return 0;
    for (int m = 1; m < 4; m++) {
        i128 nm = (i128)D[m][0]*D[m][0] + (i128)D[m][1]*D[m][1] + (i128)D[m][2]*D[m][2];
        if (nm != n0) return 0;
    }
    for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) {
        i128 dot = (i128)D[i][0]*D[j][0] + (i128)D[i][1]*D[j][1] + (i128)D[i][2]*D[j][2];
        if (3 * dot != -n0) return 0;
    }
    return 1;
}

static void parse_tree_preorder(FILE *f, const BodyBox3 *bb, int depth, u128 *vol_acc) {
    char tok[32];
    for (;;) {
        int c = fgetc(f);
        if (c == EOF) die("unexpected EOF in certificate tree");
        if (c == ' ' || c == '\t' || c == '\r' || c == '\n') continue;
        if (c == '#') { while ((c = fgetc(f)) != EOF && c != '\n') {} continue; }
        ungetc(c, f);
        break;
    }
    if (fscanf(f, "%31s", tok) != 1) die("failed reading node tag");
    if (strcmp(tok, "S") == 0) {
        int axis = -1; long long mid_ll = 0;
        if (fscanf(f, "%d %lld", &axis, &mid_ll) != 2) die("malformed S node");
        int64_t mid = (int64_t)mid_ll;
        BodyBox3 c1 = *bb, c2 = *bb;
        if (axis == 0)      { if (!(bb->qx.lo < mid && mid < bb->qx.hi))   die("invalid qx split");  c1.qx.hi = mid;  c2.qx.lo = mid; }
        else if (axis == 1) { if (!(bb->qy.lo < mid && mid < bb->qy.hi))   die("invalid qy split");  c1.qy.hi = mid;  c2.qy.lo = mid; }
        else if (axis == 2) { if (!(bb->zlo.lo < mid && mid < bb->zlo.hi)) die("invalid zlo split"); c1.zlo.hi = mid; c2.zlo.lo = mid; }
        else die("invalid split axis");
        parse_tree_preorder(f, &c1, depth + 1, vol_acc);
        parse_tree_preorder(f, &c2, depth + 1, vol_acc);
    } else if (strcmp(tok, "I") == 0) {
        if (g_nleaves >= MAX_LEAVES) die("MAX_LEAVES exceeded");
        LeafJob *lj = &g_leaves[g_nleaves++];
        memset(lj, 0, sizeof(*lj)); lj->bb = *bb; lj->depth = depth; lj->is_infeas = 1;
        *vol_acc += body_vol(bb);
    } else if (strcmp(tok, "C") == 0) {
        if (g_nleaves >= MAX_LEAVES) die("MAX_LEAVES exceeded");
        LeafJob *lj = &g_leaves[g_nleaves++];
        memset(lj, 0, sizeof(*lj)); lj->bb = *bb; lj->depth = depth; lj->is_infeas = 0;
        for (int m = 0; m < 4; m++) {
            long long x, y, z;
            if (fscanf(f, "%lld %lld %lld", &x, &y, &z) != 3) die("malformed C node");
            lj->D[m][0] = (int64_t)x; lj->D[m][1] = (int64_t)y; lj->D[m][2] = (int64_t)z;
            if (lj->D[m][0] == 0 && lj->D[m][1] == 0 && lj->D[m][2] == 0) die("zero witness vector");
            if (i64_abs(lj->D[m][0]) > 4*SCALE || i64_abs(lj->D[m][1]) > 4*SCALE || i64_abs(lj->D[m][2]) > 4*SCALE)
                die("witness coordinate out of range");
        }
        lj->is_regtet = is_exact_reg_tet(lj->D);
        *vol_acc += body_vol(bb);
    } else {
        die("unknown node tag in certificate tree");
    }
}

typedef struct {
    int64_t outer_infeas, outer_cert, outer_cert_regtet, outer_fail;
    int64_t inner_infeas, inner_t1, inner_t2;
    int max_outer_d, max_inner_d;
    u128 vol_body_cert;
} ReplayStats;

static void *worker_replay(void *arg) {
    ReplayStats *st = (ReplayStats *)arg;
    memset(st, 0, sizeof(*st));
    RelBox3 rroot = {iv_make(-2*SCALE, 2*SCALE), iv_make(-2*SCALE, 2*SCALE), iv_make(0LL, 2*SCALE)};
    u128 rvol = rel_vol(&rroot);

    for (;;) {
        int idx;
        pthread_mutex_lock(&g_lock);
        if (g_next_leaf >= g_nleaves) { pthread_mutex_unlock(&g_lock); break; }
        idx = g_next_leaf++;
        pthread_mutex_unlock(&g_lock);

        const LeafJob *lj = &g_leaves[idx];
        if (lj->depth > st->max_outer_d) st->max_outer_d = lj->depth;
        if (lj->is_infeas) {
            if (body_box_infeasible(&lj->bb)) {
                st->outer_infeas++; st->vol_body_cert += body_vol(&lj->bb);
            } else {
                st->outer_fail++;
                fprintf(stderr, "  REPLAY FAIL: I-leaf %d is NOT body-infeasible!\n", idx);
            }
        } else {
            Vec3Iv D[4];
            for (int m = 0; m < 4; m++) {
                D[m].x = iv_const(lj->D[m][0]); D[m].y = iv_const(lj->D[m][1]); D[m].z = iv_const(lj->D[m][2]);
            }
            u256 total_vol6 = u256_mul128(body_vol(&lj->bb), rvol);
            InnerCtx ic; memset(&ic, 0, sizeof(ic));
            ic.budget = 600000; ic.max_depth = 60; ic.vol6_cert = u256_zero();
            inner_recurse(&lj->bb, &rroot, D, &ic, 0, 0, NULL, 0);
            if (!ic.aborted && u256_eq(ic.vol6_cert, total_vol6)) {
                st->outer_cert++;
                if (lj->is_regtet) st->outer_cert_regtet++;
                st->inner_infeas += ic.n_infeas;
                st->inner_t1     += ic.n_t1;
                st->inner_t2     += ic.n_t2;
                if (ic.max_d > st->max_inner_d) st->max_inner_d = ic.max_d;
                st->vol_body_cert += body_vol(&lj->bb);
            } else {
                st->outer_fail++;
                fprintf(stderr, "  REPLAY FAIL: C-leaf %d d=%d aborted=%d nodes=%lld qx=[%lld,%lld] qy=[%lld,%lld] zlo=[%lld,%lld]\n",
                        idx, lj->depth, ic.aborted, (long long)ic.nodes,
                        (long long)lj->bb.qx.lo, (long long)lj->bb.qx.hi,
                        (long long)lj->bb.qy.lo, (long long)lj->bb.qy.hi,
                        (long long)lj->bb.zlo.lo, (long long)lj->bb.zlo.hi);
            }
        }
        pthread_mutex_lock(&g_lock);
        g_done_leaves++;
        if (g_done_leaves % 500 == 0 || g_done_leaves == g_nleaves) {
            printf("  replay progress: %d / %d certificate leaves verified\n", g_done_leaves, g_nleaves);
            fflush(stdout);
        }
        pthread_mutex_unlock(&g_lock);
    }
    return NULL;
}

static void print_u128(u128 v) {
    char buf[64]; int pos = 0;
    if (v == 0) { putchar('0'); return; }
    while (v > 0) { buf[pos++] = (char)('0' + (v % 10)); v /= 10; }
    while (pos > 0) putchar(buf[--pos]);
}

int main(int argc, char **argv) {
    int n_threads = 16;
    if (argc >= 2) n_threads = atoi(argv[1]);
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 64) n_threads = 64;

    char path_buf[1024];
    const char *wit_path = "branch_b_witnesses.txt";
    if (argc >= 3) {
        wit_path = argv[2];
    } else {
        FILE *probe = fopen(wit_path, "r");
        if (probe) { fclose(probe); }
        else {
            const char *slash = strrchr(argv[0], '/');
            if (slash) {
                size_t dlen = (size_t)(slash - argv[0]);
                if (dlen + 32 < sizeof(path_buf)) {
                    memcpy(path_buf, argv[0], dlen);
                    snprintf(path_buf + dlen, sizeof(path_buf) - dlen, "/branch_b_witnesses.txt");
                    wit_path = path_buf;
                }
            }
        }
    }

    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);
    init_branch_b_constants();

    Iv QX_ROOT  = iv_make(-620000000LL,  860000000LL);
    Iv QY_ROOT  = iv_make(0LL,           840000000LL);
    Iv ZLO_ROOT = iv_make(-SCALE,       -343000000LL);
    if (QX_ROOT.lo  > iv_sub(G_RT, G_SQRT3).lo)             die("QX_ROOT.lo too large");
    if (QX_ROOT.hi  < iv_add(G_SLAB_LO[2], G_SQRT3).hi)     die("QX_ROOT.hi too small");
    if (QY_ROOT.hi  < iv_sub(G_SQRT3, iv_rat(210, 233)).hi) die("QY_ROOT.hi too small");
    if (ZLO_ROOT.hi < G_ZMAX.hi - 2 * SCALE)                die("ZLO_ROOT.hi too small");

    BodyBox3 broot = {QX_ROOT, QY_ROOT, ZLO_ROOT};
    u128 total_bvol = body_vol(&broot);

    FILE *f = fopen(wit_path, "r");
    if (!f) { fprintf(stderr, "FATAL: cannot open witness file %s\n", wit_path); return 1; }
    u128 parsed_vol = 0;
    parse_tree_preorder(f, &broot, 0, &parsed_vol);
    /* Verify zero trailing tokens in certificate tree */
    char extra[16];
    if (fscanf(f, "%15s", extra) == 1) die("trailing tokens after certificate tree root");
    fclose(f);
    if (parsed_vol != total_bvol) die("parsed tree 3D volume mismatch");

    printf("Parsed & validated exact binary-split tree %s: %d leaves (exact u128 3D volume match)\n", wit_path, g_nleaves);
    printf("Replaying all %d leaves with exact zero-float 6D verifier (%d threads)...\n", g_nleaves, n_threads);
    fflush(stdout);

    pthread_t th[64]; ReplayStats st[64], tot;
    for (int t = 0; t < n_threads; t++) pthread_create(&th[t], NULL, worker_replay, &st[t]);
    memset(&tot, 0, sizeof(tot));
    for (int t = 0; t < n_threads; t++) {
        pthread_join(th[t], NULL);
        tot.outer_infeas += st[t].outer_infeas; tot.outer_cert += st[t].outer_cert;
        tot.outer_cert_regtet += st[t].outer_cert_regtet; tot.outer_fail += st[t].outer_fail;
        tot.inner_infeas += st[t].inner_infeas; tot.inner_t1 += st[t].inner_t1; tot.inner_t2 += st[t].inner_t2;
        tot.vol_body_cert += st[t].vol_body_cert;
        if (st[t].max_outer_d > tot.max_outer_d) tot.max_outer_d = st[t].max_outer_d;
        if (st[t].max_inner_d > tot.max_inner_d) tot.max_inner_d = st[t].max_inner_d;
    }

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    int64_t elapsed_ms = (int64_t)(ts1.tv_sec - ts0.tv_sec) * 1000LL + (int64_t)(ts1.tv_nsec - ts0.tv_nsec) / 1000000LL;
    int vol_ok = (tot.vol_body_cert == total_bvol);

    printf("\n=== BRANCH B (ZERO-FLOAT REPLAY VERIFICATION) CERTIFICATION SUMMARY ===\n");
    printf("  Outer body boxes infeasible:   %lld\n", (long long)tot.outer_infeas);
    printf("  Outer body boxes certified:    %lld (%lld exact reg-tet, %lld general 4-dir; each with exact inner 6D vol!)\n",
           (long long)tot.outer_cert, (long long)tot.outer_cert_regtet, (long long)(tot.outer_cert - tot.outer_cert_regtet));
    printf("  Outer FAILURES:                %lld\n", (long long)tot.outer_fail);
    printf("  Inner 6D infeasible killed:    %lld\n", (long long)tot.inner_infeas);
    printf("  Inner 6D Type 1 (CS ext):      %lld\n", (long long)tot.inner_t1);
    printf("  Inner 6D Type 2 (simplex):     %lld\n", (long long)tot.inner_t2);
    printf("  Max outer depth / inner depth: %d / %d\n", tot.max_outer_d, tot.max_inner_d);
    printf("  Total outer 3D vol:            "); print_u128(total_bvol); putchar('\n');
    printf("  Certified outer 3D vol:        "); print_u128(tot.vol_body_cert); putchar('\n');
    printf("  Outer 3D Volume conserved:     %s\n", vol_ok ? "EXACT TRUE" : "MISMATCH");
    printf("  Elapsed:                       %lld.%03lld s\n", (long long)(elapsed_ms / 1000), (long long)(elapsed_ms % 1000));

    if (tot.outer_fail != 0 || !vol_ok) { printf("BRANCH B STATUS: FAILED\n"); return 1; }
    printf("BRANCH B STATUS: VERIFIED PASS (ZERO FLOAT TRUST, ZERO TRIG, EXACT U128+U256 VOL)\n");
    return 0;
}
