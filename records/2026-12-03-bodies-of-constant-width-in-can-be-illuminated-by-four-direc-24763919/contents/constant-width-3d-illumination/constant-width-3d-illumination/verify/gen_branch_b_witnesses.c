/*
 * Offline parallel certificate generator for Branch B of c(K) <= 4
 * (four-direction illumination of all 3D bodies of constant width).
 *
 * NOT part of the trusted verification kernel:
 *   - Uses 16-core dynamic work-stealing over a binary split tree of Q_root,
 *     fast float64 boundary-cone sampling + minimax hill-climb, bad-leaf-first
 *     rejection, and exact integer-interval verification (with parent
 *     (best_m, best_mu) caching) to synthesize a complete binary-split
 *     certificate tree `branch_b_witnesses.txt` covering Q_root.
 *   - Every emitted leaf is subsequently replayed and independently certified
 *     from scratch by the minimal zero-float/zero-libm verifier `certify_branch_b.c`.
 *
 * Build: clang -O3 -Wall -Wextra -Werror -pthread gen_branch_b_witnesses.c -lm -o gen_branch_b_witnesses
 * Run:   ./gen_branch_b_witnesses 16 branch_b_witnesses.txt
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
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
    u128 a0 = (uint64_t)a, a1 = a >> 64;
    u128 b0 = (uint64_t)b, b1 = b >> 64;
    u128 p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    u128 mid = (p00 >> 64) + (u128)(uint64_t)p01 + (u128)(uint64_t)p10;
    u256 r;
    r.lo = ((u128)(uint64_t)mid << 64) | (u128)(uint64_t)p00;
    r.hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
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
    if (a >= -(i128)9000000000000000000LL && a <= (i128)9000000000000000000LL)
        return (int64_t)a / d;
    return (int64_t)(a / (i128)d);
}
static inline int64_t div_floor_128(i128 a, i128 d) {
    if (d <= 0) die("div_floor_128 d <= 0");
    if (a >= -(i128)9000000000000000000LL && a <= (i128)9000000000000000000LL && d <= (i128)9000000000000000000LL) {
        int64_t a64 = (int64_t)a, d64 = (int64_t)d;
        int64_t q = a64 / d64, r = a64 - q * d64;
        return (r < 0) ? (q - 1) : q;
    }
    i128 q = a / d, r = a - q * d;
    if (r < 0) q -= 1;
    return (int64_t)q;
}
static inline int64_t div_ceil_128(i128 a, i128 d) {
    if (d <= 0) die("div_ceil_128 d <= 0");
    if (a >= -(i128)9000000000000000000LL && a <= (i128)9000000000000000000LL && d <= (i128)9000000000000000000LL) {
        int64_t a64 = (int64_t)a, d64 = (int64_t)d;
        int64_t q = a64 / d64, r = a64 - q * d64;
        return (r > 0) ? (q + 1) : q;
    }
    i128 q = a / d, r = a - q * d;
    if (r > 0) q += 1;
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
    int bits = 128 - __builtin_clzll(hi);
    u128 x = (u128)1 << ((bits + 1) >> 1);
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
static inline Iv iv_make(int64_t lo, int64_t hi) { if (lo > hi) die("iv_make"); Iv r = {lo, hi}; return r; }
static inline Iv iv_rat(int64_t num, int64_t den) {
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
static inline int64_t iv_abs_hi(Iv a) { int64_t m = a.lo < 0 ? -a.lo : a.lo; int64_t n = a.hi < 0 ? -a.hi : a.hi; return m > n ? m : n; }
static inline Vec3Iv v3_sub(Vec3Iv a, Vec3Iv b) { Vec3Iv r = {iv_sub(a.x, b.x), iv_sub(a.y, b.y), iv_sub(a.z, b.z)}; return r; }
static inline Iv v3_dot(Vec3Iv a, Vec3Iv b) { return iv_add(iv_add(iv_mul(a.x, b.x), iv_mul(a.y, b.y)), iv_mul(a.z, b.z)); }
static inline Iv v3_norm2(Vec3Iv a) { return iv_add(iv_add(iv_sq(a.x), iv_sq(a.y)), iv_sq(a.z)); }

/* Exact Branch B geometry constants */
static Iv G_SQRT3, G_RT, G_ZMAX;
static Vec3Iv G_BALLS6[6], G_SLABS5[5];
static Iv G_SLAB_LO[5], G_SLAB_HI[5];
static double F_BALLS6[6][3], F_SLABS5[5][3], F_SLAB_LO[5], F_SLAB_HI[5];

static void init_branch_b_constants(void) {
    if (208LL*208LL + 105LL*105LL != 233LL*233LL) die("triple 1");
    if (24LL*24LL + 7LL*7LL != 25LL*25LL) die("triple 2");
    if (!(7LL * 233LL < 105LL * 25LL)) die("arc inclusion");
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
    G_SLABS5[0] = (Vec3Iv){c0, s0, iv_const(0)};           G_SLAB_HI[0] = iv_const(SCALE);       G_SLAB_LO[0] = iv_const(-SCALE);
    G_SLABS5[1] = (Vec3Iv){c0, iv_neg(s0), iv_const(0)};   G_SLAB_HI[1] = iv_const(SCALE);       G_SLAB_LO[1] = iv_const(-SCALE);
    G_SLABS5[2] = (Vec3Iv){iv_const(SCALE), iv_const(0), iv_const(0)}; G_SLAB_HI[2] = G_RT;      G_SLAB_LO[2] = iv_rat(-183, 208);
    G_SLABS5[3] = (Vec3Iv){c3, s3, iv_const(0)};           G_SLAB_HI[3] = iv_rat(699, 650);      G_SLAB_LO[3] = iv_rat(-601, 650);
    G_SLABS5[4] = (Vec3Iv){c3, iv_neg(s3), iv_const(0)};   G_SLAB_HI[4] = iv_rat(699, 650);      G_SLAB_LO[4] = iv_rat(-601, 650);

    for (int i = 0; i < 6; i++) {
        F_BALLS6[i][0] = 0.5e-9 * (G_BALLS6[i].x.lo + G_BALLS6[i].x.hi);
        F_BALLS6[i][1] = 0.5e-9 * (G_BALLS6[i].y.lo + G_BALLS6[i].y.hi);
        F_BALLS6[i][2] = 0.5e-9 * (G_BALLS6[i].z.lo + G_BALLS6[i].z.hi);
    }
    for (int s = 0; s < 5; s++) {
        F_SLABS5[s][0] = 0.5e-9 * (G_SLABS5[s].x.lo + G_SLABS5[s].x.hi);
        F_SLABS5[s][1] = 0.5e-9 * (G_SLABS5[s].y.lo + G_SLABS5[s].y.hi);
        F_SLABS5[s][2] = 0.5e-9 * (G_SLABS5[s].z.lo + G_SLABS5[s].z.hi);
        F_SLAB_LO[s]   = 0.5e-9 * (G_SLAB_LO[s].lo + G_SLAB_LO[s].hi);
        F_SLAB_HI[s]   = 0.5e-9 * (G_SLAB_HI[s].lo + G_SLAB_HI[s].hi);
    }
}

typedef struct {
    Vec3Iv D[4];
    int64_t Dm[4][3];
    double Df[4][3]; /* Unit-normalized float64 directions for fast heuristic scoring ONLY */
} DirSet;

#define MAX_QUATS 1024
#define N_ATLAS 9
static DirSet G_QUATS[MAX_QUATS];
static DirSet G_ATLAS[N_ATLAS];
static int G_NQUATS = 0, G_NREG = 0;

static const int64_t G_ATLAS_QX[N_ATLAS] = {
    -330000000LL, -140000000LL, -25000000LL, -7000000LL,
      11000000LL,   29000000LL,  47000000LL, 130000000LL, 330000000LL
};
static const int64_t G_ATLAS_LO[N_ATLAS] = {
    -540000000LL, -245000000LL, -42000000LL, -22000000LL, -8000000LL,
      14000000LL,   32000000LL,  48000000LL, 190000000LL
};
static const int64_t G_ATLAS_HI[N_ATLAS] = {
    -220000000LL,  -28000000LL, -10000000LL,   8000000LL, 26000000LL,
      44000000LL,   64000000LL, 215000000LL, 520000000LL
};

static void sync_dirset_from_int(DirSet *ds) {
    for (int m = 0; m < 4; m++) {
        ds->D[m].x = iv_const(ds->Dm[m][0]);
        ds->D[m].y = iv_const(ds->Dm[m][1]);
        ds->D[m].z = iv_const(ds->Dm[m][2]);
        double x = (double)ds->Dm[m][0], y = (double)ds->Dm[m][1], z = (double)ds->Dm[m][2];
        double n = sqrt(x*x + y*y + z*z);
        if (n < 1.0) die("zero direction");
        ds->Df[m][0] = x / n; ds->Df[m][1] = y / n; ds->Df[m][2] = z / n;
    }
}

static void sync_dirset_from_double(DirSet *ds) {
    for (int m = 0; m < 4; m++) {
        double x = ds->Df[m][0], y = ds->Df[m][1], z = ds->Df[m][2];
        double n = sqrt(x*x + y*y + z*z);
        if (n < 1e-12) die("zero double dir");
        ds->Df[m][0] = x / n; ds->Df[m][1] = y / n; ds->Df[m][2] = z / n;
        ds->Dm[m][0] = (int64_t)llround(ds->Df[m][0] * (double)SCALE);
        ds->Dm[m][1] = (int64_t)llround(ds->Df[m][1] * (double)SCALE);
        ds->Dm[m][2] = (int64_t)llround(ds->Df[m][2] * (double)SCALE);
        ds->D[m].x = iv_const(ds->Dm[m][0]);
        ds->D[m].y = iv_const(ds->Dm[m][1]);
        ds->D[m].z = iv_const(ds->Dm[m][2]);
    }
}

static int gcd_i(int a, int b) { a = a < 0 ? -a : a; b = b < 0 ? -b : b; while (b) { int t = a % b; a = b; b = t; } return a; }

static void init_quat_lib(void) {
    static const int base[4][3] = {{1,1,1},{1,-1,-1},{-1,1,-1},{-1,-1,1}};
    G_NQUATS = 0;
    for (int Nmax = 1; Nmax <= 35; Nmax++) {
        for (int w = 0; w <= 5; w++) for (int a = -5; a <= 5; a++) for (int b = -5; b <= 5; b++) for (int c = -5; c <= 5; c++) {
            int N = w*w + a*a + b*b + c*c;
            if (N != Nmax) continue;
            if (w == 0 && (a < 0 || (a == 0 && (b < 0 || (b == 0 && c < 0))))) continue;
            if (gcd_i(gcd_i(w, a), gcd_i(b, c)) != 1) continue;
            int M[3][3] = {
                { w*w + a*a - b*b - c*c, 2*(a*b - c*w), 2*(a*c + b*w) },
                { 2*(a*b + c*w), w*w - a*a + b*b - c*c, 2*(b*c - a*w) },
                { 2*(a*c - b*w), 2*(b*c + a*w), w*w - a*a - b*b + c*c }
            };
            DirSet cand;
            for (int m = 0; m < 4; m++) {
                int64_t rx = -(int64_t)(M[0][0]*base[m][0] + M[0][1]*base[m][1] + M[0][2]*base[m][2]);
                int64_t ry = -(int64_t)(M[1][0]*base[m][0] + M[1][1]*base[m][1] + M[1][2]*base[m][2]);
                int64_t rz = -(int64_t)(M[2][0]*base[m][0] + M[2][1]*base[m][1] + M[2][2]*base[m][2]);
                /* Exact integer multiple of -M(h)*v_m scaled by ~10^9/(2N) -> scale-invariant exact regular tetrahedron! */
                int64_t kscale = (SCALE / (2 * N)) > 0 ? (SCALE / (2 * N)) : 1;
                cand.Dm[m][0] = rx * kscale;
                cand.Dm[m][1] = ry * kscale;
                cand.Dm[m][2] = rz * kscale;
            }
            sync_dirset_from_int(&cand);
            int dup = 0;
            for (int k = 0; k < G_NQUATS; k++) {
                int all_m = 1;
                for (int i = 0; i < 4; i++) {
                    int ok = 0;
                    for (int j = 0; j < 4; j++) {
                        if (fabs(cand.Df[i][0] - G_QUATS[k].Df[j][0]) <= 0.05 &&
                            fabs(cand.Df[i][1] - G_QUATS[k].Df[j][1]) <= 0.05 &&
                            fabs(cand.Df[i][2] - G_QUATS[k].Df[j][2]) <= 0.05) { ok = 1; break; }
                    }
                    if (!ok) { all_m = 0; break; }
                }
                if (all_m) { dup = 1; break; }
            }
            if (!dup && G_NQUATS < MAX_QUATS) G_QUATS[G_NQUATS++] = cand;
        }
    }
    G_NREG = G_NQUATS;
    static const int64_t atlas_raw[N_ATLAS][4][3] = {
        {{-840000000LL,  518459256LL, -160000000LL},{ 260000000LL,  965608616LL,          0LL},{ 180000000LL, -620000000LL, -763675324LL},{ -60000000LL, -500000000LL,  863944443LL}},
        {{-902099035LL,  105410808LL,  418456561LL},{ 393249753LL,  901482456LL,  180787202LL},{-115404683LL, -140885454LL, -983276689LL},{ 208136136LL, -790774576LL,  575634362LL}},
        {{-875824064LL,  112991439LL,  469217587LL},{ 409658729LL,  892315988LL,  189609871LL},{-102207150LL, -111512132LL, -988493167LL},{ 194911993LL, -818371185LL,  540627338LL}},
        {{-870398371LL,  142735660LL,  471203997LL},{ 409326272LL,  898349246LL,  159438501LL},{-108517135LL, -134359799LL, -984972830LL},{ 198126052LL, -804407956LL,  560065986LL}},
        {{-805925623LL,  356812002LL,  472407752LL},{ 394912558LL,  916310042LL,  -66482915LL},{-152873451LL, -299535949LL, -941757889LL},{ 218141158LL, -687578686LL,  692567675LL}},
        {{-822949957LL,  242421371LL,  513794947LL},{ 419243393LL,  905232663LL,   69201169LL},{-117794876LL, -183335674LL, -975967416LL},{ 197362539LL, -780675665LL,  592953231LL}},
        {{-827557667LL,  124373100LL,  547430033LL},{ 435556255LL,  876842828LL,  203561791LL},{ -80842976LL,  -64219758LL, -994655838LL},{ 172829722LL, -858922759LL,  482059727LL}},
        {{-803162987LL,  129214935LL,  581577782LL},{ 447259288LL,  869431028LL,  209878101LL},{ -70989579LL,  -42512513LL, -996570703LL},{ 162414156LL, -875871133LL,  454391240LL}},
        {{-895781968LL,  212774232LL,  390258623LL},{ 482731521LL,  825844097LL,  291464930LL},{ -43256255LL,  -73600782LL, -996349246LL},{ 163146091LL, -872367116LL,  460824228LL}}
    };
    for (int k = 0; k < N_ATLAS; k++) {
        for (int m = 0; m < 4; m++) {
            G_ATLAS[k].Dm[m][0] = atlas_raw[k][m][0];
            G_ATLAS[k].Dm[m][1] = atlas_raw[k][m][1];
            G_ATLAS[k].Dm[m][2] = atlas_raw[k][m][2];
        }
        sync_dirset_from_int(&G_ATLAS[k]);
        if (G_NQUATS < MAX_QUATS) G_QUATS[G_NQUATS++] = G_ATLAS[k];
        if (G_NQUATS < MAX_QUATS) {
            DirSet tm = G_ATLAS[k];
            for (int m = 0; m < 4; m++) tm.Dm[m][1] = -tm.Dm[m][1];
            sync_dirset_from_int(&tm);
            G_QUATS[G_NQUATS++] = tm;
        }
    }
    printf("Generator library ready: %d exact reg-tets + %d atlas seeds/mirrors (%d total)\n",
           G_NREG, G_NQUATS - G_NREG, G_NQUATS);
}

/* ============================================================================
 * Exact Zero-Float Sound 6D Inner Certifier (IDENTICAL to certify_branch_b.c!)
 * ============================================================================ */

typedef struct { Iv qx, qy, zlo; int depth; } BodyBox3;
typedef struct { Iv dx, dy, h;   int depth; } RelBox3;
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
    for (int i = 0; i < 6; i++) {
        Vec3Iv d = v3_sub(xv, G_BALLS6[i]);
        sys->A[k] = d; sys->b[k] = iv_div_const_pos(v3_norm2(d), 4); k++;
    }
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
    while (big > (i128)500000000000000000LL) {
        lhs_lo >>= 1; axm = (axm + 1) >> 1; aym = (aym + 1) >> 1; azm = (azm + 1) >> 1; big >>= 1;
    }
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

    /* Bound A (triangle inequality, works down to r_m = 0 for Farkas rays) */
    i128 err_lin_L = div_ceil_scale((i128)iv_abs_hi(g_Ld.x) * rdx) + div_ceil_scale((i128)iv_abs_hi(g_Ld.y) * rdy) + div_ceil_scale((i128)iv_abs_hi(g_Ld.z) * rh)
                   + div_ceil_scale((i128)iv_abs_hi(g_Lq.x) * rqx) + div_ceil_scale((i128)iv_abs_hi(g_Lq.y) * rqy) + div_ceil_scale((i128)iv_abs_hi(g_Lq.z) * rzl);
    if ((i128)L_m.lo - (i128)nr.hi - err_lin_L - (i128)delta_hi.hi > 0) return 1;

    /* Bound B (concavity of sqrt) */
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

static int check_mun_iv(const BodyBox3 *bb, const RelBox3 *rb, const SysIv *ext, const int64_t *mun, const int64_t *norms) {
    int K = ext->m;
    i128 raw[MAX_ROWS], max_raw = 0;
    for (int i = 0; i < K; i++) {
        if (mun[i] <= 0 || norms[i] <= 0) { raw[i] = 0; continue; }
        raw[i] = (i128)div_i128_i64((i128)mun[i] * SCALE, norms[i]);
        if (raw[i] > max_raw) max_raw = raw[i];
    }
    if (max_raw <= 0) return 0;
    int64_t mu_int[MAX_ROWS];
    const i128 TOP_S = 100000000LL;
    if (max_raw <= (i128)9000000000000000000LL) {
        int64_t mr64 = (int64_t)max_raw;
        for (int i = 0; i < K; i++) mu_int[i] = div_i128_i64(raw[i] * TOP_S, mr64);
    } else {
        for (int i = 0; i < K; i++) mu_int[i] = (int64_t)(raw[i] * TOP_S / max_raw);
    }
    return verify_mu_iv(ext, mu_int) || verify_mu_centered_iv(bb, rb, ext, mu_int);
}

static Iv det3_rows_iv(Vec3Iv r0, Vec3Iv r1, Vec3Iv r2) {
    Iv t0 = iv_mul(r0.x, iv_sub(iv_mul(r1.y, r2.z), iv_mul(r1.z, r2.y)));
    Iv t1 = iv_mul(r0.y, iv_sub(iv_mul(r1.z, r2.x), iv_mul(r1.x, r2.z)));
    Iv t2 = iv_mul(r0.z, iv_sub(iv_mul(r1.x, r2.y), iv_mul(r1.y, r2.x)));
    return iv_add(iv_add(t0, t1), t2);
}
static Vec3Iv solve3_cramer_iv(Vec3Iv c0, Vec3Iv c1, Vec3Iv c2, Iv r0, Iv r1, Iv r2, Iv det) {
    Vec3Iv col_r = {r0, r1, r2}, col_x = {c0.x, c1.x, c2.x}, col_y = {c0.y, c1.y, c2.y}, col_z = {c0.z, c1.z, c2.z};
    Vec3Iv u;
    u.x = iv_div(det3_rows_iv(col_r, col_y, col_z), det);
    u.y = iv_div(det3_rows_iv(col_x, col_r, col_z), det);
    u.z = iv_div(det3_rows_iv(col_x, col_y, col_r), det);
    return u;
}
static int certify_simplex_4_or_5(const SysIv *ext, int r0, int r1, int r2, int r3, int allow_slice) {
    int r[4] = {r0, r1, r2, r3};
    Iv d[4]; int sgn[4];
    for (int k = 0; k < 4; k++) {
        int a = r[(k+1)&3], b = r[(k+2)&3], c = r[(k+3)&3];
        d[k] = det3_rows_iv(ext->A[a], ext->A[b], ext->A[c]);
        if (d[k].lo <= 0 && d[k].hi >= 0) return 0;
        sgn[k] = (d[k].lo > 0) ? 1 : -1;
    }
    if (!(sgn[0] == -sgn[1] && sgn[1] == -sgn[2] && sgn[2] == -sgn[3])) return 0;
    Vec3Iv V[4]; int n_bad = 0, bad_k = -1;
    for (int k = 0; k < 4; k++) {
        int a = r[(k+1)&3], b = r[(k+2)&3], c = r[(k+3)&3];
        V[k] = solve3_cramer_iv(ext->A[a], ext->A[b], ext->A[c], ext->b[a], ext->b[b], ext->b[c], d[k]);
        if (v3_norm2(V[k]).hi >= SCALE) { n_bad++; bad_k = k; }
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
            if (de.lo <= 0 && de.hi >= 0) { ok = 0; break; }
            Vec3Iv W = solve3_cramer_iv(ext->A[f1], ext->A[f2], ext->A[e], ext->b[f1], ext->b[f2], ext->b[e], de);
            if (v3_norm2(W).hi >= SCALE) ok = 0;
        }
        if (ok) return 1;
    }
    return 0;
}

static int try_exact_farkas4_cert(const BodyBox3 *bb, const RelBox3 *rb, const SysIv *ext) {
    int K = ext->m, r3 = K - 1;
    int64_t ax[MAX_ROWS], ay[MAX_ROWS], az[MAX_ROWS], bv[MAX_ROWS];
    for (int i = 0; i < K; i++) {
        ax[i] = (ext->A[i].x.lo + ext->A[i].x.hi) >> 11;
        ay[i] = (ext->A[i].y.lo + ext->A[i].y.hi) >> 11;
        az[i] = (ext->A[i].z.lo + ext->A[i].z.hi) >> 11;
        bv[i] = (ext->b[i].lo   + ext->b[i].hi)   >> 11;
    }
    int64_t cx[MAX_ROWS], cy[MAX_ROWS], cz[MAX_ROWS], dr3[MAX_ROWS][MAX_ROWS];
    for (int i = 0; i < r3; i++) {
        cx[i] = (ay[i]*az[r3] - az[i]*ay[r3]) >> 20;
        cy[i] = (az[i]*ax[r3] - ax[i]*az[r3]) >> 20;
        cz[i] = (ax[i]*ay[r3] - ay[i]*ax[r3]) >> 20;
    }
    for (int i = 0; i < r3; i++) {
        dr3[i][i] = 0;
        for (int j = i + 1; j < r3; j++) {
            int64_t v = (ax[i]*cx[j] + ay[i]*cy[j] + az[i]*cz[j]) >> 20;
            dr3[i][j] = v; dr3[j][i] = -v;
        }
    }
    int64_t mu[MAX_ROWS];
    for (int i = 0; i < r3; i++) for (int j = i + 1; j < r3; j++) {
        int64_t d2 = dr3[i][j]; if (d2 == 0) continue;
        int64_t pijx = (ay[i]*az[j] - az[i]*ay[j]) >> 20, pijy = (az[i]*ax[j] - ax[i]*az[j]) >> 20, pijz = (ax[i]*ay[j] - ay[i]*ax[j]) >> 20;
        int sgn = (d2 > 0) ? 1 : -1;
        for (int k = j + 1; k < r3; k++) {
            int64_t d0 = dr3[j][k]; if ((d0 > 0 ? 1 : (d0 < 0 ? -1 : 0)) != sgn) continue;
            int64_t d1 = -dr3[i][k]; if ((d1 > 0 ? 1 : (d1 < 0 ? -1 : 0)) != sgn) continue;
            int64_t d3 = -((ax[k]*pijx + ay[k]*pijy + az[k]*pijz) >> 20);
            if ((d3 > 0 ? 1 : (d3 < 0 ? -1 : 0)) != sgn) continue;
            int64_t m0 = sgn*d0, m1 = sgn*d1, m2 = sgn*d2, m3 = sgn*d3;
            if ((i128)m0*bv[i] + (i128)m1*bv[j] + (i128)m2*bv[k] + (i128)m3*bv[r3] <= 0) continue;
            int64_t mx = i64_max(i64_max(m0, m1), i64_max(m2, m3));
            if (mx <= 0) continue;
            memset(mu, 0, sizeof(mu));
            mu[i] = div_i128_i64((i128)m0 * 100000000LL, mx);
            mu[j] = div_i128_i64((i128)m1 * 100000000LL, mx);
            mu[k] = div_i128_i64((i128)m2 * 100000000LL, mx);
            mu[r3] = div_i128_i64((i128)m3 * 100000000LL, mx);
            if (verify_mu_iv(ext, mu) || verify_mu_centered_iv(bb, rb, ext, mu)) return 1;
        }
    }
    return 0;
}

static int try_exact_gram23_cert(const BodyBox3 *bb, const RelBox3 *rb, const SysIv *ext) {
    int K = ext->m, r2 = K - 1;
    int64_t ax[MAX_ROWS], ay[MAX_ROWS], az[MAX_ROWS], bv[MAX_ROWS];
    for (int i = 0; i < K; i++) {
        ax[i] = (ext->A[i].x.lo + ext->A[i].x.hi) >> 1;
        ay[i] = (ext->A[i].y.lo + ext->A[i].y.hi) >> 1;
        az[i] = (ext->A[i].z.lo + ext->A[i].z.hi) >> 1;
        bv[i] = (ext->b[i].lo   + ext->b[i].hi)   >> 1;
    }
    int64_t mu[MAX_ROWS];
    int64_t g11 = (int64_t)(((i128)ax[r2]*ax[r2] + (i128)ay[r2]*ay[r2] + (i128)az[r2]*az[r2]) >> 30);
    if (g11 > 1000000LL) {
        for (int i = 0; i < r2; i++) {
            if (bv[i] <= 0) continue;
            int64_t g01 = (int64_t)(((i128)ax[i]*ax[r2] + (i128)ay[i]*ay[r2] + (i128)az[i]*az[r2]) >> 30);
            if (g01 >= 0) continue;
            int64_t m0 = g11, m1 = -g01, mx = m0 > m1 ? m0 : m1;
            memset(mu, 0, sizeof(mu));
            mu[i]  = div_i128_i64((i128)m0 * 100000000LL, mx);
            mu[r2] = div_i128_i64((i128)m1 * 100000000LL, mx);
            if (verify_mu_iv(ext, mu) || verify_mu_centered_iv(bb, rb, ext, mu)) return 1;
        }
    }
    const int64_t Q30 = (1LL << 30);
    for (int i = 0; i < r2; i++) for (int j = i + 1; j < r2; j++) {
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
        int64_t mx = i64_max(m0, i64_max(m1, m2));
        if (mx <= 0) continue;
        memset(mu, 0, sizeof(mu));
        mu[i]  = div_i128_i64((i128)m0 * 100000000LL, mx);
        mu[j]  = div_i128_i64((i128)m1 * 100000000LL, mx);
        mu[r2] = div_i128_i64((i128)m2 * 100000000LL, mx);
        if (verify_mu_iv(ext, mu) || verify_mu_centered_iv(bb, rb, ext, mu)) return 1;
    }
    return 0;
}

static int64_t eval_mid_margin(const SysIv *ext, const int64_t *mu) {
    int K = ext->m;
    i128 L = 0, rx = 0, ry = 0, rz = 0;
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
           rz > (i128)100000000000000000LL || rz < -(i128)100000000000000000LL) {
        L >>= 2; rx >>= 2; ry >>= 2; rz >>= 2;
    }
    i128 nr = (i128)isqrt_ceil_u128((u128)(rx*rx + ry*ry + rz*rz));
    if (L <= nr) return -1;
    return (int64_t)(((L - nr) * 1000000LL) / (L + 1));
}

static int try_type1_cert(const BodyBox3 *bb, const RelBox3 *rb, const SysIv *sys, Vec3Iv d_m, int append_d,
                          int allow_gram, int allow_farkas, int64_t *best_mu, int *best_k, int64_t *best_mg) {
    SysIv ext = *sys;
    if (append_d) { ext.A[ext.m] = d_m; ext.b[ext.m] = iv_const(0); ext.m++; }
    int K = ext.m;
    int64_t nx[MAX_ROWS], ny[MAX_ROWS], nz[MAX_ROWS], nb[MAX_ROWS], norms[MAX_ROWS], mu_int[MAX_ROWS];
    const int64_t Q28 = (1LL << 28);
    for (int i = 0; i < K; i++) {
        int64_t ax = (ext.A[i].x.lo + ext.A[i].x.hi) >> 1;
        int64_t ay = (ext.A[i].y.lo + ext.A[i].y.hi) >> 1;
        int64_t az = (ext.A[i].z.lo + ext.A[i].z.hi) >> 1;
        int64_t bv = (ext.b[i].lo   + ext.b[i].hi)   >> 1;
        int64_t ni = (int64_t)isqrt_floor_u128((u128)((i128)ax*ax + (i128)ay*ay + (i128)az*az));
        if (ni < 1000) {
            norms[i] = 0; nx[i] = ny[i] = nz[i] = nb[i] = 0;
            if (ext.b[i].lo > 0) {
                memset(mu_int, 0, sizeof(mu_int)); mu_int[i] = 1000000LL;
                if (verify_mu_iv(&ext, mu_int)) return 1;
            }
            continue;
        }
        norms[i] = ni;
        nx[i] = div_i128_i64((i128)ax << 28, ni);
        ny[i] = div_i128_i64((i128)ay << 28, ni);
        nz[i] = div_i128_i64((i128)az << 28, ni);
        nb[i] = div_i128_i64((i128)bv << 28, ni);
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
            if (norms[i] == 0) continue;
            int64_t dot = (int64_t)(((i128)nx[i]*rx + (i128)ny[i]*ry + (i128)nz[i]*rz) >> 28);
            int64_t new_m = mun[i] + (nb[i] - dot);
            if (new_m < 0) new_m = 0;
            if (new_m > MU_CAP) new_m = MU_CAP;
            int64_t dm = new_m - mun[i];
            if (dm != 0) {
                rx += (int64_t)(((i128)dm * nx[i]) >> 28);
                ry += (int64_t)(((i128)dm * ny[i]) >> 28);
                rz += (int64_t)(((i128)dm * nz[i]) >> 28);
                mun[i] = new_m;
            }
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
                for (int i = 0; i < K; i++) { d_ray[i] = (mun[i] > mun_snap[i]) ? (mun[i] - mun_snap[i]) : 0; if (d_ray[i] > 0) any_pos = 1; }
                if (any_pos && check_mun_iv(bb, rb, &ext, d_ray, norms)) return 1;
                if (sw == 50 && (u128)((i128)rx*rx + (i128)ry*ry + (i128)rz*rz) < T2_LIM2) {
                    int top[MAX_ROWS], nt = 0;
                    for (int i = 0; i < K; i++) if (d_ray[i] > 0 || mun[i] > 0) top[nt++] = i;
                    for (int i = 0; i < nt; i++) for (int j = i + 1; j < nt; j++) {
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
                raw[i] = (i128)div_i128_i64((i128)src_v[vi][i] * SCALE, norms[i]);
                if (raw[i] > max_raw) max_raw = raw[i];
            }
            if (max_raw <= 0) continue;
            int64_t tmp_mu[MAX_ROWS];
            const i128 TOP_S = 100000000LL;
            if (max_raw <= (i128)9000000000000000000LL) {
                int64_t mr64 = (int64_t)max_raw;
                for (int i = 0; i < K; i++) tmp_mu[i] = div_i128_i64(raw[i] * TOP_S, mr64);
            } else {
                for (int i = 0; i < K; i++) tmp_mu[i] = (int64_t)(raw[i] * TOP_S / max_raw);
            }
            int64_t mg = eval_mid_margin(&ext, tmp_mu);
            if (mg > *best_mg) { *best_mg = mg; *best_k = K; memcpy(best_mu, tmp_mu, (size_t)K * sizeof(int64_t)); }
        }
    }
    if (allow_gram && append_d && try_exact_gram23_cert(bb, rb, &ext)) return 1;
    if (allow_farkas && append_d && try_exact_farkas4_cert(bb, rb, &ext)) return 1;
    return 0;
}

typedef struct {
    int64_t nodes, n_infeas, n_t1, n_t2;
    int max_d, aborted, has_bad, bad_depth;
    int64_t bad_q[3], bad_d[3];
    int64_t budget;
    int max_depth;
    u256 vol6_cert;
} InnerCtx;

static void inner_recurse(const BodyBox3 *bb, const RelBox3 *rb, const DirSet *ds, InnerCtx *ic, int depth,
                          int hint_m, const int64_t *hint_mu, int hint_k) {
    if (ic->aborted) return;
    ic->nodes++;
    if (ic->nodes > ic->budget) {
        if (!ic->has_bad) {
            ic->has_bad = 1; ic->bad_depth = depth;
            ic->bad_q[0] = (bb->qx.lo + bb->qx.hi)/2; ic->bad_q[1] = (bb->qy.lo + bb->qy.hi)/2; ic->bad_q[2] = (bb->zlo.lo + bb->zlo.hi)/2;
            ic->bad_d[0] = (rb->dx.lo + rb->dx.hi)/2; ic->bad_d[1] = (rb->dy.lo + rb->dy.hi)/2; ic->bad_d[2] = (rb->h.lo + rb->h.hi)/2;
        }
        ic->aborted = 1; return;
    }
    if (depth > ic->max_d) ic->max_d = depth;
    if (body_box_infeasible(bb) || rel_box_infeasible(bb, rb)) {
        ic->n_infeas++;
        ic->vol6_cert = u256_add(ic->vol6_cert, u256_mul128(body_vol(bb), rel_vol(rb)));
        return;
    }
    SysIv sys;
    build_sys8_rel(bb, rb, &sys);
    /* Fast parent (hint_m, hint_mu) cache hit (~80% of leaves!) */
    if (hint_mu && hint_m >= 0 && hint_m < 4 && hint_k == sys.m + 1) {
        SysIv ext = sys; ext.A[ext.m] = ds->D[hint_m]; ext.b[ext.m] = iv_const(0); ext.m++;
        if (verify_mu_iv(&ext, hint_mu) || verify_mu_centered_iv(bb, rb, &ext, hint_mu)) {
            ic->n_t1++;
            ic->vol6_cert = u256_add(ic->vol6_cert, u256_mul128(body_vol(bb), rel_vol(rb)));
            return;
        }
    }
    int allow_gram = (depth >= 14), allow_farkas = (depth >= 24);
    int64_t best_mu[MAX_ROWS]; int best_k = 0; int64_t best_mg = 0; int best_m = hint_m;
    if (hint_m >= 0 && hint_m < 4) {
        int r = try_type1_cert(bb, rb, &sys, ds->D[hint_m], 1, allow_gram, allow_farkas, best_mu, &best_k, &best_mg);
        if (r) { if (r == 1) ic->n_t1++; else ic->n_t2++; ic->vol6_cert = u256_add(ic->vol6_cert, u256_mul128(body_vol(bb), rel_vol(rb))); return; }
    }
    {
        int r = try_type1_cert(bb, rb, &sys, ds->D[0], 0, 0, 0, NULL, NULL, NULL);
        if (r) { if (r == 1) ic->n_t1++; else ic->n_t2++; ic->vol6_cert = u256_add(ic->vol6_cert, u256_mul128(body_vol(bb), rel_vol(rb))); return; }
    }
    for (int m = 0; m < 4; m++) {
        if (m == hint_m) continue;
        int64_t old_mg = best_mg;
        int r = try_type1_cert(bb, rb, &sys, ds->D[m], 1, allow_gram, allow_farkas, best_mu, &best_k, &best_mg);
        if (r) { if (r == 1) ic->n_t1++; else ic->n_t2++; ic->vol6_cert = u256_add(ic->vol6_cert, u256_mul128(body_vol(bb), rel_vol(rb))); return; }
        if (best_mg > old_mg) best_m = m;
    }
    if (depth >= ic->max_depth) {
        ic->bad_depth = depth; ic->has_bad = 1;
        ic->bad_q[0] = (bb->qx.lo + bb->qx.hi)/2; ic->bad_q[1] = (bb->qy.lo + bb->qy.hi)/2; ic->bad_q[2] = (bb->zlo.lo + bb->zlo.hi)/2;
        ic->bad_d[0] = (rb->dx.lo + rb->dx.hi)/2; ic->bad_d[1] = (rb->dy.lo + rb->dy.hi)/2; ic->bad_d[2] = (rb->h.lo + rb->h.hi)/2;
        ic->aborted = 1; return;
    }
    if (ic->nodes > (ic->budget * 3) / 4 && depth > ic->bad_depth) {
        ic->bad_depth = depth; ic->has_bad = 1;
        ic->bad_q[0] = (bb->qx.lo + bb->qx.hi)/2; ic->bad_q[1] = (bb->qy.lo + bb->qy.hi)/2; ic->bad_q[2] = (bb->zlo.lo + bb->zlo.hi)/2;
        ic->bad_d[0] = (rb->dx.lo + rb->dx.hi)/2; ic->bad_d[1] = (rb->dy.lo + rb->dy.hi)/2; ic->bad_d[2] = (rb->h.lo + rb->h.hi)/2;
    }
    int64_t wx = rb->dx.hi - rb->dx.lo, wy = rb->dy.hi - rb->dy.lo, wh = rb->h.hi - rb->h.lo;
    int64_t wqx = bb->qx.hi - bb->qx.lo, wqy = bb->qy.hi - bb->qy.lo, wzl = bb->zlo.hi - bb->zlo.lo;
    int64_t max_d = i64_max(wx, i64_max(wy, wh)), max_q = i64_max(wqx, i64_max(wqy, wzl));
    if (max_d >= max_q || max_d > 350000000LL) {
        RelBox3 c1 = *rb, c2 = *rb;
        if (wx >= wy && wx >= wh) { int64_t mid = rb->dx.lo + wx/2; c1.dx.hi = mid; c2.dx.lo = mid; }
        else if (wy >= wh) { int64_t mid = rb->dy.lo + wy/2; c1.dy.hi = mid; c2.dy.lo = mid; }
        else { int64_t mid = rb->h.lo + wh/2; c1.h.hi = mid; c2.h.lo = mid; }
        inner_recurse(bb, &c1, ds, ic, depth+1, best_m, best_k ? best_mu : NULL, best_k);
        inner_recurse(bb, &c2, ds, ic, depth+1, best_m, best_k ? best_mu : NULL, best_k);
    } else {
        BodyBox3 b1 = *bb, b2 = *bb;
        if (wqx >= wqy && wqx >= wzl) { int64_t mid = bb->qx.lo + wqx/2; b1.qx.hi = mid; b2.qx.lo = mid; }
        else if (wqy >= wzl) { int64_t mid = bb->qy.lo + wqy/2; b1.qy.hi = mid; b2.qy.lo = mid; }
        else { int64_t mid = bb->zlo.lo + wzl/2; b1.zlo.hi = mid; b2.zlo.lo = mid; }
        inner_recurse(&b1, rb, ds, ic, depth+1, best_m, best_k ? best_mu : NULL, best_k);
        inner_recurse(&b2, rb, ds, ic, depth+1, best_m, best_k ? best_mu : NULL, best_k);
    }
}

static int certify_body_box_with_tet(const BodyBox3 *bb, const DirSet *ds, int64_t budget, int inner_maxd, InnerCtx *out_ic) {
    RelBox3 rroot = {iv_make(-2*SCALE, 2*SCALE), iv_make(-2*SCALE, 2*SCALE), iv_make(0LL, 2*SCALE), 0};
    u256 total_vol6 = u256_mul128(body_vol(bb), rel_vol(&rroot));
    InnerCtx ic; memset(&ic, 0, sizeof(ic));
    ic.budget = budget; ic.max_depth = inner_maxd; ic.vol6_cert = u256_zero();
    inner_recurse(bb, &rroot, ds, &ic, 0, 0, NULL, 0);
    if (out_ic) *out_ic = ic;
    if (ic.aborted) return 0;
    if (!u256_eq(ic.vol6_cert, total_vol6)) die("inner 6D volume mismatch");
    return 1;
}

/* ============================================================================
 * Fast Float64 Cone Sampling + Minimax Witness Synthesizer (Offline Search ONLY!)
 * ============================================================================ */

typedef struct { int nv; double v[48][3]; } ConeF;

static int pt_body_infeas_f(double qx, double qy, double zl) {
    double q[3] = {qx, qy, zl}, qt[3] = {qx, qy, zl + 2.0};
    for (int i = 0; i < 6; i++) {
        double d0 = (q[0]-F_BALLS6[i][0])*(q[0]-F_BALLS6[i][0]) + (q[1]-F_BALLS6[i][1])*(q[1]-F_BALLS6[i][1]) + (q[2]-F_BALLS6[i][2])*(q[2]-F_BALLS6[i][2]);
        double d1 = (qt[0]-F_BALLS6[i][0])*(qt[0]-F_BALLS6[i][0]) + (qt[1]-F_BALLS6[i][1])*(qt[1]-F_BALLS6[i][1]) + (qt[2]-F_BALLS6[i][2])*(qt[2]-F_BALLS6[i][2]);
        if (d0 > 4.0 + 1e-9 || d1 > 4.0 + 1e-9) return 1;
    }
    for (int s = 0; s < 5; s++) {
        double p0 = q[0]*F_SLABS5[s][0] + q[1]*F_SLABS5[s][1];
        if (p0 < F_SLAB_LO[s] - 1e-9 || p0 > F_SLAB_HI[s] + 1e-9) return 1;
    }
    return 0;
}

static int pt_rel_infeas_f(double qx, double qy, double zl, double dx, double dy, double h) {
    if (h < -1e-9 || h > 2.0 + 1e-9) return 1;
    if (dx*dx + dy*dy + h*h > 4.0 + 1e-9) return 1;
    if (dx*dx + dy*dy + (h-2.0)*(h-2.0) > 4.0 + 1e-9) return 1;
    double x = qx + dx, y = qy + dy, z = zl + h;
    for (int i = 0; i < 6; i++) {
        double ex = x - F_BALLS6[i][0], ey = y - F_BALLS6[i][1], ez = z - F_BALLS6[i][2];
        if (ex*ex + ey*ey + ez*ez > 4.0 + 1e-9) return 1;
    }
    for (int s = 0; s < 5; s++) {
        double p = x*F_SLABS5[s][0] + y*F_SLABS5[s][1];
        if (p < F_SLAB_LO[s] - 1e-9 || p > F_SLAB_HI[s] + 1e-9) return 1;
    }
    return 0;
}

static void compute_pt_cone_f(double qx, double qy, double zl, double dx, double dy, double h, ConeF *cv) {
    static const double c12[12] = {1.0, 0.86602540378, 0.5, 0.0, -0.5, -0.86602540378, -1.0, -0.86602540378, -0.5, 0.0, 0.5, 0.86602540378};
    static const double s12[12] = {0.0, 0.5, 0.86602540378, 1.0, 0.86602540378, 0.5, 0.0, -0.5, -0.86602540378, -1.0, -0.86602540378, -0.5};
    cv->nv = 0;
    if (pt_body_infeas_f(qx, qy, zl) || pt_rel_infeas_f(qx, qy, zl, dx, dy, h)) return;
    double ax[MAX_ROWS], ay[MAX_ROWS], az[MAX_ROWS], bv[MAX_ROWS];
    double x = qx + dx, y = qy + dy, z = zl + h;
    int m = 0;
    for (int i = 0; i < 6; i++) {
        double ex = x - F_BALLS6[i][0], ey = y - F_BALLS6[i][1], ez = z - F_BALLS6[i][2];
        ax[m] = ex; ay[m] = ey; az[m] = ez; bv[m] = 0.25*(ex*ex + ey*ey + ez*ez); m++;
    }
    ax[m] = dx; ay[m] = dy; az[m] = h;     bv[m] = 0.25*(dx*dx + dy*dy + h*h); m++;
    ax[m] = dx; ay[m] = dy; az[m] = h-2.0; bv[m] = 0.25*(dx*dx + dy*dy + (h-2.0)*(h-2.0)); m++;
    for (int s = 0; s < 5; s++) {
        double p = x*F_SLABS5[s][0] + y*F_SLABS5[s][1];
        ax[m] =  F_SLABS5[s][0]; ay[m] =  F_SLABS5[s][1]; az[m] = 0.0; bv[m] = 0.5*(p - F_SLAB_HI[s]); m++;
        ax[m] = -F_SLABS5[s][0]; ay[m] = -F_SLABS5[s][1]; az[m] = 0.0; bv[m] = 0.5*(F_SLAB_LO[s] - p); m++;
    }
    ax[m] = 0; ay[m] = 0; az[m] =  1.0; bv[m] = 0.5*(h - 2.0); m++;
    ax[m] = 0; ay[m] = 0; az[m] = -1.0; bv[m] = -0.5*h; m++;
    double t0 = 2.0 - h;
    if (t0 > 1.0) { if (t0 > 2.0) t0 = 2.0; ax[m]=0; ay[m]=0; az[m]=-1.0; bv[m]=0.25*(t0 - sqrt(3.0*(4.0 - t0*t0))); m++; }
    double t1 = h;
    if (t1 > 1.0) { if (t1 > 2.0) t1 = 2.0; ax[m]=0; ay[m]=0; az[m]= 1.0; bv[m]=0.25*(t1 - sqrt(3.0*(4.0 - t1*t1))); m++; }

    /* Pairwise plane-sphere intersections (up to 36 deduplicated exact corners!) */
    for (int i = 0; i < m && cv->nv < 36; i++) {
        for (int j = i + 1; j < m && cv->nv < 36; j++) {
            double vx = ay[i]*az[j] - az[i]*ay[j], vy = az[i]*ax[j] - ax[i]*az[j], vz = ax[i]*ay[j] - ay[i]*ax[j];
            double nv2 = vx*vx + vy*vy + vz*vz;
            if (nv2 < 1e-8) continue;
            double d11 = ax[i]*ax[i] + ay[i]*ay[i] + az[i]*az[i];
            double d12 = ax[i]*ax[j] + ay[i]*ay[j] + az[i]*az[j];
            double d22 = ax[j]*ax[j] + ay[j]*ay[j] + az[j]*az[j];
            double det = d11*d22 - d12*d12;
            if (fabs(det) < 1e-8) continue;
            double c0 = (d22*bv[i] - d12*bv[j]) / det, c1 = (-d12*bv[i] + d11*bv[j]) / det;
            double p0x = c0*ax[i] + c1*ax[j], p0y = c0*ay[i] + c1*ay[j], p0z = c0*az[i] + c1*az[j];
            double rem = 1.0 - (p0x*p0x + p0y*p0y + p0z*p0z);
            if (rem < -1e-6) continue;
            double t = (rem > 0.0) ? sqrt(rem / nv2) : 0.0;
            for (int sg = -1; sg <= 1 && cv->nv < 36; sg += 2) {
                double ux = p0x + sg*t*vx, uy = p0y + sg*t*vy, uz = p0z + sg*t*vz;
                int ok = 1;
                for (int r = 0; r < m; r++) if (ax[r]*ux + ay[r]*uy + az[r]*uz < bv[r] - 2e-4) { ok = 0; break; }
                if (!ok) continue;
                int dup = 0;
                for (int q = 0; q < cv->nv; q++) {
                    if (fabs(cv->v[q][0]-ux) + fabs(cv->v[q][1]-uy) + fabs(cv->v[q][2]-uz) < 0.02) { dup = 1; break; }
                }
                if (!dup) { cv->v[cv->nv][0] = ux; cv->v[cv->nv][1] = uy; cv->v[cv->nv][2] = uz; cv->nv++; }
            }
        }
    }
    /* Single-plane cap circles if needed */
    for (int i = 0; i < m && cv->nv < 44; i++) {
        double n = sqrt(ax[i]*ax[i] + ay[i]*ay[i] + az[i]*az[i]);
        if (n < 1e-4) continue;
        double d = bv[i] / n;
        if (d < 0.05 || d > 1.001) continue;
        double nx = ax[i]/n, ny = ay[i]/n, nz = az[i]/n;
        double rad = (d < 1.0) ? sqrt(1.0 - d*d) : 0.0;
        double e1x, e1y, e1z;
        if (fabs(nz) < 0.9) { double s = sqrt(nx*nx + ny*ny); e1x = -ny/s; e1y = nx/s; e1z = 0.0; }
        else                { double s = sqrt(ny*ny + nz*nz); e1x = 0.0; e1y = -nz/s; e1z = ny/s; }
        double e2x = ny*e1z - nz*e1y, e2y = nz*e1x - nx*e1z, e2z = nx*e1y - ny*e1x;
        for (int a = 0; a < 12 && cv->nv < 48; a++) {
            double ux = d*nx + rad*(c12[a]*e1x + s12[a]*e2x);
            double uy = d*ny + rad*(c12[a]*e1y + s12[a]*e2y);
            double uz = d*nz + rad*(c12[a]*e1z + s12[a]*e2z);
            int ok = 1;
            for (int r = 0; r < m; r++) if (ax[r]*ux + ay[r]*uy + az[r]*uz < bv[r] - 2e-4) { ok = 0; break; }
            if (ok) { cv->v[cv->nv][0] = ux; cv->v[cv->nv][1] = uy; cv->v[cv->nv][2] = uz; cv->nv++; }
        }
    }
}

static inline double score_dirset_f(const DirSet *ds, const ConeF *cones, int nc, double cutoff) {
    double worst = 1e9;
    for (int ci = 0; ci < nc; ci++) {
        int nv = cones[ci].nv;
        double best_m = -1e9;
        for (int m = 0; m < 4; m++) {
            double dx = ds->Df[m][0], dy = ds->Df[m][1], dz = ds->Df[m][2];
            double mn = 1e9;
            for (int k = 0; k < nv; k++) {
                double sc = -(dx*cones[ci].v[k][0] + dy*cones[ci].v[k][1] + dz*cones[ci].v[k][2]);
                if (sc < mn) { mn = sc; if (mn <= best_m) break; }
            }
            if (mn > best_m) best_m = mn;
        }
        if (best_m < worst) { worst = best_m; if (worst <= cutoff) return worst; }
    }
    return worst;
}

static inline uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; *s = x; return x;
}

static double hill_climb_f(DirSet *ds, const ConeF *cones, int nc, int n_iters, double init_step, uint64_t *rng) {
    double cur = score_dirset_f(ds, cones, nc, -1e9);
    double step = init_step;
    for (int it = 0; it < n_iters; it++) {
        DirSet cand = *ds;
        int single = (it & 1) ? -1 : (int)(xorshift64(rng) & 3ULL);
        for (int m = 0; m < 4; m++) {
            if (single >= 0 && m != single) continue;
            double rx = ((double)(xorshift64(rng) & 0xFFFFF) / 524288.0 - 1.0) * step;
            double ry = ((double)(xorshift64(rng) & 0xFFFFF) / 524288.0 - 1.0) * step;
            double rz = ((double)(xorshift64(rng) & 0xFFFFF) / 524288.0 - 1.0) * step;
            double x = cand.Df[m][0] + rx, y = cand.Df[m][1] + ry, z = cand.Df[m][2] + rz;
            double n = sqrt(x*x + y*y + z*z);
            if (n > 1e-6) { cand.Df[m][0] = x/n; cand.Df[m][1] = y/n; cand.Df[m][2] = z/n; }
        }
        double sc = score_dirset_f(&cand, cones, nc, cur);
        if (sc > cur) { cur = sc; *ds = cand; }
        if ((it + 1) % 80 == 0 && step > 0.004) step *= 0.72;
    }
    sync_dirset_from_double(ds);
    return cur;
}

/* Try fast symmetry-line atlas seeds first (zero cones!) */
static int try_atlas_fast(const BodyBox3 *bb, int64_t budget, int inner_maxd, DirSet *out_ds, InnerCtx *out_ic) {
    int64_t wqx = bb->qx.hi - bb->qx.lo, wqy = bb->qy.hi - bb->qy.lo, wzl = bb->zlo.hi - bb->zlo.lo;
    int64_t maxw = i64_max(wqx, i64_max(wqy, wzl));
    int64_t qxm = (bb->qx.lo + bb->qx.hi) / 2;

    int cands[N_ATLAS], nc = 0;
    int64_t dists[N_ATLAS];
    for (int k = 0; k < N_ATLAS; k++) {
        if (qxm >= G_ATLAS_LO[k] && qxm <= G_ATLAS_HI[k]) {
            cands[nc] = k; dists[nc] = i64_abs(qxm - (G_ATLAS_LO[k] + G_ATLAS_HI[k]) / 2); nc++;
        }
    }
    if (nc == 0) {
        int bk = 0; int64_t bd = i64_abs(qxm - G_ATLAS_QX[0]);
        for (int k = 1; k < N_ATLAS; k++) { int64_t d = i64_abs(qxm - G_ATLAS_QX[k]); if (d < bd) { bd = d; bk = k; } }
        cands[nc++] = bk; dists[0] = bd;
    }
    for (int a = 0; a < nc; a++) for (int b = a+1; b < nc; b++) {
        if (dists[b] < dists[a]) { int t = cands[a]; cands[a] = cands[b]; cands[b] = t; int64_t d = dists[a]; dists[a] = dists[b]; dists[b] = d; }
    }
    int primary = cands[0];
    if (primary == 1 && bb->qy.hi > 80000000LL) {
        int has0 = 0; for (int i = 0; i < nc; i++) if (cands[i] == 0) has0 = 1;
        if (!has0) cands[nc++] = 0;
    }
    if (maxw <= 15000000LL) {
        if (primary > 0) { int h = 0; for (int i = 0; i < nc; i++) if (cands[i] == primary-1) h = 1; if (!h) cands[nc++] = primary-1; }
        if (primary + 1 < N_ATLAS) { int h = 0; for (int i = 0; i < nc; i++) if (cands[i] == primary+1) h = 1; if (!h) cands[nc++] = primary+1; }
    }

    int64_t a_bud = (maxw > 60000000LL) ? 55000 : ((maxw > 35000000LL) ? 90000 : ((maxw > 18000000LL) ? 140000 : ((maxw > 9000000LL) ? 200000 : budget)));
    if (a_bud > budget) a_bud = budget;
    int lim = (maxw > 60000000LL) ? 1 : nc;
    for (int ci = 0; ci < lim; ci++) {
        InnerCtx ic;
        if (certify_body_box_with_tet(bb, &G_ATLAS[cands[ci]], a_bud, inner_maxd, &ic)) {
            *out_ds = G_ATLAS[cands[ci]]; *out_ic = ic; return 1;
        }
        if (cands[ci] >= 1 && bb->qy.hi > 70000000LL && maxw <= 45000000LL) {
            DirSet tm = G_ATLAS[cands[ci]];
            for (int m = 0; m < 4; m++) tm.Dm[m][1] = -tm.Dm[m][1];
            sync_dirset_from_int(&tm);
            if (certify_body_box_with_tet(bb, &tm, a_bud, inner_maxd, &ic)) {
                *out_ds = tm; *out_ic = ic; return 1;
            }
        }
    }
    return 0;
}

static int find_witness_for_box(const BodyBox3 *bb, int64_t budget, int inner_maxd, DirSet *out_ds, InnerCtx *out_ic) {
    int64_t wqx = bb->qx.hi - bb->qx.lo, wqy = bb->qy.hi - bb->qy.lo, wzl = bb->zlo.hi - bb->zlo.lo;
    int64_t maxw = i64_max(wqx, i64_max(wqy, wzl));
    int in_atlas_belt = (bb->qx.hi > -540000000LL && bb->qx.lo < 510000000LL
                      && bb->qy.lo <  209000000LL && bb->zlo.lo < -836000000LL);
    if (in_atlas_belt) {
        int skip_wide = (maxw > 48000000LL && bb->qx.hi > -230000000LL && bb->qx.lo < 200000000LL
                      && bb->qy.lo < 60000000LL && bb->zlo.lo < -920000000LL);
        if (!skip_wide && maxw <= 100000000LL) {
            if (try_atlas_fast(bb, budget, inner_maxd, out_ds, out_ic)) return 1;
        }
        if (maxw > 8000000LL) return 0;
    }

    /* Fast float64 boundary cone sampling! */
    static const double rays[50][3] = {
        {1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1},
        {1,1,0},{1,-1,0},{-1,1,0},{-1,-1,0},{1,0,1},{1,0,-1},{-1,0,1},{-1,0,-1},
        {0,1,1},{0,1,-1},{0,-1,1},{0,-1,-1},
        {1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1},{-1,1,1},{-1,1,-1},{-1,-1,1},{-1,-1,-1},
        {2,1,1},{2,1,-1},{2,-1,1},{2,-1,-1},{-2,1,1},{-2,1,-1},{-2,-1,1},{-2,-1,-1},
        {1,2,1},{1,2,-1},{1,-2,1},{1,-2,-1},{-1,2,1},{-1,2,-1},{-1,-2,1},{-1,-2,-1},
        {1,1,2},{1,1,-2},{1,-1,2},{1,-1,-2},{-1,1,2},{-1,1,-2},{-1,-1,2},{-1,-1,-2}
    };
    ConeF *cones = (ConeF *)malloc(560 * sizeof(ConeF));
    if (!cones) die("malloc cones");
    int nc = 0;

    double qpts[9][3]; int nqpts = 0;
    qpts[0][0] = 0.5e-9*(bb->qx.lo + bb->qx.hi);
    qpts[0][1] = 0.5e-9*(bb->qy.lo + bb->qy.hi);
    qpts[0][2] = 0.5e-9*(bb->zlo.lo + bb->zlo.hi);
    nqpts = 1;
    for (int ix = 0; ix < 2; ix++) for (int iy = 0; iy < 2; iy++) for (int iz = 0; iz < 2; iz++) {
        double qx = 1e-9*(ix ? bb->qx.hi : bb->qx.lo);
        double qy = 1e-9*(iy ? bb->qy.hi : bb->qy.lo);
        double zl = 1e-9*(iz ? bb->zlo.hi : bb->zlo.lo);
        if (!pt_body_infeas_f(qx, qy, zl)) { qpts[nqpts][0]=qx; qpts[nqpts][1]=qy; qpts[nqpts][2]=zl; nqpts++; }
    }
    for (int qi = 0; qi < nqpts && nc < 460; qi++) {
        double qx = qpts[qi][0], qy = qpts[qi][1], zl = qpts[qi][2];
        if (pt_body_infeas_f(qx, qy, zl)) continue;
        double keys[6][3] = {
            {F_BALLS6[0][0]-qx, -qy, -zl}, {F_BALLS6[1][0]-qx, F_BALLS6[1][1]-qy, -zl},
            {F_BALLS6[2][0]-qx, F_BALLS6[2][1]-qy, -zl}, {F_BALLS6[3][0]-qx, -qy, -zl},
            {0,0,0}, {0,0,2.0}
        };
        for (int k = 0; k < 6 && nc < 460; k++) {
            compute_pt_cone_f(qx, qy, zl, keys[k][0], keys[k][1], keys[k][2], &cones[nc]);
            if (cones[nc].nv > 0) nc++;
        }
        int r_lim = (qi == 0) ? 50 : ((qi <= 2) ? 18 : 8);
        double cx = -0.5*qx, cy = -0.5*qy, ch = 1.0;
        if (pt_rel_infeas_f(qx, qy, zl, cx, cy, ch)) { cx = 0; cy = 0; ch = 1.0; }
        for (int r = 0; r < r_lim && nc < 460; r++) {
            double rx = rays[r][0], ry = rays[r][1], rz = rays[r][2];
            double rn = sqrt(rx*rx + ry*ry + rz*rz);
            double dxu = rx/rn, dyu = ry/rn, dzu = rz/rn;
            double tlo = 0.0, thi = 2.0;
            for (int it = 0; it < 12; it++) {
                double tm = 0.5*(tlo + thi);
                if (pt_rel_infeas_f(qx, qy, zl, cx + tm*dxu, cy + tm*dyu, ch + tm*dzu)) thi = tm; else tlo = tm;
            }
            compute_pt_cone_f(qx, qy, zl, cx + tlo*dxu, cy + tlo*dyu, ch + tlo*dzu, &cones[nc]);
            if (cones[nc].nv > 0) nc++;
        }
    }

    double scores[MAX_QUATS];
    int order[MAX_QUATS];
    for (int q = 0; q < G_NQUATS; q++) { order[q] = q; scores[q] = score_dirset_f(&G_QUATS[q], cones, nc, -0.2); }
    for (int k = 0; k < 4 && k < G_NQUATS; k++) {
        int best = k;
        for (int j = k + 1; j < G_NQUATS; j++) if (scores[order[j]] > scores[order[best]]) best = j;
        int t = order[k]; order[k] = order[best]; order[best] = t;
    }

    /* 1. Try top-2 library seeds directly (preferring reg-tets when they score well) */
    int64_t dir_bud = (maxw <= 20000000LL) ? budget : (budget / 2);
    for (int dk = 0; dk < 2 && dk < G_NQUATS; dk++) {
        if (scores[order[dk]] <= (dk == 0 ? 0.005 : 0.025)) break;
        InnerCtx ic;
        if (certify_body_box_with_tet(bb, &G_QUATS[order[dk]], dir_bud, inner_maxd, &ic)) {
            *out_ds = G_QUATS[order[dk]]; *out_ic = ic; free(cones); return 1;
        }
    }

    /* 2. Try best-scoring atlas seed + A0+ directly */
    int best_a = -1; double best_as = -1.0;
    for (int q = G_NREG; q < G_NQUATS; q++) if (scores[q] > best_as) { best_as = scores[q]; best_a = q; }
    if (best_a >= 0 && (best_as > 0.0 || (maxw <= 45000000LL && bb->zlo.lo < -820000000LL))) {
        InnerCtx ic;
        if (certify_body_box_with_tet(bb, &G_QUATS[best_a], dir_bud, inner_maxd, &ic)) {
            *out_ds = G_QUATS[best_a]; *out_ic = ic; free(cones); return 1;
        }
    }
    if (best_a != G_NREG && maxw <= 70000000LL && bb->qy.hi > 180000000LL && bb->zlo.lo < -820000000LL) {
        InnerCtx ic;
        if (certify_body_box_with_tet(bb, &G_ATLAS[0], dir_bud, inner_maxd, &ic)) {
            *out_ds = G_ATLAS[0]; *out_ic = ic; free(cones); return 1;
        }
    }

    /* 3. Fast float64 minimax hill-climb + CEGAR (100x faster than integer hill-climb -> finds high-margin witnesses at coarse depth!) */
    uint64_t rng = (uint64_t)(bb->qx.lo ^ (bb->qy.lo << 17) ^ (bb->zlo.lo << 33) ^ 0x9e3779b97f4a7c15ULL);
    if (rng == 0) rng = 1;
    int n_cegar    = (maxw <= 15000000LL) ? 3 : ((maxw <= 70000000LL) ? 2 : 1);
    int max_rounds = (maxw <= 15000000LL) ? 10 : ((maxw <= 70000000LL) ? 4 : 2);
    int hc_iters   = (maxw <= 15000000LL) ? 1200 : 600;

    for (int si = 0; si < n_cegar; si++) {
        DirSet ds = (si == 0) ? G_QUATS[order[0]] : ((si == 1 && best_a >= 0) ? G_QUATS[best_a] : G_QUATS[order[1]]);
        double sc = hill_climb_f(&ds, cones, nc, hc_iters, 0.14, &rng);
        if (sc < -0.02 && maxw > 15000000LL) continue;
        for (int round = 0; round < max_rounds; round++) {
            InnerCtx ic;
            int64_t r_bud = (round == max_rounds - 1) ? budget : (budget / 2);
            if (certify_body_box_with_tet(bb, &ds, r_bud, inner_maxd, &ic)) {
                *out_ds = ds; *out_ic = ic; free(cones); return 1;
            }
            if (!ic.has_bad || nc >= 550) break;
            /* Pull bad point onto feasible boundary and add its exact float64 cone to CEGAR! */
            double bqx = 1e-9*ic.bad_q[0], bqy = 1e-9*ic.bad_q[1], bzl = 1e-9*ic.bad_q[2];
            double bdx = 1e-9*ic.bad_d[0], bdy = 1e-9*ic.bad_d[1], bdh = 1e-9*ic.bad_d[2];
            if (pt_body_infeas_f(bqx, bqy, bzl)) { bqx = qpts[0][0]; bqy = qpts[0][1]; bzl = qpts[0][2]; }
            if (pt_rel_infeas_f(bqx, bqy, bzl, bdx, bdy, bdh)) {
                double cx = -0.5*bqx, cy = -0.5*bqy, ch = 1.0;
                if (pt_rel_infeas_f(bqx, bqy, bzl, cx, cy, ch)) { cx = 0; cy = 0; ch = 1.0; }
                double alo = 0.0, ahi = 1.0;
                for (int it = 0; it < 14; it++) {
                    double am = 0.5*(alo + ahi);
                    if (pt_rel_infeas_f(bqx, bqy, bzl, cx+(bdx-cx)*am, cy+(bdy-cy)*am, ch+(bdh-ch)*am)) ahi = am; else alo = am;
                }
                bdx = cx + (bdx-cx)*alo; bdy = cy + (bdy-cy)*alo; bdh = ch + (bdh-ch)*alo;
            }
            compute_pt_cone_f(bqx, bqy, bzl, bdx, bdy, bdh, &cones[nc]);
            if (cones[nc].nv > 0) nc++;
            double sc2 = hill_climb_f(&ds, cones, nc, hc_iters, 0.10, &rng);
            if (sc2 < 0.001 && maxw > 15000000LL) break;
        }
    }
    free(cones);
    return 0;
}

/* ============================================================================
 * Dynamic 16-Core Work-Stealing Binary Split Tree Engine
 * ============================================================================ */

#define MAX_TREE_NODES 200000
enum { ND_PENDING = 0, ND_SPLIT = 1, ND_INFEAS = 2, ND_CERT = 3, ND_FAIL = 4 };

typedef struct {
    BodyBox3 bb;
    int status;
    int axis;
    int64_t mid;
    int left, right;
    int64_t D[4][3];
} TreeNode;

static TreeNode g_tree[MAX_TREE_NODES];
static int g_ntree = 0;

/* Work-stealing queue (stores node indices; workers pop widest-first or LIFO to eliminate straggler tails!) */
static int g_queue[MAX_TREE_NODES];
static int g_qhead = 0, g_qtail = 0;
static int g_active = 0;
static int64_t g_done_infeas = 0, g_done_cert = 0, g_done_fail = 0;
static u128 g_vol_done = 0, g_vol_total = 0;
static pthread_mutex_t g_qlock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t  g_qcond = PTHREAD_COND_INITIALIZER;

static int alloc_node_locked(const BodyBox3 *bb) {
    if (g_ntree >= MAX_TREE_NODES) die("MAX_TREE_NODES exceeded");
    int id = g_ntree++;
    memset(&g_tree[id], 0, sizeof(TreeNode));
    g_tree[id].bb = *bb;
    g_tree[id].status = ND_PENDING;
    g_tree[id].left = g_tree[id].right = -1;
    return id;
}

static void push_work_locked(int id) {
    g_queue[g_qtail++] = id;
    g_active++;
}

/* Pre-split root into ~256 initial work units in the exact binary tree so all 16 cores launch at t=0! */
static void presplit_root(int id, int target_depth) {
    BodyBox3 bb = g_tree[id].bb;
    if (body_box_infeasible(&bb)) {
        g_tree[id].status = ND_INFEAS;
        g_done_infeas++; g_vol_done += body_vol(&bb);
        return;
    }
    if (bb.depth >= target_depth) {
        push_work_locked(id);
        return;
    }
    int64_t wqx = bb.qx.hi - bb.qx.lo, wqy = bb.qy.hi - bb.qy.lo, wzl = bb.zlo.hi - bb.zlo.lo;
    int axis; int64_t mid;
    BodyBox3 c1 = bb, c2 = bb;
    c1.depth = bb.depth + 1; c2.depth = bb.depth + 1;
    if (wqx >= wqy && wqx >= wzl) { axis = 0; mid = bb.qx.lo + wqx/2; c1.qx.hi = mid; c2.qx.lo = mid; }
    else if (wqy >= wzl)          { axis = 1; mid = bb.qy.lo + wqy/2; c1.qy.hi = mid; c2.qy.lo = mid; }
    else                          { axis = 2; mid = bb.zlo.lo + wzl/2; c1.zlo.hi = mid; c2.zlo.lo = mid; }
    int l = alloc_node_locked(&c1), r = alloc_node_locked(&c2);
    g_tree[id].status = ND_SPLIT; g_tree[id].axis = axis; g_tree[id].mid = mid;
    g_tree[id].left = l; g_tree[id].right = r;
    presplit_root(l, target_depth);
    presplit_root(r, target_depth);
}

static void *worker_gen(void *arg) {
    (void)arg;
    for (;;) {
        int id = -1;
        pthread_mutex_lock(&g_qlock);
        while (g_qhead >= g_qtail && g_active > 0) {
            pthread_cond_wait(&g_qcond, &g_qlock);
        }
        if (g_active == 0) { pthread_mutex_unlock(&g_qlock); break; }
        /* Pop from front (BFS/widest-first -> hardest wide boxes split early & spread across ALL 16 cores!) */
        id = g_queue[g_qhead++];
        pthread_mutex_unlock(&g_qlock);

        BodyBox3 bb = g_tree[id].bb;
        if (body_box_infeasible(&bb)) {
            pthread_mutex_lock(&g_qlock);
            g_tree[id].status = ND_INFEAS;
            g_done_infeas++; g_vol_done += body_vol(&bb);
            g_active--;
            if (g_active == 0) pthread_cond_broadcast(&g_qcond);
            pthread_mutex_unlock(&g_qlock);
            continue;
        }

        int64_t wqx = bb.qx.hi - bb.qx.lo, wqy = bb.qy.hi - bb.qy.lo, wzl = bb.zlo.hi - bb.zlo.lo;
        int64_t maxw = i64_max(wqx, i64_max(wqy, wzl));
        int ok = 0;
        DirSet win_ds;
        InnerCtx win_ic;

        if (maxw <= 250000000LL) {
            int64_t budget = (maxw <= 12000000LL) ? 320000 : ((maxw <= 30000000LL) ? 220000 : ((maxw <= 80000000LL) ? 130000 : 75000));
            int inner_maxd = (maxw <= 30000000LL) ? 58 : ((maxw <= 100000000LL) ? 54 : 48);
            ok = find_witness_for_box(&bb, budget, inner_maxd, &win_ds, &win_ic);
        }

        if (ok) {
            pthread_mutex_lock(&g_qlock);
            g_tree[id].status = ND_CERT;
            for (int m = 0; m < 4; m++) {
                g_tree[id].D[m][0] = win_ds.Dm[m][0];
                g_tree[id].D[m][1] = win_ds.Dm[m][1];
                g_tree[id].D[m][2] = win_ds.Dm[m][2];
            }
            g_done_cert++; g_vol_done += body_vol(&bb);
            g_active--;
            if (g_done_cert % 100 == 0 || g_active == 0) {
                double pct = 100.0 * (double)g_vol_done / (double)g_vol_total;
                printf("  progress: cert=%lld infeas=%lld fail=%lld queue=%d active=%d vol=%.3f%%\n",
                       (long long)g_done_cert, (long long)g_done_infeas, (long long)g_done_fail,
                       g_qtail - g_qhead, g_active, pct);
                fflush(stdout);
            }
            if (g_active == 0) pthread_cond_broadcast(&g_qcond);
            pthread_mutex_unlock(&g_qlock);
            continue;
        }

        if (bb.depth >= 26) {
            pthread_mutex_lock(&g_qlock);
            g_tree[id].status = ND_FAIL;
            g_done_fail++;
            fprintf(stderr, "  GEN FAIL d=%d qx=[%lld,%lld] qy=[%lld,%lld] zlo=[%lld,%lld]\n",
                    bb.depth, (long long)bb.qx.lo, (long long)bb.qx.hi,
                    (long long)bb.qy.lo, (long long)bb.qy.hi, (long long)bb.zlo.lo, (long long)bb.zlo.hi);
            g_active--;
            if (g_active == 0) pthread_cond_broadcast(&g_qcond);
            pthread_mutex_unlock(&g_qlock);
            continue;
        }

        /* Split and push BOTH children onto shared work-stealing queue -> ZERO idle cores! */
        int axis; int64_t mid;
        BodyBox3 c1 = bb, c2 = bb;
        c1.depth = bb.depth + 1; c2.depth = bb.depth + 1;
        if (wqx >= wqy && wqx >= wzl) { axis = 0; mid = bb.qx.lo + wqx/2; c1.qx.hi = mid; c2.qx.lo = mid; }
        else if (wqy >= wzl)          { axis = 1; mid = bb.qy.lo + wqy/2; c1.qy.hi = mid; c2.qy.lo = mid; }
        else                          { axis = 2; mid = bb.zlo.lo + wzl/2; c1.zlo.hi = mid; c2.zlo.lo = mid; }

        pthread_mutex_lock(&g_qlock);
        int l = alloc_node_locked(&c1), r = alloc_node_locked(&c2);
        g_tree[id].status = ND_SPLIT; g_tree[id].axis = axis; g_tree[id].mid = mid;
        g_tree[id].left = l; g_tree[id].right = r;
        push_work_locked(l);
        push_work_locked(r);
        g_active--; /* parent replaced by its 2 children */
        pthread_cond_broadcast(&g_qcond);
        pthread_mutex_unlock(&g_qlock);
    }
    return NULL;
}

static void write_tree_preorder(FILE *f, int id) {
    const TreeNode *nd = &g_tree[id];
    if (nd->status == ND_SPLIT) {
        fprintf(f, "S %d %lld\n", nd->axis, (long long)nd->mid);
        write_tree_preorder(f, nd->left);
        write_tree_preorder(f, nd->right);
    } else if (nd->status == ND_INFEAS) {
        fprintf(f, "I\n");
    } else if (nd->status == ND_CERT) {
        fprintf(f, "C %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld\n",
                (long long)nd->D[0][0], (long long)nd->D[0][1], (long long)nd->D[0][2],
                (long long)nd->D[1][0], (long long)nd->D[1][1], (long long)nd->D[1][2],
                (long long)nd->D[2][0], (long long)nd->D[2][1], (long long)nd->D[2][2],
                (long long)nd->D[3][0], (long long)nd->D[3][1], (long long)nd->D[3][2]);
    } else {
        die("unsolved node during write_tree_preorder");
    }
}

int main(int argc, char **argv) {
    int n_threads = 16;
    const char *out_path = "branch_b_witnesses.txt";
    if (argc >= 2) n_threads = atoi(argv[1]);
    if (argc >= 3) out_path = argv[2];
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 64) n_threads = 64;

    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);
    init_branch_b_constants();
    init_quat_lib();

    BodyBox3 broot = {iv_make(-620000000LL, 860000000LL), iv_make(0LL, 840000000LL), iv_make(-SCALE, -343000000LL), 0};
    g_vol_total = body_vol(&broot);

    int root_id = alloc_node_locked(&broot);
    presplit_root(root_id, 7); /* 128 initial boxes covering Q_root */
    printf("Launching 16-core work-stealing witness generator (%d initial queue boxes, %d threads)...\n",
           g_qtail - g_qhead, n_threads);
    fflush(stdout);

    pthread_t th[64];
    for (int t = 0; t < n_threads; t++) pthread_create(&th[t], NULL, worker_gen, NULL);
    for (int t = 0; t < n_threads; t++) pthread_join(th[t], NULL);

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double elapsed = (double)(ts1.tv_sec - ts0.tv_sec) + 1e-9 * (double)(ts1.tv_nsec - ts0.tv_nsec);
    int vol_ok = (g_vol_done == g_vol_total);
    printf("\n=== GENERATOR SUMMARY ===\n");
    printf("  Tree nodes: %d (cert=%lld, infeas=%lld, fail=%lld)\n",
           g_ntree, (long long)g_done_cert, (long long)g_done_infeas, (long long)g_done_fail);
    printf("  3D Volume exact: %s\n", vol_ok ? "EXACT TRUE" : "MISMATCH");
    printf("  Elapsed: %.3f s\n", elapsed);
    if (g_done_fail != 0 || !vol_ok) return 1;

    FILE *f = fopen(out_path, "w");
    if (!f) die("fopen out_path failed");
    fprintf(f, "# Branch B exact binary-split witness tree for Q_root=[-620000000,860000000]x[0,840000000]x[-1000000000,-343000000] scale=1000000000\n");
    write_tree_preorder(f, root_id);
    fclose(f);
    printf("Wrote complete certificate tree to %s\n", out_path);
    return 0;
}
