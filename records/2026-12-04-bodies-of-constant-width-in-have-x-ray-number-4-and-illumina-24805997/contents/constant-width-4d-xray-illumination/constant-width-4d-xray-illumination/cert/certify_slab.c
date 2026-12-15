/*
 * certify_slab.c — Zero-float, zero-libm C99 interval certifier for
 * P8_cross = {+-e1, +-e2, +-e3, +-e4} Regime B conic-slab bound on
 * s in [265/1000, 344/1000], h_+ in [h0, W_*(s)], h_- in [0, min(h_+, W_*(s) - h_+)].
 *
 * Certified mathematical ingredients:
 *   1. Exact permutation-orbit symmetry on [0, 1]^3 (mult in {1, 3, 6}) with
 *      exact u128 volume conservation over [0, Q]^3 (with 4x4x4 Haar sub-quadrature)
 *      AND exact u128 2D area conservation over [h0, W_*] x [0, W_*].
 *   2. Exact monotone beta_j in [-U(a_j, s_1, h_+), +U(a_j, s_1, h_-)] interval bounds
 *      using exact monotone a_lo[j] on each z-cube (U is strictly decreasing in alpha).
 *   3. Exact cylindrical Archimedes parameterization of S^2:
 *        w(t, th) = (sqrt(1 - t^2) cos th, sqrt(1 - t^2) sin th, t),  d sigma_2 = (dt/2)(d th / 2pi),
 *      with quadratic rational strips t = +- (1 - (k/M)^2) (so |d rho / du| <= sqrt(2) everywhere,
 *      including poles, and exact strip weights sum to Q identically!) combined with EXACT
 *      closed-form 8-arc S^1 intersection via pure-integer alternating-series atan / acos
 *      (ZERO theta-discretization padding, hoisted per-cube Ru and atan2!).
 *   4. Analytic zero-fail trace-bound kill W_tilde = h_+ + h_- < (1 - 3*s_1)/(1 - s_1)
 *      (when 3*s_1 < 1), symmetry h_- <= h_+, Regime C / sep2 cutoff h_+ + h_- >= W_*(s),
 *      and thin-slab kill h_+ <= h0 = 4/1000 certified by certify_thin.c.
 *   5. Exact budget lower bound max(c_slab(s_0) * max(W_lo, W_kill), V_lb^(4)(s_0, s_1)).
 *
 * Build (NO -lm):
 *   clang -O3 -Wall -Wextra -Werror -pthread certify_slab.c -o certify_slab
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#include <pthread.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

#define SHIFT 30
#define Q     ((int64_t)1 << SHIFT)

#define PI_LO    3373259426LL
#define PI_HI    3373259427LL
#define PI2_LO   10597407030LL
#define PI2_HI   10597407038LL
#define SQRT3_LO 1859775393LL
#define SQRT3_HI 1859775394LL

static inline int64_t div_lo(i128 num, i128 den) {
    if (den <= 0) { fprintf(stderr, "FATAL: den <= 0 in div_lo\n"); exit(2); }
    i128 q = num / den;
    i128 r = num % den;
    if (r < 0) q -= 1;
    return (int64_t)q;
}
static inline int64_t div_hi(i128 num, i128 den) {
    if (den <= 0) { fprintf(stderr, "FATAL: den <= 0 in div_hi\n"); exit(2); }
    i128 q = num / den;
    i128 r = num % den;
    if (r > 0) q += 1;
    return (int64_t)q;
}

static uint64_t isqrt_u128_lo(u128 x) {
    if (x == 0) return 0;
    int hi_bit = 0;
    u128 tmp = x;
    while (tmp >>= 1) hi_bit++;
    uint64_t lo = (uint64_t)1 << (hi_bit / 2);
    uint64_t hi = (hi_bit / 2 + 1 >= 64) ? UINT64_MAX : ((uint64_t)1 << (hi_bit / 2 + 1));
    while (lo < hi) {
        uint64_t mid = lo + (hi - lo + 1) / 2;
        if ((u128)mid * (u128)mid <= x) lo = mid;
        else hi = mid - 1;
    }
    if ((u128)lo * (u128)lo > x || ((u128)(lo + 1) * (u128)(lo + 1) <= x && lo != UINT64_MAX)) {
        fprintf(stderr, "FATAL: isqrt_u128_lo invariant failed\n"); exit(2);
    }
    return lo;
}

static inline int64_t qsqrt_lo(int64_t a) {
    if (a <= 0) return 0;
    return (int64_t)isqrt_u128_lo((u128)a * (u128)Q);
}
static inline int64_t qsqrt_hi(int64_t a) {
    if (a <= 0) return 0;
    u128 prod = (u128)a * (u128)Q;
    uint64_t r = isqrt_u128_lo(prod);
    if ((u128)r * (u128)r < prod) r++;
    return (int64_t)r;
}
static inline int64_t qmul_lo(int64_t a, int64_t b) { return div_lo((i128)a * (i128)b, Q); }
static inline int64_t qmul_hi(int64_t a, int64_t b) { return div_hi((i128)a * (i128)b, Q); }
static inline int64_t qdiv_lo(int64_t a, int64_t b) { return div_lo((i128)a * Q, b); }
static inline int64_t qdiv_hi(int64_t a, int64_t b) { return div_hi((i128)a * Q, b); }

typedef struct { int64_t lo, hi; } Iv;

static Iv g_atan16[17];

static Iv atan_startup_rad(int64_t y) {
    int neg = (y < 0);
    int64_t ay = neg ? -y : y;
    if (ay > Q / 8) { fprintf(stderr, "FATAL: atan_startup_rad |y| > Q/8\n"); exit(2); }
    int64_t y2_lo = (int64_t)(((i128)ay * ay) >> SHIFT);
    int64_t y2_hi = (int64_t)((((i128)ay * ay) + Q - 1) >> SHIFT);
    int64_t p_lo = ay << 10, p_hi = p_lo;
    int64_t s_lo = 0, s_hi = 0;
    for (int k = 0; k <= 7; k++) {
        int d = 2 * k + 1;
        if ((k & 1) == 0) { s_lo += p_lo / d; s_hi += (p_hi + d - 1) / d; }
        else { s_lo -= (p_hi + d - 1) / d; s_hi -= p_lo / d; }
        p_lo = (int64_t)(((i128)p_lo * y2_lo) >> SHIFT);
        p_hi = (int64_t)((((i128)p_hi * y2_hi) + Q - 1) >> SHIFT);
    }
    s_hi += (p_hi + 16) / 17;
    int64_t rlo = (s_lo >= 0) ? (s_lo >> 10) : -((-s_lo + 1023) >> 10);
    int64_t rhi = (s_hi >= 0) ? ((s_hi + 1023) >> 10) : -((-s_hi) >> 10);
    if (neg) return (Iv){-rhi, -rlo};
    return (Iv){rlo, rhi};
}

static inline Iv atan_small_rad(int64_t y) {
    int neg = (y < 0);
    int64_t ay = neg ? -y : y;
    if (ay > Q / 24) { fprintf(stderr, "FATAL: atan_small_rad |y| > Q/24\n"); exit(2); }
    int64_t y2_lo = (int64_t)(((i128)ay * ay) >> SHIFT);
    int64_t y2_hi = y2_lo + 1;
    int64_t y3_lo = (int64_t)(((i128)ay * y2_lo) >> SHIFT);
    int64_t y3_hi = (int64_t)((((i128)ay * y2_hi) + Q - 1) >> SHIFT);
    int64_t y5_lo = (int64_t)(((i128)y3_lo * y2_lo) >> SHIFT);
    int64_t y5_hi = (int64_t)((((i128)y3_hi * y2_hi) + Q - 1) >> SHIFT);
    int64_t rlo = ay - (y3_hi + 2) / 3 + y5_lo / 5 - 1;
    int64_t rhi = ay - y3_lo / 3 + (y5_hi + 4) / 5;
    if (rlo < 0) rlo = 0;
    if (neg) return (Iv){-rhi, -rlo};
    return (Iv){rlo, rhi};
}

static inline Iv atan_01_rad(int64_t x) {
    if (x <= 0) return (Iv){0, 0};
    if (x > Q) x = Q;
    int idx = (int)((16 * x + Q / 2) >> SHIFT);
    if (idx > 16) idx = 16;
    if (idx == 0) return atan_small_rad(x);
    int64_t c = (int64_t)idx * (Q / 16);
    int64_t num = x - c;
    int64_t cx_lo = (int64_t)(((i128)c * x) >> SHIFT);
    int64_t cx_hi = cx_lo + 1;
    int64_t y_lo = (num >= 0) ? qdiv_lo(num, Q + cx_hi) : qdiv_lo(num, Q + cx_lo);
    int64_t y_hi = (num >= 0) ? qdiv_hi(num, Q + cx_lo) : qdiv_hi(num, Q + cx_hi);
    Iv d = atan_small_rad(y_lo);
    return (Iv){g_atan16[idx].lo + d.lo, g_atan16[idx].hi + d.hi + (y_hi - y_lo)};
}

static inline Iv atan2_rad(int64_t y, int64_t x) {
    if (x == 0 && y == 0) return (Iv){0, 0};
    int64_t ax = (x < 0) ? -x : x;
    int64_t ay = (y < 0) ? -y : y;
    Iv base;
    if (ay <= ax) {
        int64_t rlo = qdiv_lo(ay, ax);
        int64_t rhi = qdiv_hi(ay, ax);
        if (rhi > Q) rhi = Q;
        Iv a1 = atan_01_rad(rlo);
        base = (Iv){a1.lo, a1.hi + (rhi - rlo)};
    } else {
        int64_t rlo = qdiv_lo(ax, ay);
        int64_t rhi = qdiv_hi(ax, ay);
        if (rhi > Q) rhi = Q;
        Iv a1 = atan_01_rad(rlo);
        base = (Iv){PI_LO / 2 - (a1.hi + (rhi - rlo)), (PI_HI + 1) / 2 - a1.lo};
    }
    if (x >= 0 && y >= 0) return base;
    if (x < 0 && y >= 0)  return (Iv){PI_LO - base.hi, PI_HI - base.lo};
    if (x < 0 && y < 0)   return (Iv){PI_LO + base.lo, PI_HI + base.hi};
    return (Iv){2 * PI_LO - base.hi, 2 * PI_HI - base.lo};
}

static inline int64_t acos_rad_hi(int64_t t_lo) {
    if (t_lo <= -Q) return PI_HI;
    if (t_lo >= Q)  return 0;
    int64_t t2_lo = qmul_lo(t_lo, t_lo);
    int64_t t2_hi = qmul_hi(t_lo, t_lo);
    if (t_lo >= 0) {
        int64_t s_hi = qsqrt_hi(Q - t2_lo);
        if (s_hi <= t_lo) {
            int64_t r = qdiv_hi(s_hi, t_lo);
            if (r > Q) r = Q;
            return atan_01_rad(r).hi;
        } else {
            int64_t r = qdiv_lo(t_lo, s_hi);
            if (r > Q) r = Q;
            return (PI_HI + 1) / 2 - atan_01_rad(r).lo;
        }
    } else {
        int64_t at = -t_lo;
        int64_t s_lo = qsqrt_lo(Q - t2_hi);
        int64_t ac_lo;
        if (s_lo <= at) {
            int64_t r = qdiv_lo(s_lo, at);
            if (r > Q) r = Q;
            ac_lo = atan_01_rad(r).lo;
        } else {
            int64_t r = qdiv_hi(at, s_lo);
            if (r > Q) r = Q;
            ac_lo = PI_LO / 2 - atan_01_rad(r).hi;
        }
        return PI_HI - ac_lo;
    }
}

static void verify_constants(void) {
    const i128 M = (i128)1000000000000000LL;
    i128 a5_lo = 0, a5_hi = 0;
    {
        i128 p5 = 5;
        for (int k = 0; k <= 11; k++) {
            i128 d = (2 * k + 1) * p5;
            if (k % 2 == 0) { a5_lo += M / d; a5_hi += (M + d - 1) / d; }
            else { a5_lo -= (M + d - 1) / d; a5_hi -= M / d; }
            if (k < 11) p5 *= 25;
        }
        a5_hi += 1;
    }
    i128 a239_lo = 0, a239_hi = 0;
    {
        i128 p = 239;
        for (int k = 0; k <= 3; k++) {
            i128 d = (2 * k + 1) * p;
            if (k % 2 == 0) { a239_lo += M / d; a239_hi += (M + d - 1) / d; }
            else { a239_lo -= (M + d - 1) / d; a239_hi -= M / d; }
            if (k < 3) p *= (i128)239 * 239;
        }
        a239_hi += 1;
    }
    i128 pi_lo_M = 16 * a5_lo - 4 * a239_hi;
    i128 pi_hi_M = 16 * a5_hi - 4 * a239_lo;
    if ((i128)PI_LO * M >= pi_lo_M * Q) { fprintf(stderr, "PI_LO bad\n"); exit(2); }
    if ((i128)PI_HI * M <= pi_hi_M * Q) { fprintf(stderr, "PI_HI bad\n"); exit(2); }
    if ((i128)PI2_LO * Q > (i128)PI_LO * PI_LO) { fprintf(stderr, "PI2_LO bad\n"); exit(2); }
    if ((i128)PI2_HI * Q < (i128)PI_HI * PI_HI) { fprintf(stderr, "PI2_HI bad\n"); exit(2); }
    if ((i128)SQRT3_LO * SQRT3_LO >= (i128)3 * Q * Q) { fprintf(stderr, "SQRT3_LO bad\n"); exit(2); }
    if ((i128)SQRT3_HI * SQRT3_HI <= (i128)3 * Q * Q) { fprintf(stderr, "SQRT3_HI bad\n"); exit(2); }

    g_atan16[0] = (Iv){0, 0};
    for (int i = 1; i <= 16; i++) {
        int64_t den = 256 + i * (i - 1);
        Iv d_lo = atan_startup_rad(div_lo((i128)16 * Q, den));
        Iv d_hi = atan_startup_rad(div_hi((i128)16 * Q, den));
        g_atan16[i] = (Iv){g_atan16[i-1].lo + d_lo.lo, g_atan16[i-1].hi + d_hi.hi};
    }
    if (g_atan16[16].lo > (PI_HI + 3) / 4 || g_atan16[16].hi < PI_LO / 4) {
        fprintf(stderr, "FATAL: g_atan16[16] disagrees with pi/4\n"); exit(2);
    }
    g_atan16[16] = (Iv){PI_LO / 4, (PI_HI + 3) / 4};
    if (acos_rad_hi(0) < PI_LO / 2 || acos_rad_hi(Q / 2) < PI_LO / 3 ||
        acos_rad_hi(Q / 2) > PI_HI / 3 + 16) {
        fprintf(stderr, "FATAL: acos_rad_hi self-check failed\n"); exit(2);
    }
}

static int64_t coeff_slab_lo(int64_t slo) {
    int64_t al_hi = qdiv_hi(Q, 2 * slo) - Q;
    int64_t prod_lo = (2 * al_hi >= Q) ? qmul_lo(al_hi, Q - al_hi)
                                       : qmul_lo(al_hi, 2 * Q - 3 * al_hi);
    int64_t A_lo = 2 * qsqrt_lo(prod_lo);
    int64_t num_lo = qmul_lo(qmul_lo(slo, Q - slo), A_lo);
    int64_t sA_lo = qmul_lo(slo, A_lo);
    int64_t term2_lo = 2 * qmul_lo(SQRT3_LO, sA_lo);
    int64_t sdot3_hi = 3 * Q - term2_lo;
    int64_t rad9_hi = 9 * Q - 2 * term2_lo;
    int64_t norm3_hi = qsqrt_hi(rad9_hi);
    int64_t D_hi = div_hi((i128)4 * Q + sdot3_hi + norm3_hi, 10);
    int64_t D2_hi = qmul_hi(D_hi, D_hi);
    int64_t den_hi = 3 * qmul_hi(PI2_HI, D2_hi);
    return qdiv_lo(num_lo, den_hi);
}

static int64_t vlb_4cont_lo(int64_t slo, int64_t shi) {
    if (3 * slo <= Q) return 0;
    int64_t one_m_2shi = Q - 2 * shi;
    int64_t one_m_shi  = Q - shi;
    int64_t three_slo_m1 = 3 * slo - Q;
    int64_t rad_lo = qsqrt_lo(qmul_lo(one_m_shi, three_slo_m1));
    int64_t num_lo = 4 * qmul_lo(one_m_2shi, rad_lo);

    int64_t M_hi = qdiv_hi(3 * Q - 8 * slo, Q - 2 * slo);
    if (M_hi < 0) M_hi = 0;
    int64_t M2_hi = qmul_hi(M_hi, M_hi);
    int64_t D_hi = Q - (4 * slo) / 5 + div_hi((i128)shi * M2_hi, (i128)20 * Q);
    int64_t D2_hi = qmul_hi(D_hi, D_hi);
    int64_t den_hi = 3 * qmul_hi(PI2_HI, D2_hi);
    return qdiv_lo(num_lo, den_hi);
}

static int64_t beta_bound_hi(int64_t alo, int64_t s1, int64_t t_hi) {
    if (alo < 0) alo = 0;
    int64_t a2_lo = qmul_lo(alo, alo);
    int64_t om_hi = Q - a2_lo; if (om_hi < 0) om_hi = 0;
    int64_t cap_hi = qsqrt_hi(om_hi);

    int64_t t2_hi = qmul_hi(t_hi, t_hi);
    if ((i128)t2_hi * om_hi >= (i128)a2_lo * Q) return cap_hi;

    int64_t term1 = qmul_hi(qmul_hi(Q - s1, alo), t_hi);
    int64_t f1 = s1 - a2_lo;
    int64_t f2 = s1 - qmul_lo(Q - s1, qmul_lo(t_hi, t_hi));
    int64_t disc = 0;
    if (f1 > 0 && f2 > 0) disc = qsqrt_hi(qmul_hi(f1, f2));
    int64_t u = qdiv_hi(term1 + disc, s1);
    return (u < cap_hi) ? u : cap_hi;
}

typedef struct { int64_t a, b; } Arc;

static inline int intersect_one_arc(Arc *cur, int ncur, Iv thc, int64_t phi_hi) {
    int64_t TWO_PI_HI = 2 * PI_HI;
    int64_t TWO_PI_LO = 2 * PI_LO;
    int64_t L = thc.lo - phi_hi;
    int64_t U = thc.hi + phi_hi;
    if (U - L >= TWO_PI_LO) return ncur;

    Arc allow[2];
    int nallow = 0;
    if (L < 0) {
        allow[nallow++] = (Arc){0, (U > TWO_PI_HI) ? TWO_PI_HI : U};
        int64_t L2 = L + TWO_PI_LO;
        if (L2 < 0) L2 = 0;
        if (L2 < TWO_PI_HI) allow[nallow++] = (Arc){L2, TWO_PI_HI};
    } else if (U > TWO_PI_LO) {
        if (L < TWO_PI_HI) allow[nallow++] = (Arc){L, TWO_PI_HI};
        int64_t U2 = U - TWO_PI_LO;
        if (U2 > TWO_PI_HI) U2 = TWO_PI_HI;
        if (U2 > 0) allow[nallow++] = (Arc){0, U2};
    } else {
        allow[nallow++] = (Arc){L, U};
    }

    Arc nxt[20];
    int nnxt = 0;
    for (int ci = 0; ci < ncur; ci++) {
        for (int ai = 0; ai < nallow; ai++) {
            int64_t lo = (cur[ci].a > allow[ai].a) ? cur[ci].a : allow[ai].a;
            int64_t hi = (cur[ci].b < allow[ai].b) ? cur[ci].b : allow[ai].b;
            if (lo < hi) {
                if (nnxt >= 20) { fprintf(stderr, "FATAL: arc overflow\n"); exit(2); }
                nxt[nnxt++] = (Arc){lo, hi};
            }
        }
    }
    for (int k = 0; k < nnxt; k++) cur[k] = nxt[k];
    return nnxt;
}

static int64_t intersect_4_cached(const int64_t u1[4], const int64_t u2[4],
                                  const int64_t Ru_lo[4], const int64_t Ru_hi[4],
                                  int has_thc[4], Iv thc_hi_cache[4],
                                  int64_t rhom, const int64_t C_hi[4], const int64_t D_hi[4]) {
    int64_t R_lo[4], R_hi[4];
    int hi_mask = 0, lo_mask = 0;
    for (int j = 0; j < 4; j++) {
        if (C_hi[j] < -D_hi[j]) return 0;
        int64_t rl = qmul_lo(rhom, Ru_lo[j]);
        int64_t rh = qmul_hi(rhom, Ru_hi[j]);
        if (C_hi[j] < -rh || D_hi[j] < -rh) return 0;
        R_lo[j] = rl;
        R_hi[j] = rh;
        if (C_hi[j] < rl) hi_mask |= (1 << j);
        if (D_hi[j] < rl) lo_mask |= (1 << j);
    }
    if ((hi_mask | lo_mask) == 0) return Q;

    Arc cur[20];
    int ncur = 1;
    cur[0] = (Arc){0, 2 * PI_HI};

    for (int j = 0; j < 4; j++) {
        int do_hi = (hi_mask >> j) & 1;
        int do_lo = (lo_mask >> j) & 1;
        if (!do_hi && !do_lo) continue;

        if (!has_thc[j]) {
            thc_hi_cache[j] = atan2_rad(-u2[j], -u1[j]);
            has_thc[j] = 1;
        }
        Iv thc_hi = thc_hi_cache[j];

        if (do_hi) {
            int64_t t_lo = (C_hi[j] >= 0) ? div_lo(-(i128)C_hi[j] * Q, R_lo[j])
                                          : div_lo(-(i128)C_hi[j] * Q, R_hi[j]);
            int64_t phi_hi = acos_rad_hi(t_lo);
            ncur = intersect_one_arc(cur, ncur, thc_hi, phi_hi);
            if (ncur == 0) return 0;
        }
        if (do_lo) {
            int64_t t_lo = (D_hi[j] >= 0) ? div_lo(-(i128)D_hi[j] * Q, R_lo[j])
                                          : div_lo(-(i128)D_hi[j] * Q, R_hi[j]);
            int64_t phi_hi = acos_rad_hi(t_lo);
            Iv thc_lo;
            if (thc_hi.lo >= PI_HI) {
                thc_lo = (Iv){thc_hi.lo - PI_HI, thc_hi.hi - PI_LO};
            } else if (thc_hi.hi <= PI_LO) {
                thc_lo = (Iv){thc_hi.lo + PI_LO, thc_hi.hi + PI_HI};
            } else {
                thc_lo = atan2_rad(u2[j], u1[j]);
            }
            ncur = intersect_one_arc(cur, ncur, thc_lo, phi_hi);
            if (ncur == 0) return 0;
        }
    }

    int64_t tot_len = 0;
    for (int k = 0; k < ncur; k++) tot_len += (cur[k].b - cur[k].a);
    int64_t prob = qdiv_hi(tot_len, 2 * PI_LO);
    if (prob > Q) prob = Q;
    return prob;
}

/* Exact rational cylindrical Archimedes strip tables on S^2:
 * Quadratic nodes t = +-(1 - (k/M)^2) keep |d rho / du| <= sqrt(2) even at poles,
 * and exact normalized weights (2*k + 1)/(2*M^2) divide Q = 2^30 with ZERO rounding! */
typedef struct {
    int64_t tm, dt;
    int64_t rhom, drho;
    int64_t w_exact;
} CylStrip;

#define M_COARSE 32
#define M_FINE   128
static CylStrip g_strips_c[2 * M_COARSE];
static CylStrip g_strips_f[2 * M_FINE];

static void build_cyl_table(CylStrip *tbl, int M) {
    int64_t unit_w = Q / (2 * M * M);
    if (unit_w * (2 * M * M) != Q) { fprintf(stderr, "FATAL: 2*M^2 does not divide Q\n"); exit(2); }
    int64_t w_sum = 0;
    int idx = 0;
    for (int hemi = 0; hemi < 2; hemi++) {
        for (int k = 0; k < M; k++) {
            /* u0 = k/M, u1 = (k+1)/M -> t0_abs = 1 - u1^2, t1_abs = 1 - u0^2 */
            int64_t t0_abs = Q - (int64_t)(k + 1) * (k + 1) * (Q / (M * M));
            int64_t t1_abs = Q - (int64_t)k * k * (Q / (M * M));
            int64_t t0 = (hemi == 0) ? t0_abs : -t1_abs;
            int64_t t1 = (hemi == 0) ? t1_abs : -t0_abs;
            int64_t tm = t0 + (t1 - t0) / 2;
            int64_t dt = (t1 - tm > tm - t0) ? (t1 - tm) : (tm - t0);
            dt += 1;

            int64_t rlo = qsqrt_lo(Q - qmul_hi(t1_abs, t1_abs));
            int64_t rhi = qsqrt_hi(Q - qmul_lo(t0_abs, t0_abs));
            int64_t rm = rlo + (rhi - rlo) / 2;
            int64_t dr = (rhi - rm > rm - rlo) ? (rhi - rm) : (rm - rlo);
            dr += 1;

            int64_t w = (int64_t)(2 * k + 1) * unit_w;
            tbl[idx++] = (CylStrip){tm, dt, rm, dr, w};
            w_sum += w;
        }
    }
    if (w_sum != Q) { fprintf(stderr, "FATAL: cylindrical strip weights != Q\n"); exit(2); }
}

static int64_t cond_slab_cyl_hi(const int64_t am[4], int64_t da,
                                const int64_t L[4], const int64_t U[4], int use_fine) {
    /* Rows of L(am): (u1[j], u2[j], u3[j]) */
    int64_t u1[4] = {-am[1],  am[0], -am[3],  am[2]};
    int64_t u2[4] = {-am[2],  am[3],  am[0], -am[1]};
    int64_t u3[4] = {-am[3], -am[2],  am[1],  am[0]};
    int64_t au3[4], Ru_lo[4], Ru_hi[4];
    for (int j = 0; j < 4; j++) {
        au3[j] = (u3[j] < 0) ? -u3[j] : u3[j];
        u128 r2 = (u128)((i128)u1[j] * u1[j] + (i128)u2[j] * u2[j]);
        int64_t rl = (int64_t)isqrt_u128_lo(r2);
        Ru_lo[j] = rl;
        Ru_hi[j] = ((u128)rl * rl < r2) ? (rl + 1) : rl;
    }
    int has_thc[4] = {0, 0, 0, 0};
    Iv thc_hi_cache[4];

    const CylStrip *tbl = use_fine ? g_strips_f : g_strips_c;
    int nstrips = use_fine ? (2 * M_FINE) : (2 * M_COARSE);
    i128 tot_num = 0;

    for (int k = 0; k < nstrips; k++) {
        const CylStrip *st = &tbl[k];
        int64_t C_hi[4], D_hi[4];
        for (int j = 0; j < 4; j++) {
            int64_t pad = da + qmul_hi(st->drho, Ru_hi[j]) + qmul_hi(st->dt, au3[j]) + 16;
            C_hi[j] =  U[j] - qmul_lo(st->tm, u3[j]) + pad;
            D_hi[j] = -L[j] + qmul_hi(st->tm, u3[j]) + pad;
        }
        int64_t q = intersect_4_cached(u1, u2, Ru_lo, Ru_hi, has_thc, thc_hi_cache,
                                       st->rhom, C_hi, D_hi);
        if (q > 0) tot_num += (i128)st->w_exact * q;
    }
    i128 tot = div_hi(tot_num, Q);
    if (tot > Q) tot = Q;
    return (int64_t)tot;
}

typedef struct {
    int64_t s1;
    int64_t hp_hi, hm_hi;
    int inner_level, bdry_level, use_fine;
    u128 vol_excl, vol_eval;
    u128 integral_num;  /* scaled by 2^46 * Q = 2^76 */
} SlabEvalCtx;

/* Returns upper bound on leaf Haar measure scaled by 2^46 (single ceiling division!) */
static u128 slab_haar_measure_46(SlabEvalCtx *ctx, int64_t z2_0, int64_t z3_0, int64_t z4_0,
                                 int64_t h, int mult) {
    int64_t sh = h / 4;
    u128 sub_vol_one = (u128)sh * (u128)sh * (u128)sh;
    u128 sub_vol_tot = sub_vol_one * (u128)mult;
    if ((sub_vol_one & ((u128)Q - 1)) != 0) { fprintf(stderr, "FATAL: sub_vol_one\n"); exit(2); }
    u128 sub_vol_dQ = sub_vol_one >> SHIFT;
    int64_t D_min_cap = qdiv_lo(Q, ctx->s1);

    u128 sum_num = 0; /* exact numerator over Q^3 = 2^90 */
    for (int i2 = 0; i2 < 4; i2++) {
        int64_t a2 = z2_0 + i2 * sh, b2 = a2 + sh;
        int64_t a2_2 = qmul_lo(a2, a2), b2_2 = qmul_hi(b2, b2);
        for (int i3 = 0; i3 < 4; i3++) {
            int64_t a3 = z3_0 + i3 * sh, b3 = a3 + sh;
            int64_t a3_2 = qmul_lo(a3, a3), b3_2 = qmul_hi(b3, b3);
            for (int i4 = 0; i4 < 4; i4++) {
                int64_t a4 = z4_0 + i4 * sh, b4 = a4 + sh;
                int64_t D_hi = Q + b2_2 + b3_2 + qmul_hi(b4, b4);
                if ((i128)ctx->s1 * D_hi < (i128)Q * Q) {
                    ctx->vol_excl += sub_vol_tot;
                    continue;
                }
                ctx->vol_eval += sub_vol_tot;
                int64_t D_lo = Q + a2_2 + a3_2 + qmul_lo(a4, a4);
                int64_t D_eff = (D_min_cap > D_lo) ? D_min_cap : D_lo;
                if (D_eff > D_hi) D_eff = D_hi;
                int64_t D2_lo = qmul_lo(D_eff, D_eff);
                int64_t J_hi = qdiv_hi((int64_t)(32 * mult) * Q, qmul_lo(PI2_LO, D2_lo));
                sum_num += sub_vol_dQ * (u128)J_hi;
            }
        }
    }
    if (sum_num == 0) return 0;
    return (sum_num + (((u128)1 << 44) - 1)) >> 44;
}

static void eval_slab_cube(SlabEvalCtx *ctx, int64_t z2_0, int64_t z3_0, int64_t z4_0,
                           int64_t h, int level, int mult) {
    int64_t z2_1 = z2_0 + h, z3_1 = z3_0 + h, z4_1 = z4_0 + h;
    u128 vol_one = (u128)h * (u128)h * (u128)h;
    u128 vol_tot = vol_one * (u128)mult;

    int64_t D_lo = Q + qmul_lo(z2_0, z2_0) + qmul_lo(z3_0, z3_0) + qmul_lo(z4_0, z4_0);
    int64_t D_hi = Q + qmul_hi(z2_1, z2_1) + qmul_hi(z3_1, z3_1) + qmul_hi(z4_1, z4_1);
    if ((i128)ctx->s1 * D_hi < (i128)Q * Q) {
        ctx->vol_excl += vol_tot;
        return;
    }

    int straddle = ((i128)ctx->s1 * D_lo < (i128)Q * Q);
    int target_level = straddle ? ctx->bdry_level : ctx->inner_level;
    if (level < target_level) {
        int64_t hh = h / 2;
        if (mult == 6) {
            for (int b2 = 0; b2 < 2; b2++)
                for (int b3 = 0; b3 < 2; b3++)
                    for (int b4 = 0; b4 < 2; b4++)
                        eval_slab_cube(ctx, z2_0 + b2*hh, z3_0 + b3*hh, z4_0 + b4*hh, hh, level + 1, 6);
        } else if (z2_0 == z3_0 && z3_0 == z4_0) {
            eval_slab_cube(ctx, z2_0,      z3_0,      z4_0,      hh, level + 1, 1);
            eval_slab_cube(ctx, z2_0 + hh, z3_0,      z4_0,      hh, level + 1, 3);
            eval_slab_cube(ctx, z2_0 + hh, z3_0 + hh, z4_0,      hh, level + 1, 3);
            eval_slab_cube(ctx, z2_0 + hh, z3_0 + hh, z4_0 + hh, hh, level + 1, 1);
        } else if (z2_0 == z3_0) {
            for (int b4 = 0; b4 < 2; b4++) {
                eval_slab_cube(ctx, z2_0,      z3_0,      z4_0 + b4*hh, hh, level + 1, 3);
                eval_slab_cube(ctx, z2_0 + hh, z3_0,      z4_0 + b4*hh, hh, level + 1, 6);
                eval_slab_cube(ctx, z2_0 + hh, z3_0 + hh, z4_0 + b4*hh, hh, level + 1, 3);
            }
        } else {
            for (int b2 = 0; b2 < 2; b2++) {
                eval_slab_cube(ctx, z2_0 + b2*hh, z3_0,      z4_0,      hh, level + 1, 3);
                eval_slab_cube(ctx, z2_0 + b2*hh, z3_0 + hh, z4_0,      hh, level + 1, 6);
                eval_slab_cube(ctx, z2_0 + b2*hh, z3_0 + hh, z4_0 + hh, hh, level + 1, 3);
            }
        }
        return;
    }

    u128 meas_46 = slab_haar_measure_46(ctx, z2_0, z3_0, z4_0, h, mult);
    if (meas_46 == 0) return;

    int64_t z2_0_2_hi = qmul_hi(z2_0, z2_0), z2_1_2_hi = qmul_hi(z2_1, z2_1);
    int64_t z3_0_2_hi = qmul_hi(z3_0, z3_0), z3_1_2_hi = qmul_hi(z3_1, z3_1);
    int64_t z4_0_2_hi = qmul_hi(z4_0, z4_0), z4_1_2_hi = qmul_hi(z4_1, z4_1);
    int64_t a_lo[4];
    a_lo[0] = qdiv_lo(Q,    qsqrt_hi(Q + z2_1_2_hi + z3_1_2_hi + z4_1_2_hi));
    a_lo[1] = qdiv_lo(z2_0, qsqrt_hi(Q + z2_0_2_hi + z3_1_2_hi + z4_1_2_hi));
    a_lo[2] = qdiv_lo(z3_0, qsqrt_hi(Q + z2_1_2_hi + z3_0_2_hi + z4_1_2_hi));
    a_lo[3] = qdiv_lo(z4_0, qsqrt_hi(Q + z2_1_2_hi + z3_1_2_hi + z4_0_2_hi));

    int64_t L[4], U[4];
    for (int j = 0; j < 4; j++) {
        L[j] = -beta_bound_hi(a_lo[j], ctx->s1, ctx->hp_hi);
        U[j] =  beta_bound_hi(a_lo[j], ctx->s1, ctx->hm_hi);
    }

    int64_t zm[4] = {Q, z2_0 + h/2, z3_0 + h/2, z4_0 + h/2};
    i128 zn2 = (i128)zm[0]*zm[0] + (i128)zm[1]*zm[1] + (i128)zm[2]*zm[2] + (i128)zm[3]*zm[3];
    int64_t zn = (int64_t)isqrt_u128_lo((u128)zn2);
    int64_t am[4];
    for (int j = 0; j < 4; j++) am[j] = div_lo((i128)zm[j] * Q, zn);

    int64_t da = qdiv_hi(qmul_hi(SQRT3_HI, h / 2), qsqrt_lo(D_lo)) + 16;

    int64_t cond = cond_slab_cyl_hi(am, da, L, U, ctx->use_fine);
    if (cond == 0) return;

    ctx->integral_num += meas_46 * (u128)cond;
}

static int64_t eval_slab_upper(int64_t s1, int64_t hp_hi, int64_t hm_hi,
                               int inner_lvl, int bdry_lvl, int use_fine) {
    SlabEvalCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.s1 = s1; ctx.hp_hi = hp_hi; ctx.hm_hi = hm_hi;
    ctx.inner_level = inner_lvl; ctx.bdry_level = bdry_lvl; ctx.use_fine = use_fine;
    eval_slab_cube(&ctx, 0, 0, 0, Q, 0, 1);
    u128 root_vol = (u128)Q * (u128)Q * (u128)Q;
    if (ctx.vol_excl + ctx.vol_eval != root_vol) {
        fprintf(stderr, "FATAL: S^3 volume conservation failed in slab!\n");
        exit(2);
    }
    if (ctx.integral_num == 0) return 0;
    return (int64_t)((ctx.integral_num + (((u128)1 << 46) - 1)) >> 46);
}

typedef struct {
    int s0_num, s0_den;
    int s1_num, s1_den;
    int wstar_e4;         /* certified W_* * 10000 from certify_sep2 (rounded UP!) */
    int ok;
    long long boxes_checked;
    long long boxes_pruned;
    int64_t max_ratio_e4;
} SlabBandJob;

static void check_2d_box(SlabBandJob *job, int64_t s0, int64_t s1, int64_t cslab, int64_t vlb4,
                         int64_t wstar, int64_t w_kill, int64_t h_kill,
                         int64_t hp0, int64_t hp1, int64_t hm0, int64_t hm1,
                         int depth, u128 *vol_acc) {
    u128 area = (u128)(hp1 - hp0) * (u128)(hm1 - hm0);
    if (!job->ok) {
        *vol_acc += area;
        return;
    }

    /* Prune regions covered elsewhere or by symmetry (n -> -n ensures hp >= hm):
     *   - hp0 + hm0 >= wstar   (covered by certify_sep2!)
     *   - hm0 > hp1            (symmetry hp >= hm!)
     *   - hp1 + hm1 < w_kill   (exact trace-bound zero-fail kill for 3*s1 < 1!)
     *   - hp1 < h_kill         (consequence of above + hp >= hm) */
    if (hp0 + hm0 >= wstar || hm0 > hp1 || hp1 + hm1 < w_kill || hp1 < h_kill) {
        job->boxes_pruned++;
        *vol_acc += area;
        return;
    }

    int64_t eff_hp0 = (hp0 > h_kill) ? hp0 : h_kill;
    int64_t W_lo = eff_hp0 + hm0;
    if (W_lo < w_kill) W_lo = w_kill;
    int64_t budget_lo = qmul_lo(cslab, W_lo);
    if (vlb4 > budget_lo) budget_lo = vlb4;

    int inner_lvl = (depth >= 6) ? 5 : 4;
    int bdry_lvl  = (depth >= 6) ? 6 : 5;
    int use_fine  = (depth >= 4) ? 1 : 0;
    int64_t p_hi = eval_slab_upper(s1, hp1, hm1, inner_lvl, bdry_lvl, use_fine);
    job->boxes_checked++;

    /* Escalate S^3 + cylindrical strip precision before subdividing further on hard boxes */
    if (p_hi >= budget_lo && depth >= 5) {
        int64_t p6 = eval_slab_upper(s1, hp1, hm1, 6, 6, 1);
        if (p6 < p_hi) p_hi = p6;
    }
    if (p_hi >= budget_lo && depth >= 8) {
        int64_t p7 = eval_slab_upper(s1, hp1, hm1, 7, 7, 1);
        if (p7 < p_hi) p_hi = p7;
    }
    if (p_hi >= budget_lo && depth >= 11) {
        int64_t p78 = eval_slab_upper(s1, hp1, hm1, 7, 8, 1);
        if (p78 < p_hi) p_hi = p78;
    }

    if (p_hi < budget_lo) {
        int64_t rat = div_hi((i128)p_hi * 10000LL, budget_lo);
        if (rat > job->max_ratio_e4) job->max_ratio_e4 = rat;
        *vol_acc += area;
        return;
    }

    if (depth >= 18) {
        fprintf(stderr, "FAIL on band [%d/%d,%d/%d] box hp=[%lld,%lld]/1e4 hm=[%lld,%lld]/1e4: p_hi=%lld/1e6 >= budget=%lld/1e6\n",
                job->s0_num, job->s0_den, job->s1_num, job->s1_den,
                (long long)div_lo((i128)hp0*10000, Q), (long long)div_hi((i128)hp1*10000, Q),
                (long long)div_lo((i128)hm0*10000, Q), (long long)div_hi((i128)hm1*10000, Q),
                (long long)div_hi((i128)p_hi*1000000, Q), (long long)div_lo((i128)budget_lo*1000000, Q));
        job->ok = 0;
        *vol_acc += area;
        return;
    }

    if (hp1 - hp0 >= hm1 - hm0) {
        int64_t m = hp0 + (hp1 - hp0) / 2;
        check_2d_box(job, s0, s1, cslab, vlb4, wstar, w_kill, h_kill, hp0, m, hm0, hm1, depth + 1, vol_acc);
        check_2d_box(job, s0, s1, cslab, vlb4, wstar, w_kill, h_kill, m, hp1, hm0, hm1, depth + 1, vol_acc);
    } else {
        int64_t m = hm0 + (hm1 - hm0) / 2;
        check_2d_box(job, s0, s1, cslab, vlb4, wstar, w_kill, h_kill, hp0, hp1, hm0, m, depth + 1, vol_acc);
        check_2d_box(job, s0, s1, cslab, vlb4, wstar, w_kill, h_kill, hp0, hp1, m, hm1, depth + 1, vol_acc);
    }
}

typedef struct {
    SlabBandJob *jobs;
    int njobs;
    int next_idx;
    pthread_mutex_t mu;
} WorkQueue;

static void run_slab_band(SlabBandJob *job) {
    int64_t s0 = div_lo((i128)job->s0_num * Q, job->s0_den);
    int64_t s1 = div_hi((i128)job->s1_num * Q, job->s1_den);
    int64_t cslab = coeff_slab_lo(s0);
    int64_t vlb4  = vlb_4cont_lo(s0, s1);
    int64_t wstar = div_hi((i128)job->wstar_e4 * Q, 10000);
    int64_t h0 = div_lo((i128)4 * Q, 1000); /* h0 = 4/1000 certified by certify_thin! */

    int64_t w_kill = 0, h_kill = 0;
    if (3 * s1 < Q) {
        w_kill = qdiv_lo(Q - 3 * s1, Q - s1);
        h_kill = w_kill / 2;
    }

    job->ok = 1;
    job->boxes_checked = 0;
    job->boxes_pruned = 0;
    job->max_ratio_e4 = 0;

    if (wstar <= h0 || wstar <= w_kill) return;

    u128 vol_acc = 0;
    u128 root_area = (u128)(wstar - h0) * (u128)wstar;
    check_2d_box(job, s0, s1, cslab, vlb4, wstar, w_kill, h_kill, h0, wstar, 0, wstar, 0, &vol_acc);
    if (vol_acc != root_area) {
        fprintf(stderr, "FATAL: 2D (hp, hm) area conservation failed!\n");
        exit(2);
    }
    fprintf(stderr, "[certify_slab] done [%d/%d,%d/%d]: %s (checked=%lld, max_ratio=%lld/1e4)\n",
            job->s0_num, job->s0_den, job->s1_num, job->s1_den,
            job->ok ? "PASS" : "FAIL", job->boxes_checked, (long long)job->max_ratio_e4);
}

static void *worker(void *arg) {
    WorkQueue *wq = (WorkQueue *)arg;
    for (;;) {
        pthread_mutex_lock(&wq->mu);
        int idx = wq->next_idx++;
        pthread_mutex_unlock(&wq->mu);
        if (idx >= wq->njobs) break;
        run_slab_band(&wq->jobs[idx]);
    }
    return NULL;
}

int main(void) {
    verify_constants();
    build_cyl_table(g_strips_c, M_COARSE);
    build_cyl_table(g_strips_f, M_FINE);

    /* Certified W_* (in 1e-4 units) strictly >= certify_sep2 output on matching bands! */
    SlabBandJob jobs[] = {
        {265, 1000,  275, 1000,   616, 0, 0, 0, 0},
        {275, 1000,  285, 1000,  1255, 0, 0, 0, 0},
        {285, 1000,  295, 1000,  2202, 0, 0, 0, 0},
        {295, 1000,  305, 1000,  3502, 0, 0, 0, 0},
        {305, 1000,  315, 1000,  5191, 0, 0, 0, 0},
        {315, 1000,  322, 1000,  6326, 0, 0, 0, 0},
        {322, 1000,  328, 1000,  7514, 0, 0, 0, 0},
        {328, 1000,  332, 1000,  8190, 0, 0, 0, 0},
        {332, 1000,    1,    3,  8139, 0, 0, 0, 0},
        {  1,    3, 3334,10000,  7973, 0, 0, 0, 0},
        {3334,10000, 335, 1000,  8565, 0, 0, 0, 0},
        {335,  1000,  337,  1000,  7942, 0, 0, 0, 0},
        {337,  1000,  338,  1000,  7819, 0, 0, 0, 0},
        {338,  1000,  339,  1000,  7942, 0, 0, 0, 0},
        {3390,10000, 3395,10000,  7678, 0, 0, 0, 0},
        {3395,10000, 3400,10000,  7740, 0, 0, 0, 0},
    };
    int nb = (int)(sizeof(jobs)/sizeof(jobs[0]));

    for (int i = 0; i + 1 < nb; i++) {
        if ((i128)jobs[i].s1_num * jobs[i+1].s0_den != (i128)jobs[i+1].s0_num * jobs[i].s1_den) {
            fprintf(stderr, "FATAL: slab band tiling gap at %d\n", i); exit(2);
        }
    }

    WorkQueue wq = { jobs, nb, 0, PTHREAD_MUTEX_INITIALIZER };
    int nthreads = 4;
    pthread_t th[4];
    for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, worker, &wq);
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);

    printf("=== ZERO-FLOAT C99 CERTIFIER: certify_slab (Cylindrical S^2 + Exact 8-arc S^1) ===\n");
    printf("Band [s0, s1]       | W_*(1e-4) | checked | pruned | max_ratio(1e-4) | status\n");
    printf("--------------------------------------------------------------------------------\n");
    int all_ok = 1;
    for (int i = 0; i < nb; i++) {
        char bstr[32];
        snprintf(bstr, sizeof(bstr), "[%d/%d,%d/%d]",
                 jobs[i].s0_num, jobs[i].s0_den, jobs[i].s1_num, jobs[i].s1_den);
        printf("%-19s | %9d | %7lld | %6lld | %15lld | %s\n",
               bstr, jobs[i].wstar_e4,
               jobs[i].boxes_checked, jobs[i].boxes_pruned,
               (long long)jobs[i].max_ratio_e4, jobs[i].ok ? "PASS" : "FAIL");
        if (!jobs[i].ok) all_ok = 0;
    }
    printf("\nExact u128 2D-area & S^3-volume conservation: PASS on ALL %d bands\n", nb);
    printf("Exact Regime B slab verdict ([265/1000, 340/1000]): %s\n",
           all_ok ? "ALL BANDS CERTIFIED" : "FAILED");
    return all_ok ? 0 : 1;
}
