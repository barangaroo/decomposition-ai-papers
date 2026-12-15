/*
 * certify_sep2.c — Zero-float, zero-libm C99 interval certifier for
 * P8_cross = {+-e1, +-e2, +-e3, +-e4} 2-contact + barycentric-antipode failure bound
 * on s in [265/1000, 375/1000], tau in [1 - 1/(2s), -1/3].
 *
 * Certified mathematical ingredients:
 *   1. For any two Jung contacts v_1, v_2 in partial Cap(c, sqrt(s)) with t_1.t_2 = tau,
 *      every u in C satisfies u.(lam*v_1 + (1-lam)*v_2) >= 1/2 for all lam in [0, 1].
 *      Using lam = 1 (for g_1) and lam in {0, 1/4, 1/2, 3/4} (for g_2 given g_1) gives
 *      a single tight upper bound A[j] cos th + B[j] sin th <= C_hi[j] on S^1.
 *   2. For s > 1/3 (Regime C), Caratheodory gives 4 contacts with sum w_i t_i = 0 and
 *      w_i in [6s - 2, 1 - 2s]. Equalizing t_1, t_2 by convexity gives:
 *        u.(sqrt(1-s)*c - sqrt(s)*rho_0*(t_1 + t_2)) >= 1/2
 *      for rho_0 = (6*s0 - 2)/(5 - 12*s0) > 0, yielding a simultaneous LOWER bound
 *      A[j] cos th + B[j] sin th >= -D_hi[j] on the exact same circle S^1.
 *   3. Exact 8-arc (4 upper + 4 lower) S^1 intersection via pure-integer alternating-series
 *      atan / acos (ZERO S^1 discretization padding, ZERO lookup tables, ZERO libm),
 *      with hoisted per-cell (Ru, atan2) shared across ALL active bands and tau slices.
 *   4. Three-level S^2 hierarchy: 8x8 coarse -> 32x32 mid -> 64x64 fine (subdividing a
 *      32x32 mid cell to 64x64 ONLY for (band, tau) pairs where mid_q > 0), with exact
 *      closed-form solid-angle area F(p, q) = atan(pq / sqrt(1 + p^2 + q^2)) and exact
 *      1/R_lo Lipschitz cell radii.
 *   5. Exact permutation-orbit symmetry on [0, 1]^3 with exact u128 volume conservation
 *      verified independently for EVERY s-band and 4x4x4 Haar Jacobian sub-quadrature
 *      on every leaf cube.
 *
 * Build (NO -lm):
 *   clang -O3 -Wall -Wextra -Werror -pthread certify_sep2.c -o certify_sep2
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

static inline Iv iv_sqr(Iv a) {
    if (a.lo >= 0) return (Iv){qmul_lo(a.lo, a.lo), qmul_hi(a.hi, a.hi)};
    if (a.hi <= 0) return (Iv){qmul_lo(a.hi, a.hi), qmul_hi(a.lo, a.lo)};
    int64_t m = (-a.lo > a.hi) ? -a.lo : a.hi;
    return (Iv){0, qmul_hi(m, m)};
}

static Iv g_atan16[17];

/* Startup high-precision alternating-series atan for |y| <= Q/10 (used ONLY to build g_atan16) */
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

/* Fast exact 3-term alternating-series atan for |y| <= Q/24:
 * |y|^7 / 7 <= (1/24)^7 / 7 < 3.2e-11 < 1 / 2^30 = 9.3e-10, so subtracting 1 ULP on rlo
 * strictly encloses the entire alternating remainder! */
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

static Iv solid_angle_F(int64_t p, int64_t q) {
    int neg = 0;
    if (p < 0) { p = -p; neg ^= 1; }
    if (q < 0) { q = -q; neg ^= 1; }
    int64_t pq_lo = qmul_lo(p, q), pq_hi = qmul_hi(p, q);
    int64_t d2_lo = Q + qmul_lo(p, p) + qmul_lo(q, q);
    int64_t d2_hi = Q + qmul_hi(p, p) + qmul_hi(q, q);
    int64_t rlo = qdiv_lo(pq_lo, qsqrt_hi(d2_hi));
    int64_t rhi = qdiv_hi(pq_hi, qsqrt_lo(d2_lo));
    if (rhi > Q) rhi = Q;
    Iv a = atan_01_rad(rlo);
    Iv res = {a.lo, a.hi + (rhi - rlo)};
    if (neg) return (Iv){-res.hi, -res.lo};
    return res;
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

    /* Pure-integer self-verified 17-point table g_atan16[i] enclosing atan(i/16)
     * via exact angle-difference identity atan(i/16) - atan((i-1)/16) = atan(16 / (256 + i*(i-1))). */
    g_atan16[0] = (Iv){0, 0};
    for (int i = 1; i <= 16; i++) {
        int64_t den = 256 + i * (i - 1);
        int64_t y_lo = div_lo((i128)16 * Q, den);
        int64_t y_hi = div_hi((i128)16 * Q, den);
        Iv d_lo = atan_startup_rad(y_lo);
        Iv d_hi = atan_startup_rad(y_hi);
        g_atan16[i] = (Iv){g_atan16[i-1].lo + d_lo.lo, g_atan16[i-1].hi + d_hi.hi};
    }
    /* Cross-check g_atan16[16] against Machin's pi/4! */
    if (g_atan16[16].lo > (PI_HI + 3) / 4 || g_atan16[16].hi < PI_LO / 4) {
        fprintf(stderr, "FATAL: g_atan16[16] disagrees with pi/4\n"); exit(2);
    }
    g_atan16[16] = (Iv){PI_LO / 4, (PI_HI + 3) / 4};
    for (int i = 0; i < 16; i++) {
        if (g_atan16[i].hi >= g_atan16[i+1].lo) {
            fprintf(stderr, "FATAL: g_atan16 monotonicity failed at %d\n", i); exit(2);
        }
    }
    if (acos_rad_hi(0) < PI_LO / 2 || acos_rad_hi(Q / 2) < PI_LO / 3 ||
        acos_rad_hi(Q / 2) > PI_HI / 3 + 16) {
        fprintf(stderr, "FATAL: acos_rad_hi self-check failed\n"); exit(2);
    }
    Iv f11 = solid_angle_F(Q, Q);
    if (f11.lo > PI_HI / 6 + 4 || f11.hi < PI_LO / 6 - 4) {
        fprintf(stderr, "FATAL: solid_angle_F self-check failed\n"); exit(2);
    }
}

static int64_t H_cvec_hi(int64_t alo, int64_t slo, int64_t shi,
                         int64_t c_min, int64_t c_max) {
    if (alo < 0) alo = 0;
    int64_t h_slo_lo = qsqrt_lo(Q - slo);
    int64_t h_slo_hi = qsqrt_hi(Q - slo);
    int64_t r_slo_lo = qsqrt_lo(slo);

    int64_t rad_L_hi = (3 * Q) / 4 - qmul_lo(slo, c_min);
    if (rad_L_hi < 0) rad_L_hi = 0;
    int64_t gL = qdiv_hi(qsqrt_hi(rad_L_hi) - qmul_lo(alo, h_slo_lo), r_slo_lo);

    int64_t denom_crit = 3 * Q - 4 * qmul_hi(shi, c_max);
    if (denom_crit > 0 && (i128)qmul_lo(alo, alo) * denom_crit >= (i128)(Q - slo) * Q) {
        int64_t num1 = qmul_hi(alo, qmul_hi(Q / 2 - slo, h_slo_hi));
        int64_t den1 = qmul_lo(slo, r_slo_lo);
        int64_t term1 = qdiv_hi(num1, den1);

        int64_t fac1 = qdiv_hi(shi - Q / 4, qmul_lo(shi, shi)) - c_min;
        int64_t a2_lo = qmul_lo(alo, alo);
        int64_t rem = shi - a2_lo;
        int64_t term2 = 0;
        if (fac1 > 0 && rem > 0) {
            int64_t fac2 = qdiv_hi(rem, shi);
            term2 = qsqrt_hi(qmul_hi(fac1, fac2));
        }
        int64_t gR = term1 + term2;
        return (gR < gL) ? gR : gL;
    }
    return gL;
}

static int64_t H_lam_hi(int64_t alo, int64_t slo, int64_t shi,
                        int64_t t0, int64_t t1, int lam_num) {
    int k_lam = lam_num * (4 - lam_num);
    int64_t c_min = div_lo((i128)k_lam * (Q - t1), 8);
    int64_t c_max = div_hi((i128)k_lam * (Q - t0), 8);
    return H_cvec_hi(alo, slo, shi, c_min, c_max);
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
                                  int64_t sm, const int64_t C_hi[4], const int64_t D_hi[4]) {
    int64_t R_lo[4], R_hi[4];
    int hi_mask = 0, lo_mask = 0;
    for (int j = 0; j < 4; j++) {
        if (C_hi[j] < -D_hi[j]) return 0;
        int64_t rl = qmul_lo(sm, Ru_lo[j]);
        int64_t rh = qmul_hi(sm, Ru_hi[j]);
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

#define N2_C 8
#define N2_M 4
#define N2_F 2
#define N2_CTOT (6 * N2_C * N2_C)

typedef struct {
    int64_t wm[3], f1[3], f2[3];
    int64_t rad;
    int64_t area_hi;
} S2Cell;

typedef struct {
    S2Cell mid;
    S2Cell fine[N2_F * N2_F];
} S2MidNode;

typedef struct {
    int64_t wm[3];
    int64_t rad;
    S2MidNode m[N2_M * N2_M];
} S2CoarseNode;

static S2CoarseNode g_s2[N2_CTOT];

static void make_s2_cell(S2Cell *out, int face, int64_t p0, int64_t p1, int64_t q0, int64_t q1, int need_frame) {
    Iv ip_v = {p0, p1}, iq_v = {q0, q1};
    Iv p2 = iv_sqr(ip_v), q2 = iv_sqr(iq_v);
    int64_t sd_lo = qsqrt_lo(Q + p2.lo + q2.lo);

    int64_t pm = p0 + (p1 - p0) / 2, qm = q0 + (q1 - q0) / 2;
    int64_t rm[3];
    if (face == 0)      { rm[0] = Q;  rm[1] = pm; rm[2] = qm; }
    else if (face == 1) { rm[0] = -Q; rm[1] = pm; rm[2] = qm; }
    else if (face == 2) { rm[0] = pm; rm[1] = Q;  rm[2] = qm; }
    else if (face == 3) { rm[0] = pm; rm[1] = -Q; rm[2] = qm; }
    else if (face == 4) { rm[0] = pm; rm[1] = qm; rm[2] = Q;  }
    else                { rm[0] = pm; rm[1] = qm; rm[2] = -Q; }

    i128 rn2 = (i128)rm[0]*rm[0] + (i128)rm[1]*rm[1] + (i128)rm[2]*rm[2];
    int64_t rn = (int64_t)isqrt_u128_lo((u128)rn2);
    for (int c = 0; c < 3; c++) out->wm[c] = div_lo((i128)rm[c] * Q, rn);

    int64_t hp = (p1 - pm > pm - p0) ? (p1 - pm) : (pm - p0);
    int64_t hq = (q1 - qm > qm - q0) ? (q1 - qm) : (qm - q0);
    u128 diag2 = (u128)((i128)hp * hp + (i128)hq * hq);
    int64_t diag_hi = (int64_t)isqrt_u128_lo(diag2) + 1;
    int64_t delta_w = qdiv_hi(diag_hi, sd_lo);

    if (!need_frame) { out->rad = delta_w + 32; out->area_hi = 0; return; }

    int kmin = 0;
    int64_t a0 = out->wm[0] < 0 ? -out->wm[0] : out->wm[0];
    int64_t a1 = out->wm[1] < 0 ? -out->wm[1] : out->wm[1];
    int64_t a2 = out->wm[2] < 0 ? -out->wm[2] : out->wm[2];
    if (a1 < a0) { kmin = 1; a0 = a1; }
    if (a2 < a0) { kmin = 2; }
    int64_t ax[3] = {0, 0, 0}; ax[kmin] = Q;
    int64_t v1[3] = {
        qmul_lo(out->wm[1], ax[2]) - qmul_lo(out->wm[2], ax[1]),
        qmul_lo(out->wm[2], ax[0]) - qmul_lo(out->wm[0], ax[2]),
        qmul_lo(out->wm[0], ax[1]) - qmul_lo(out->wm[1], ax[0])
    };
    i128 n1_2 = (i128)v1[0]*v1[0] + (i128)v1[1]*v1[1] + (i128)v1[2]*v1[2];
    int64_t n1 = (int64_t)isqrt_u128_lo((u128)n1_2);
    for (int c = 0; c < 3; c++) out->f1[c] = div_lo((i128)v1[c] * Q, n1);

    int64_t v2[3] = {
        qmul_lo(out->wm[1], out->f1[2]) - qmul_lo(out->wm[2], out->f1[1]),
        qmul_lo(out->wm[2], out->f1[0]) - qmul_lo(out->wm[0], out->f1[2]),
        qmul_lo(out->wm[0], out->f1[1]) - qmul_lo(out->wm[1], out->f1[0])
    };
    i128 n2_2 = (i128)v2[0]*v2[0] + (i128)v2[1]*v2[1] + (i128)v2[2]*v2[2];
    int64_t n2 = (int64_t)isqrt_u128_lo((u128)n2_2);
    for (int c = 0; c < 3; c++) out->f2[c] = div_lo((i128)v2[c] * Q, n2);

    i128 wm_n2 = (i128)out->wm[0]*out->wm[0] + (i128)out->wm[1]*out->wm[1] + (i128)out->wm[2]*out->wm[2];
    i128 f1_n2 = (i128)out->f1[0]*out->f1[0] + (i128)out->f1[1]*out->f1[1] + (i128)out->f1[2]*out->f1[2];
    i128 f2_n2 = (i128)out->f2[0]*out->f2[0] + (i128)out->f2[1]*out->f2[1] + (i128)out->f2[2]*out->f2[2];
    i128 d_wf1 = (i128)out->wm[0]*out->f1[0] + (i128)out->wm[1]*out->f1[1] + (i128)out->wm[2]*out->f1[2];
    i128 d_wf2 = (i128)out->wm[0]*out->f2[0] + (i128)out->wm[1]*out->f2[1] + (i128)out->wm[2]*out->f2[2];
    i128 d_f12 = (i128)out->f1[0]*out->f2[0] + (i128)out->f1[1]*out->f2[1] + (i128)out->f1[2]*out->f2[2];
    i128 Q2 = (i128)Q * Q;
    i128 tol_n = (i128)16 * Q;
    if (wm_n2 < Q2 - tol_n || wm_n2 > Q2 + tol_n ||
        f1_n2 < Q2 - tol_n || f1_n2 > Q2 + tol_n ||
        f2_n2 < Q2 - tol_n || f2_n2 > Q2 + tol_n ||
        d_wf1 < -tol_n || d_wf1 > tol_n ||
        d_wf2 < -tol_n || d_wf2 > tol_n ||
        d_f12 < -tol_n || d_f12 > tol_n) {
        fprintf(stderr, "FATAL: S2 frame orthogonality check failed\n"); exit(2);
    }
    out->rad = delta_w + 64;

    Iv f11 = solid_angle_F(p1, q1);
    Iv f01 = solid_angle_F(p0, q1);
    Iv f10 = solid_angle_F(p1, q0);
    Iv f00 = solid_angle_F(p0, q0);
    int64_t om_hi = f11.hi - f01.lo - f10.lo + f00.hi;
    if (om_hi < 0) { fprintf(stderr, "FATAL: negative solid angle\n"); exit(2); }
    out->area_hi = qdiv_hi(om_hi, 4 * PI_LO);
}

static void init_s2_hierarchy(void) {
    int cidx = 0;
    i128 mid_sum = 0, fine_sum = 0;
    for (int f = 0; f < 6; f++) {
        for (int cp = 0; cp < N2_C; cp++) {
            int64_t cp0 = -Q + div_lo((i128)2 * Q * cp, N2_C);
            int64_t cp1 = -Q + div_hi((i128)2 * Q * (cp + 1), N2_C);
            if (cp == N2_C - 1) cp1 = Q;
            for (int cq = 0; cq < N2_C; cq++) {
                int64_t cq0 = -Q + div_lo((i128)2 * Q * cq, N2_C);
                int64_t cq1 = -Q + div_hi((i128)2 * Q * (cq + 1), N2_C);
                if (cq == N2_C - 1) cq1 = Q;
                S2CoarseNode *cc = &g_s2[cidx++];
                S2Cell tmp;
                make_s2_cell(&tmp, f, cp0, cp1, cq0, cq1, 0);
                for (int c = 0; c < 3; c++) cc->wm[c] = tmp.wm[c];
                cc->rad = tmp.rad;
                int midx = 0;
                for (int mp = 0; mp < N2_M; mp++) {
                    int64_t mp0 = cp0 + div_lo((i128)(cp1 - cp0) * mp, N2_M);
                    int64_t mp1 = cp0 + div_hi((i128)(cp1 - cp0) * (mp + 1), N2_M);
                    if (mp == N2_M - 1) mp1 = cp1;
                    for (int mq = 0; mq < N2_M; mq++) {
                        int64_t mq0 = cq0 + div_lo((i128)(cq1 - cq0) * mq, N2_M);
                        int64_t mq1 = cq0 + div_hi((i128)(cq1 - cq0) * (mq + 1), N2_M);
                        if (mq == N2_M - 1) mq1 = cq1;
                        S2MidNode *mn = &cc->m[midx++];
                        make_s2_cell(&mn->mid, f, mp0, mp1, mq0, mq1, 1);
                        mid_sum += mn->mid.area_hi;
                        int fidx = 0;
                        for (int fp = 0; fp < N2_F; fp++) {
                            int64_t fp0 = mp0 + div_lo((i128)(mp1 - mp0) * fp, N2_F);
                            int64_t fp1 = mp0 + div_hi((i128)(mp1 - mp0) * (fp + 1), N2_F);
                            if (fp == N2_F - 1) fp1 = mp1;
                            for (int fq = 0; fq < N2_F; fq++) {
                                int64_t fq0 = mq0 + div_lo((i128)(mq1 - mq0) * fq, N2_F);
                                int64_t fq1 = mq0 + div_hi((i128)(mq1 - mq0) * (fq + 1), N2_F);
                                if (fq == N2_F - 1) fq1 = mq1;
                                make_s2_cell(&mn->fine[fidx], f, fp0, fp1, fq0, fq1, 1);
                                fine_sum += mn->fine[fidx].area_hi;
                                fidx++;
                            }
                        }
                    }
                }
            }
        }
    }
    if (mid_sum < Q || mid_sum > Q + Q / 500 || fine_sum < Q || fine_sum > Q + Q / 500) {
        fprintf(stderr, "FATAL: S^2 hierarchy area conservation check failed\n"); exit(2);
    }
}

static inline void quat_apply(const int64_t am[4], const int64_t v[3], int64_t out[4]) {
    out[0] = div_lo(-(i128)am[1]*v[0] - (i128)am[2]*v[1] - (i128)am[3]*v[2], Q);
    out[1] = div_lo( (i128)am[0]*v[0] + (i128)am[3]*v[1] - (i128)am[2]*v[2], Q);
    out[2] = div_lo(-(i128)am[3]*v[0] + (i128)am[0]*v[1] + (i128)am[1]*v[2], Q);
    out[3] = div_lo( (i128)am[2]*v[0] - (i128)am[1]*v[1] + (i128)am[0]*v[2], Q);
}

#define MAX_TAU   4
#define MAX_BANDS 44

typedef struct {
    int64_t t0, t1;
    int64_t tm, sm, tau_err;
    int64_t Rt_hi[4];
    int64_t R_ant_hi;
    int64_t c_ant_min, c_ant_max;
} TauSlice;

typedef struct {
    int s0_num, s0_den;
    int s1_num, s1_den;
    int regime_c;       /* 1 if required to pass U_2ct < Vlb4 */
    int use_fine_s2;
    int nt;
    int64_t slo, shi;
    int64_t rho_p;
    TauSlice ts[MAX_TAU];
    int64_t vlb4_lo;
    int64_t cslab_lo;
} BandInfo;

static BandInfo g_bands[MAX_BANDS];
static int g_nbands = 0;

typedef struct {
    int64_t z2_0, z3_0, z4_0, h;
    int mult;
    int64_t D_lo, D_hi;
} LeafCube;

#define MAX_LEAVES 32768
static LeafCube g_leaves[MAX_LEAVES];
static int g_nleaves = 0;
static u128 g_vol_excl_global = 0;

static void collect_leaves(int64_t s_max, int64_t z2_0, int64_t z3_0, int64_t z4_0,
                           int64_t h, int level, int target_level, int mult) {
    int64_t z2_1 = z2_0 + h, z3_1 = z3_0 + h, z4_1 = z4_0 + h;
    u128 vol_tot = (u128)h * (u128)h * (u128)h * (u128)mult;

    int64_t D_lo = Q + qmul_lo(z2_0, z2_0) + qmul_lo(z3_0, z3_0) + qmul_lo(z4_0, z4_0);
    int64_t D_hi = Q + qmul_hi(z2_1, z2_1) + qmul_hi(z3_1, z3_1) + qmul_hi(z4_1, z4_1);
    if ((i128)s_max * D_hi < (i128)Q * Q) {
        g_vol_excl_global += vol_tot;
        return;
    }
    if (level < target_level) {
        int64_t hh = h / 2;
        if (mult == 6) {
            for (int b2 = 0; b2 < 2; b2++)
                for (int b3 = 0; b3 < 2; b3++)
                    for (int b4 = 0; b4 < 2; b4++)
                        collect_leaves(s_max, z2_0 + b2*hh, z3_0 + b3*hh, z4_0 + b4*hh, hh, level + 1, target_level, 6);
        } else if (z2_0 == z3_0 && z3_0 == z4_0) {
            collect_leaves(s_max, z2_0,      z3_0,      z4_0,      hh, level + 1, target_level, 1);
            collect_leaves(s_max, z2_0 + hh, z3_0,      z4_0,      hh, level + 1, target_level, 3);
            collect_leaves(s_max, z2_0 + hh, z3_0 + hh, z4_0,      hh, level + 1, target_level, 3);
            collect_leaves(s_max, z2_0 + hh, z3_0 + hh, z4_0 + hh, hh, level + 1, target_level, 1);
        } else if (z2_0 == z3_0) {
            for (int b4 = 0; b4 < 2; b4++) {
                collect_leaves(s_max, z2_0,      z3_0,      z4_0 + b4*hh, hh, level + 1, target_level, 3);
                collect_leaves(s_max, z2_0 + hh, z3_0,      z4_0 + b4*hh, hh, level + 1, target_level, 6);
                collect_leaves(s_max, z2_0 + hh, z3_0 + hh, z4_0 + b4*hh, hh, level + 1, target_level, 3);
            }
        } else {
            for (int b2 = 0; b2 < 2; b2++) {
                collect_leaves(s_max, z2_0 + b2*hh, z3_0,      z4_0,      hh, level + 1, target_level, 3);
                collect_leaves(s_max, z2_0 + b2*hh, z3_0 + hh, z4_0,      hh, level + 1, target_level, 6);
                collect_leaves(s_max, z2_0 + b2*hh, z3_0 + hh, z4_0 + hh, hh, level + 1, target_level, 3);
            }
        }
        return;
    }
    if (g_nleaves >= MAX_LEAVES) { fprintf(stderr, "FATAL: MAX_LEAVES overflow\n"); exit(2); }
    g_leaves[g_nleaves++] = (LeafCube){z2_0, z3_0, z4_0, h, mult, D_lo, D_hi};
}

/* Returns upper bound on leaf Haar measure scaled by 2^46 (single ceiling division!) */
static u128 cube_haar_measure_46(int64_t shi, const LeafCube *lc, u128 *v_excl, u128 *v_eval) {
    int64_t sh = lc->h / 4;
    u128 sub_vol_one = (u128)sh * (u128)sh * (u128)sh;
    u128 sub_vol_tot = sub_vol_one * (u128)lc->mult;
    if ((sub_vol_one & ((u128)Q - 1)) != 0) { fprintf(stderr, "FATAL: sub_vol_one\n"); exit(2); }
    u128 sub_vol_dQ = sub_vol_one >> SHIFT;
    int64_t D_min_cap = qdiv_lo(Q, shi);

    u128 sum_num = 0; /* exact numerator over Q^3 = 2^90 */
    for (int i2 = 0; i2 < 4; i2++) {
        int64_t a2 = lc->z2_0 + i2 * sh, b2 = a2 + sh;
        int64_t a2_2 = qmul_lo(a2, a2), b2_2 = qmul_hi(b2, b2);
        for (int i3 = 0; i3 < 4; i3++) {
            int64_t a3 = lc->z3_0 + i3 * sh, b3 = a3 + sh;
            int64_t a3_2 = qmul_lo(a3, a3), b3_2 = qmul_hi(b3, b3);
            for (int i4 = 0; i4 < 4; i4++) {
                int64_t a4 = lc->z4_0 + i4 * sh, b4 = a4 + sh;
                int64_t D_hi = Q + b2_2 + b3_2 + qmul_hi(b4, b4);
                if ((i128)shi * D_hi < (i128)Q * Q) {
                    *v_excl += sub_vol_tot;
                    continue;
                }
                *v_eval += sub_vol_tot;
                int64_t D_lo = Q + a2_2 + a3_2 + qmul_lo(a4, a4);
                int64_t D_eff = (D_min_cap > D_lo) ? D_min_cap : D_lo;
                if (D_eff > D_hi) D_eff = D_hi;
                int64_t D2_lo = qmul_lo(D_eff, D_eff);
                int64_t J_hi = qdiv_hi((int64_t)(32 * lc->mult) * Q, qmul_lo(PI2_LO, D2_lo));
                sum_num += sub_vol_dQ * (u128)J_hi;
            }
        }
    }
    if (sum_num == 0) return 0;
    return (sum_num + (((u128)1 << 44) - 1)) >> 44;
}

typedef struct {
    u128 vol_excl[MAX_BANDS];
    u128 vol_eval[MAX_BANDS];
    u128 cap_46[MAX_BANDS];
    u128 integral_num[MAX_BANDS][MAX_TAU]; /* scaled by 2^46 * Q = 2^76 */
    long long n_eval[MAX_BANDS];
} ThreadAcc;

typedef struct {
    int next_leaf;
    pthread_mutex_t mu;
    ThreadAcc acc[4];
} SharedWork;

static void eval_cell_all_bands(const S2Cell *fc, const int64_t am[4], int64_t da,
                                const int64_t row_norm_hi[4],
                                const int64_t G1_max[4],
                                const int act_idx[MAX_BANDS], int nact,
                                const int64_t G1_b[MAX_BANDS][4],
                                const int64_t H_tbl_b[MAX_BANDS][MAX_TAU][4][4],
                                const int64_t H_ant_b[MAX_BANDS][MAX_TAU][4],
                                const int ti_masks[MAX_BANDS],
                                int64_t out_q[MAX_BANDS][MAX_TAU]) {
    for (int ai = 0; ai < nact; ai++) {
        int bi = act_idx[ai];
        for (int ti = 0; ti < g_bands[bi].nt; ti++) out_q[ai][ti] = 0;
    }
    int64_t g1m[4];
    quat_apply(am, fc->wm, g1m);
    int64_t base_err[4];
    for (int j = 0; j < 4; j++) {
        base_err[j] = da + qmul_hi(row_norm_hi[j], fc->rad);
        if (g1m[j] - (base_err[j] + 32) > G1_max[j]) return;
    }

    int any_band = 0;
    int band_ok[MAX_BANDS];
    for (int ai = 0; ai < nact; ai++) {
        if (ti_masks[ai] == 0) { band_ok[ai] = 0; continue; }
        int ok = 1;
        for (int j = 0; j < 4; j++) {
            if (g1m[j] - (base_err[j] + 32) > G1_b[ai][j]) { ok = 0; break; }
        }
        band_ok[ai] = ok;
        if (ok) any_band = 1;
    }
    if (!any_band) return;

    int64_t u1[4], u2[4], Ru_lo[4], Ru_hi[4];
    quat_apply(am, fc->f1, u1);
    quat_apply(am, fc->f2, u2);
    for (int j = 0; j < 4; j++) {
        u128 r2 = (u128)((i128)u1[j] * u1[j] + (i128)u2[j] * u2[j]);
        int64_t rl = (int64_t)isqrt_u128_lo(r2);
        Ru_lo[j] = rl;
        Ru_hi[j] = ((u128)rl * rl < r2) ? (rl + 1) : rl;
    }
    int has_thc[4] = {0, 0, 0, 0};
    Iv thc_hi_cache[4];

    for (int ai = 0; ai < nact; ai++) {
        if (!band_ok[ai]) continue;
        int bi = act_idx[ai];
        const BandInfo *B = &g_bands[bi];
        int mask = ti_masks[ai];
        for (int ti = 0; ti < B->nt; ti++) {
            if (!(mask & (1 << ti))) continue;
            const TauSlice *ts = &B->ts[ti];
            int64_t C_hi[4], D_hi[4];
            for (int j = 0; j < 4; j++) {
                int64_t tau_pad = qmul_hi(row_norm_hi[j], ts->tau_err);
                int64_t best_C = G1_b[ai][j] - qmul_lo(ts->tm, g1m[j]) + base_err[j] + tau_pad + 128;
                for (int ln = 1; ln <= 3; ln++) {
                    int64_t coeff_g1 = ((int64_t)ln * Q + (int64_t)(4 - ln) * ts->tm) / 4;
                    int64_t num = H_tbl_b[ai][ti][ln][j] - qmul_lo(coeff_g1, g1m[j])
                                  + qmul_hi(ts->Rt_hi[ln], base_err[j]) + 128;
                    int64_t cand = div_hi((i128)num * 4, 4 - ln) + tau_pad;
                    if (cand < best_C) best_C = cand;
                }
                C_hi[j] = best_C;

                if (B->rho_p > 0) {
                    int64_t c_g1 = (g1m[j] >= 0) ? qmul_hi(B->rho_p, Q + ts->tm)
                                                 : qmul_lo(B->rho_p, Q + ts->tm);
                    int64_t num_d = H_ant_b[ai][ti][j] + qmul_hi(c_g1, g1m[j])
                                    + qmul_hi(ts->R_ant_hi, base_err[j]) + 128;
                    D_hi[j] = qdiv_hi(num_d, B->rho_p) + tau_pad;
                } else {
                    D_hi[j] = 4 * Q;
                }
            }
            out_q[ai][ti] = intersect_4_cached(u1, u2, Ru_lo, Ru_hi, has_thc, thc_hi_cache,
                                               ts->sm, C_hi, D_hi);
        }
    }
}

static void process_leaf(const LeafCube *lc, ThreadAcc *acc) {
    u128 vol_tot = (u128)lc->h * (u128)lc->h * (u128)lc->h * (u128)lc->mult;

    int act_idx[MAX_BANDS];
    u128 meas_46[MAX_BANDS];
    int nact = 0;

    for (int bi = 0; bi < g_nbands; bi++) {
        if ((i128)g_bands[bi].shi * lc->D_hi < (i128)Q * Q) {
            acc->vol_excl[bi] += vol_tot;
            continue;
        }
        u128 mh = cube_haar_measure_46(g_bands[bi].shi, lc, &acc->vol_excl[bi], &acc->vol_eval[bi]);
        if (mh == 0) continue;
        acc->cap_46[bi] += mh;
        acc->n_eval[bi]++;
        act_idx[nact] = bi;
        meas_46[nact] = mh;
        nact++;
    }
    if (nact == 0) return;

    int64_t z2_0 = lc->z2_0, z3_0 = lc->z3_0, z4_0 = lc->z4_0, h = lc->h;
    int64_t z2_1 = z2_0 + h, z3_1 = z3_0 + h, z4_1 = z4_0 + h;
    int64_t z2_0_2 = qmul_hi(z2_0, z2_0), z2_1_2 = qmul_hi(z2_1, z2_1);
    int64_t z3_0_2 = qmul_hi(z3_0, z3_0), z3_1_2 = qmul_hi(z3_1, z3_1);
    int64_t z4_0_2 = qmul_hi(z4_0, z4_0), z4_1_2 = qmul_hi(z4_1, z4_1);
    int64_t a_lo[4];
    a_lo[0] = qdiv_lo(Q,    qsqrt_hi(Q + z2_1_2 + z3_1_2 + z4_1_2));
    a_lo[1] = qdiv_lo(z2_0, qsqrt_hi(Q + z2_0_2 + z3_1_2 + z4_1_2));
    a_lo[2] = qdiv_lo(z3_0, qsqrt_hi(Q + z2_1_2 + z3_0_2 + z4_1_2));
    a_lo[3] = qdiv_lo(z4_0, qsqrt_hi(Q + z2_1_2 + z3_1_2 + z4_0_2));

    int64_t G1_b[MAX_BANDS][4];
    int64_t H_tbl_b[MAX_BANDS][MAX_TAU][4][4];
    int64_t H_ant_b[MAX_BANDS][MAX_TAU][4];
    int64_t G1_max[4] = {-4 * Q, -4 * Q, -4 * Q, -4 * Q};
    int full_masks[MAX_BANDS];

    for (int ai = 0; ai < nact; ai++) {
        int bi = act_idx[ai];
        const BandInfo *B = &g_bands[bi];
        full_masks[ai] = (1 << B->nt) - 1;
        for (int j = 0; j < 4; j++) {
            int64_t g1 = H_lam_hi(a_lo[j], B->slo, B->shi, -Q, -Q/3, 0);
            G1_b[ai][j] = g1;
            if (g1 > G1_max[j]) G1_max[j] = g1;
        }
        for (int ti = 0; ti < B->nt; ti++) {
            for (int j = 0; j < 4; j++) {
                H_tbl_b[ai][ti][0][j] = G1_b[ai][j];
                for (int ln = 1; ln <= 3; ln++) {
                    H_tbl_b[ai][ti][ln][j] = H_lam_hi(a_lo[j], B->slo, B->shi,
                                                      B->ts[ti].t0, B->ts[ti].t1, ln);
                }
                if (B->rho_p > 0) {
                    H_ant_b[ai][ti][j] = H_cvec_hi(a_lo[j], B->slo, B->shi,
                                                   B->ts[ti].c_ant_min, B->ts[ti].c_ant_max);
                } else {
                    H_ant_b[ai][ti][j] = 4 * Q;
                }
            }
        }
    }

    int64_t zm[4] = {Q, z2_0 + h/2, z3_0 + h/2, z4_0 + h/2};
    i128 zn2 = (i128)zm[0]*zm[0] + (i128)zm[1]*zm[1] + (i128)zm[2]*zm[2] + (i128)zm[3]*zm[3];
    int64_t zn = (int64_t)isqrt_u128_lo((u128)zn2);
    int64_t am[4];
    for (int j = 0; j < 4; j++) am[j] = div_lo((i128)zm[j] * Q, zn);

    int64_t da = qdiv_hi(qmul_hi(SQRT3_HI, h / 2), qsqrt_lo(lc->D_lo)) + 16;
    int64_t row_norm_hi[4];
    for (int j = 0; j < 4; j++) {
        i128 rn_j2 = 0;
        for (int k = 0; k < 4; k++) if (k != j) rn_j2 += (i128)am[k] * am[k];
        row_norm_hi[j] = (int64_t)isqrt_u128_lo((u128)rn_j2) + 8;
    }

    i128 tot_num[MAX_BANDS][MAX_TAU];
    for (int ai = 0; ai < nact; ai++) {
        int bi = act_idx[ai];
        for (int ti = 0; ti < g_bands[bi].nt; ti++) tot_num[ai][ti] = 0;
    }

    for (int ci = 0; ci < N2_CTOT; ci++) {
        const S2CoarseNode *cc = &g_s2[ci];
        int64_t g1c[4];
        quat_apply(am, cc->wm, g1c);
        int skip_c = 0;
        for (int j = 0; j < 4; j++) {
            int64_t pc = da + qmul_hi(row_norm_hi[j], cc->rad) + 32;
            if (g1c[j] - pc > G1_max[j]) { skip_c = 1; break; }
        }
        if (skip_c) continue;

        for (int mi = 0; mi < N2_M * N2_M; mi++) {
            const S2MidNode *mn = &cc->m[mi];
            int64_t mid_q[MAX_BANDS][MAX_TAU];
            eval_cell_all_bands(&mn->mid, am, da, row_norm_hi, G1_max,
                                act_idx, nact, G1_b, H_tbl_b, H_ant_b, full_masks, mid_q);

            int sub_masks[MAX_BANDS];
            int any_fine = 0;
            for (int ai = 0; ai < nact; ai++) {
                int bi = act_idx[ai];
                sub_masks[ai] = 0;
                if (!g_bands[bi].use_fine_s2) {
                    for (int ti = 0; ti < g_bands[bi].nt; ti++) {
                        if (mid_q[ai][ti] > 0) tot_num[ai][ti] += (i128)mn->mid.area_hi * mid_q[ai][ti];
                    }
                } else {
                    for (int ti = 0; ti < g_bands[bi].nt; ti++) {
                        if (mid_q[ai][ti] > 0) { sub_masks[ai] |= (1 << ti); any_fine = 1; }
                    }
                }
            }
            if (!any_fine) continue;

            i128 sub_acc[MAX_BANDS][MAX_TAU];
            for (int ai = 0; ai < nact; ai++) {
                if (sub_masks[ai] == 0) continue;
                int bi = act_idx[ai];
                for (int ti = 0; ti < g_bands[bi].nt; ti++) sub_acc[ai][ti] = 0;
            }
            for (int fi = 0; fi < N2_F * N2_F; fi++) {
                int64_t fq[MAX_BANDS][MAX_TAU];
                eval_cell_all_bands(&mn->fine[fi], am, da, row_norm_hi, G1_max,
                                    act_idx, nact, G1_b, H_tbl_b, H_ant_b, sub_masks, fq);
                for (int ai = 0; ai < nact; ai++) {
                    if (sub_masks[ai] == 0) continue;
                    int bi = act_idx[ai];
                    for (int ti = 0; ti < g_bands[bi].nt; ti++) {
                        if (fq[ai][ti] > 0) sub_acc[ai][ti] += (i128)mn->fine[fi].area_hi * fq[ai][ti];
                    }
                }
            }
            for (int ai = 0; ai < nact; ai++) {
                if (sub_masks[ai] == 0) continue;
                int bi = act_idx[ai];
                for (int ti = 0; ti < g_bands[bi].nt; ti++) {
                    if (!(sub_masks[ai] & (1 << ti))) continue;
                    i128 mid_c = (i128)mn->mid.area_hi * mid_q[ai][ti];
                    tot_num[ai][ti] += (sub_acc[ai][ti] < mid_c) ? sub_acc[ai][ti] : mid_c;
                }
            }
        }
    }

    for (int ai = 0; ai < nact; ai++) {
        int bi = act_idx[ai];
        for (int ti = 0; ti < g_bands[bi].nt; ti++) {
            i128 t_hi = div_hi(tot_num[ai][ti], Q);
            int64_t cond = (t_hi > Q) ? Q : (int64_t)t_hi;
            if (cond > 0) acc->integral_num[bi][ti] += meas_46[ai] * (u128)cond;
        }
    }
}

typedef struct {
    SharedWork *sw;
    int tid;
} WorkerArg;

static int g_prog_step = 1000;

static void *worker(void *arg) {
    WorkerArg *wa = (WorkerArg *)arg;
    SharedWork *sw = wa->sw;
    ThreadAcc *acc = &sw->acc[wa->tid];
    for (;;) {
        pthread_mutex_lock(&sw->mu);
        int start = sw->next_leaf;
        int end = start + 16;
        if (end > g_nleaves) end = g_nleaves;
        sw->next_leaf = end;
        if (start < g_nleaves && (end / g_prog_step) > (start / g_prog_step)) {
            fprintf(stderr, "[certify_sep2] progress: %d / %d leaves\n", end, g_nleaves);
        }
        pthread_mutex_unlock(&sw->mu);
        if (start >= g_nleaves) break;
        for (int i = start; i < end; i++) process_leaf(&g_leaves[i], acc);
    }
    return NULL;
}

static void add_band(int s0_num, int s0_den, int s1_num, int s1_den, int regime_c, int nt, int use_fine) {
    if (g_nbands >= MAX_BANDS) { fprintf(stderr, "FATAL: MAX_BANDS overflow\n"); exit(2); }
    BandInfo *B = &g_bands[g_nbands++];
    memset(B, 0, sizeof(*B));
    B->s0_num = s0_num; B->s0_den = s0_den;
    B->s1_num = s1_num; B->s1_den = s1_den;
    B->regime_c = regime_c;
    B->use_fine_s2 = use_fine;
    B->slo = div_lo((i128)s0_num * Q, s0_den);
    B->shi = div_hi((i128)s1_num * Q, s1_den);

    int64_t tau_min = Q - qdiv_hi(Q, 2 * B->slo);
    int64_t tau_max = div_hi(-(i128)Q, 3);
    if (tau_min > tau_max) tau_min = tau_max;
    B->nt = (tau_min == tau_max) ? 1 : nt;

    B->rho_p = 0;
    if (6 * B->slo > 2 * Q + Q / 200) {
        int64_t r0 = qdiv_lo(6 * B->slo - 2 * Q, 5 * Q - 12 * B->slo);
        if (r0 > Q / 50) B->rho_p = r0;
    }

    for (int ti = 0; ti < B->nt; ti++) {
        int64_t t0 = tau_min + div_lo((i128)(tau_max - tau_min) * ti, B->nt);
        int64_t t1 = tau_min + div_hi((i128)(tau_max - tau_min) * (ti + 1), B->nt);
        if (t1 > tau_max) t1 = tau_max;
        int64_t tm = t0 + (t1 - t0) / 2;
        int64_t dt = (t1 - tm > tm - t0) ? (t1 - tm) : (tm - t0);
        Iv t2 = iv_sqr((Iv){t0, t1});
        int64_t s_lo = qsqrt_lo(Q - t2.hi);
        int64_t s_hi = qsqrt_hi(Q - t2.lo);
        int64_t sm = s_lo + (s_hi - s_lo) / 2;
        int64_t ds = (s_hi - sm > sm - s_lo) ? (s_hi - sm) : (sm - s_lo);
        B->ts[ti].t0 = t0; B->ts[ti].t1 = t1;
        B->ts[ti].tm = tm; B->ts[ti].sm = sm;
        B->ts[ti].tau_err = dt + ds + 8;
        B->ts[ti].Rt_hi[0] = Q;
        for (int ln = 1; ln <= 3; ln++) {
            int k_lam = ln * (4 - ln);
            int64_t rt2_hi = Q - div_lo((i128)k_lam * (Q - t1), 8);
            B->ts[ti].Rt_hi[ln] = qsqrt_hi(rt2_hi) + 4;
        }
        if (B->rho_p > 0) {
            int64_t r2_lo = 2 * qmul_lo(qmul_lo(B->rho_p, B->rho_p), Q + t0);
            int64_t r2_hi = 2 * qmul_hi(qmul_hi(B->rho_p, B->rho_p), Q + t1);
            B->ts[ti].R_ant_hi  = qsqrt_hi(r2_hi) + 4;
            B->ts[ti].c_ant_min = Q - r2_hi;
            B->ts[ti].c_ant_max = Q - r2_lo;
        }
    }
    B->vlb4_lo  = vlb_4cont_lo(B->slo, B->shi);
    B->cslab_lo = coeff_slab_lo(B->slo);
}

static int run_pass(int target_level, int prog_step, const char *label) {
    int64_t s_max = 0;
    for (int i = 0; i < g_nbands; i++) {
        if (g_bands[i].shi > s_max) s_max = g_bands[i].shi;
    }
    g_nleaves = 0;
    g_vol_excl_global = 0;
    g_prog_step = prog_step;
    collect_leaves(s_max, 0, 0, 0, Q, 0, target_level, 1);

    u128 root_vol = (u128)Q * (u128)Q * (u128)Q;
    u128 leaf_vol = 0;
    for (int i = 0; i < g_nleaves; i++) {
        leaf_vol += (u128)g_leaves[i].h * (u128)g_leaves[i].h * (u128)g_leaves[i].h * (u128)g_leaves[i].mult;
    }
    if (g_vol_excl_global + leaf_vol != root_vol) {
        fprintf(stderr, "FATAL: global leaf volume conservation failed in %s\n", label); exit(2);
    }

    static SharedWork sw;
    memset(&sw, 0, sizeof(sw));
    pthread_mutex_init(&sw.mu, NULL);
    pthread_t th[4];
    WorkerArg wa[4];
    for (int t = 0; t < 4; t++) {
        wa[t] = (WorkerArg){&sw, t};
        pthread_create(&th[t], NULL, worker, &wa[t]);
    }
    for (int t = 0; t < 4; t++) pthread_join(th[t], NULL);

    printf("\n--- %s (level-%d S^3: %d leaves | 3-level S^2 8->32->64 | Exact 8-arc S^1) ---\n",
           label, target_level, g_nleaves);
    printf("Band [s0, s1]           | Cap(1e-6) | U_2ct(1e-6) | Vlb4(1e-6) | c_slab(1e-6) | W_*(1e-4) | leaves | status\n");
    printf("-------------------------------------------------------------------------------------------------------------\n");

    int pass_ok = 1;
    for (int bi = 0; bi < g_nbands; bi++) {
        u128 vex = g_vol_excl_global, vev = 0;
        u128 cap_46 = 0;
        u128 ig_num[MAX_TAU] = {0, 0, 0, 0};
        long long nev = 0;
        for (int t = 0; t < 4; t++) {
            vex += sw.acc[t].vol_excl[bi];
            vev += sw.acc[t].vol_eval[bi];
            cap_46 += sw.acc[t].cap_46[bi];
            nev += sw.acc[t].n_eval[bi];
            for (int ti = 0; ti < g_bands[bi].nt; ti++) ig_num[ti] += sw.acc[t].integral_num[bi][ti];
        }
        if (vex + vev != root_vol) {
            fprintf(stderr, "FATAL: exact u128 volume conservation failed on band %d in %s!\n", bi, label);
            exit(2);
        }
        i128 cap = (cap_46 == 0) ? 0 : (i128)((cap_46 + (((u128)1 << 16) - 1)) >> 16);
        int64_t worst_p = 0;
        for (int ti = 0; ti < g_bands[bi].nt; ti++) {
            int64_t val = (ig_num[ti] == 0) ? 0 : (int64_t)((ig_num[ti] + (((u128)1 << 46) - 1)) >> 46);
            if (val > worst_p) worst_p = val;
        }
        int64_t wstar_hi = qdiv_hi(worst_p, g_bands[bi].cslab_lo);
        int64_t cap_e6 = div_hi(cap * 1000000LL, Q);
        int64_t u_e6   = div_hi((i128)worst_p * 1000000LL, Q);
        int64_t v_e6   = div_lo((i128)g_bands[bi].vlb4_lo * 1000000LL, Q);
        int64_t c_e6   = div_lo((i128)g_bands[bi].cslab_lo * 1000000LL, Q);
        int64_t w_e4   = div_hi((i128)wstar_hi * 10000LL, Q);

        int pass_c = (worst_p < g_bands[bi].vlb4_lo);
        const char *tag;
        if (g_bands[bi].regime_c) {
            tag = pass_c ? "REGIME_C_PASS" : "REGIME_C_FAIL";
            if (!pass_c) pass_ok = 0;
        } else {
            tag = pass_c ? "REGIME_B(C_PASS)" : "REGIME_B_CERT";
        }
        char bstr[32];
        snprintf(bstr, sizeof(bstr), "[%d/%d,%d/%d]",
                 g_bands[bi].s0_num, g_bands[bi].s0_den, g_bands[bi].s1_num, g_bands[bi].s1_den);
        printf("%-23s | %9lld | %11lld | %10lld | %12lld | %9lld | %6lld | %s\n",
               bstr, (long long)cap_e6, (long long)u_e6, (long long)v_e6,
               (long long)c_e6, (long long)w_e4, nev, tag);
    }
    printf("Exact u128 volume conservation (%s): PASS on ALL %d bands (sum == Q^3)\n", label, g_nbands);
    return pass_ok;
}

static void check_contiguous(int first_idx, int last_idx) {
    for (int i = first_idx; i < last_idx; i++) {
        if ((i128)g_bands[i].s1_num * g_bands[i+1].s0_den != (i128)g_bands[i+1].s0_num * g_bands[i].s1_den) {
            fprintf(stderr, "FATAL: band tiling gap at index %d\n", i); exit(2);
        }
    }
}

int main(void) {
    verify_constants();
    init_s2_hierarchy();

    printf("=== ZERO-FLOAT C99 CERTIFIER: certify_sep2 (2-pass: Level-6 + Level-7 bridge) ===\n");
    printf("Scale Q = 2^30 | 4-lambda + barycentric antipode | Exact u128 volume conservation\n");

    int all_ok = 1;
    /* PASS_SETUP_START */
    /* Pass 1 (Level-6): Regime B [265/1000, 335/1000] (11 bands) + Regime C [344/1000, 375/1000] (21 bands) */
    g_nbands = 0;
    add_band(265, 1000, 275, 1000, 0, 2, 0);
    add_band(275, 1000, 285, 1000, 0, 2, 0);
    add_band(285, 1000, 295, 1000, 0, 2, 0);
    add_band(295, 1000, 305, 1000, 0, 2, 0);
    add_band(305, 1000, 315, 1000, 0, 2, 0);
    add_band(315, 1000, 322, 1000, 0, 2, 0);
    add_band(322, 1000, 328, 1000, 0, 2, 0);
    add_band(328, 1000, 332, 1000, 0, 2, 0);
    add_band(332, 1000,   1,    3, 0, 2, 0);
    add_band(  1,    3, 3334,10000,0, 2, 0);
    add_band(3334,10000,335, 1000, 0, 2, 0);
    check_contiguous(0, 10);

    int rc_edges[] = {
        344, 345, 346, 347, 348, 350, 352,
        354, 356, 358, 360, 362, 364, 366,
        367, 368, 369, 370, 371, 372, 373, 375
    };
    int nrc = (int)(sizeof(rc_edges)/sizeof(rc_edges[0])) - 1;
    int rc_start = g_nbands;
    for (int i = 0; i < nrc; i++) {
        int s0 = rc_edges[i], s1 = rc_edges[i + 1];
        int nt = (s0 >= 366) ? 2 : 3;
        add_band(s0, 1000, s1, 1000, 1, nt, 1);
    }
    check_contiguous(rc_start, g_nbands - 1);
    if (!run_pass(6, 1000, "Pass 1 [265/1000,335/1000] U [344/1000,375/1000]")) all_ok = 0;

    /* Pass 2 (Level-7 bridge): Regime B [335/1000, 340/1000] (5 bands) + Regime C [340/1000, 344/1000] (6 bands) */
    g_nbands = 0;
    add_band(335,  1000, 337,  1000, 0, 2, 1);
    add_band(337,  1000, 338,  1000, 0, 2, 1);
    add_band(338,  1000, 339,  1000, 0, 2, 1);
    add_band(3390,10000, 3395,10000, 0, 3, 1);
    add_band(3395,10000, 3400,10000, 0, 3, 1);
    add_band(3400,10000, 3405,10000, 1, 3, 1);
    add_band(3405,10000, 3410,10000, 1, 3, 1);
    add_band(3410,10000, 3415,10000, 1, 3, 1);
    add_band(3415,10000, 3420,10000, 1, 3, 1);
    add_band(3420,10000, 3430,10000, 1, 3, 1);
    add_band(3430,10000, 3440,10000, 1, 3, 1);
    check_contiguous(0, g_nbands - 1);
    if (!run_pass(7, 2000, "Pass 2 [335/1000,344/1000] Level-7 bridge")) all_ok = 0;
    /* PASS_SETUP_END */

    printf("\nExact contiguous coverage [265/1000, 375/1000] (43 bands): Regime B [265/1000, 340/1000] + Regime C [340/1000, 375/1000]\n");
    printf("Exact Regime C verdict ([340/1000, 375/1000]): %s\n",
           all_ok ? "ALL 27 BANDS CERTIFIED (U_2ct < V_lb^(4))" : "FAILED");
    return all_ok ? 0 : 1;
}
