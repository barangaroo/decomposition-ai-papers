/*
 * certify_cw5_x12.c — Pure-integer (zero-float, zero-libm) outward-rounded
 * interval certifier for the 5D constant-width X-ray & illumination theorem:
 *   X(W) <= 12,  I(W) = c(W) <= 24   for all constant-width W in R^5.
 *
 * Configuration L_12 = L_8^(3)(D_7d, z_1 = 19/40) (+) L_4^(2)(regular octagon)
 * inside R^3 x R^2 = R^5:
 *   - L_8^(3) = { p = (0,0,1), v_j = (r_1 cos(2*pi*j/7), r_1 sin(2*pi*j/7), z_1) }
 *     for j = 0..6, with z_1 = 19/40 and r_1 = sqrt(1 - z_1^2) = sqrt(1239)/40.
 *   - L_4^(2) = { w_k = (cos(k*pi/4), sin(k*pi/4)) } for k = 0..3, with exact
 *     antipodal covering cosine c_2 = cos(pi/8), c_2^2 = (2 + sqrt(2))/4.
 *
 * What this program certifies in exact integer / uint128 arithmetic (scale Q = 2^30):
 *   Stage 0 (verify_constants): Self-verifies PI_LO/PI_HI via alternating Machin
 *     series, SQRT2, SQRT5, R1 = sqrt(1239)/40, C2_SQ = (2+sqrt(2))/4, and the
 *     minimal polynomial 8 c^3 - 4 c^2 - 4 c + 1 = 0 for cos(pi/7).
 *   Stage 1 (certify_D7d_and_s0): Partitions the normalized fundamental domain
 *     (alpha, z) in [0, 1]^2 (phi = alpha * pi/7, exact Haar area element d alpha dz)
 *     into N_ALPHA x N_Z cells with exact u128 cell conservation, certifies:
 *       c_1 >= c_1_lb  and  s_0 = 1 / (1/c_1^2 + 1/c_2^2) >= s_0_lb > 3/8,
 *     proving B_0(W) = empty unconditionally, and builds a sound cumulative histogram
 *     upper-bounding F_{S^2}(t) = sigma_tilde_2({u in S^2 : max_{l in L_8} |<u,l>| <= t}).
 *   Stage 2 (certify_cap_vs_simplex): Certifies P_cap(S^4, s_U) < 2 V_CB^(5)(s_L)
 *     (a) ONE-SHOT across the entire single interval [s_0_lb, 2/5], AND
 *     (b) across a contiguous 16-band partition of [s_0_lb, 2/5] with exact u128
 *         conservation of both the s-domain and the a-domain [0, 1].
 *
 * Compile: clang -O3 -Wall -Wextra -Werror certify_cw5_x12.c -o certify_cw5_x12
 * (No -lm; zero floating-point types, constants, or instructions.)
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef unsigned __int128 u128;
typedef __int128 i128;

/* Fixed-point scale Q = 2^30 = 1,073,741,824 */
#define Q_SHIFT 30
#define Q_ONE   (1ULL << Q_SHIFT)
#define Q_MASK  (Q_ONE - 1ULL)

/* Grid parameters */
#define N_ALPHA 2048U
#define N_Z     2048U
#define HIST_BINS 65536U   /* 2^16 bins; Q_ONE / HIST_BINS = 2^14 */
#define BIN_SHIFT 14
#define M_A     8192U      /* uniform partition of a in [0, 1] */

/* Exact rational parameter z_1 = 19/40, r_1^2 = 1 - (19/40)^2 = 1239/1600 */
#define Z1_NUM  19ULL
#define Z1_DEN  40ULL
#define R1_SQ_NUM 1239ULL
#define R1_SQ_DEN 1600ULL

/* Certified constants at scale Q = 2^30 (all self-checked in verify_constants) */
#define PI_LO      3373259426ULL   /* floor(pi * 2^30) */
#define PI_HI      3373259427ULL   /* ceil(pi * 2^30)  */
#define SQRT2_LO   1518500249ULL   /* floor(sqrt(2) * 2^30) */
#define SQRT2_HI   1518500250ULL   /* ceil(sqrt(2) * 2^30)  */
#define SQRT5_LO   2400959708ULL   /* floor(sqrt(5) * 2^30) */
#define SQRT5_HI   2400959709ULL   /* ceil(sqrt(5) * 2^30)  */
#define R1_LO       944877552ULL   /* floor((sqrt(1239)/40) * 2^30) */
#define R1_HI       944877553ULL   /* ceil((sqrt(1239)/40) * 2^30)  */

static void die(const char *msg) {
    fprintf(stderr, "CERTIFIER FAILURE: %s\n", msg);
    exit(1);
}

/* Exact floor(sqrt(x)) for u128 x (with verification). */
static uint64_t isqrt128_lo(u128 x) {
    if (x == 0) return 0;
    /* Find initial bit-length estimate */
    int bits = 0;
    u128 tmp = x;
    while (tmp > 0) {
        bits++;
        tmp >>= 1;
    }
    u128 r = (u128)1 << ((bits + 1) / 2);
    for (;;) {
        u128 next = (r + x / r) >> 1;
        if (next >= r) break;
        r = next;
    }
    while ((r + 1) * (r + 1) <= x) r++;
    while (r * r > x) r--;
    if (r * r > x || (r + 1) * (r + 1) <= x) {
        die("isqrt128_lo internal invariant failed");
    }
    return (uint64_t)r;
}

static uint64_t qmul_lo(uint64_t a, uint64_t b) {
    return (uint64_t)(((u128)a * (u128)b) >> Q_SHIFT);
}

static uint64_t qmul_hi(uint64_t a, uint64_t b) {
    return (uint64_t)((((u128)a * (u128)b) + Q_MASK) >> Q_SHIFT);
}

static uint64_t qdiv_hi(uint64_t a, uint64_t b) {
    if (b == 0) die("qdiv_hi division by zero");
    return (uint64_t)((((u128)a << Q_SHIFT) + (u128)b - 1) / (u128)b);
}

static uint64_t qsqrt_lo(uint64_t a) {
    return isqrt128_lo((u128)a << Q_SHIFT);
}

static uint64_t qsqrt_hi(uint64_t a) {
    uint64_t r = qsqrt_lo(a);
    if ((u128)r * (u128)r < ((u128)a << Q_SHIFT)) r++;
    if ((u128)r * (u128)r < ((u128)a << Q_SHIFT)) die("qsqrt_hi invariant failed");
    return r;
}

static uint64_t rat_lo(uint64_t num, uint64_t den) {
    if (den == 0) die("rat_lo division by zero");
    return (uint64_t)(((u128)num << Q_SHIFT) / (u128)den);
}

static uint64_t rat_hi(uint64_t num, uint64_t den) {
    if (den == 0) die("rat_hi division by zero");
    return (uint64_t)((((u128)num << Q_SHIFT) + (u128)den - 1) / (u128)den);
}

/*
 * Alternating Machin series for pi at high internal scale S = 2^60:
 *   pi = 16 * arctan(1/5) - 4 * arctan(1/239)
 * Since arctan(1/m) = sum_{k=0}^inf (-1)^k / ((2k+1) m^(2k+1)) is strictly
 * alternating with strictly decreasing magnitudes for m >= 5:
 *   - Stopping at even k gives an upper bound;
 *   - Stopping at odd k gives a lower bound.
 */
static void compute_machin_pi_bounds(uint64_t *pi_lo_out, uint64_t *pi_hi_out) {
    /* Internal scale 2^60 */
    const u128 SCALE = (u128)1 << 60;
    u128 p5 = 5;
    u128 a5_lo = 0, a5_hi = 0;
    /* 16 terms: k=0..15 (k=15 is odd -> lower bound; k=14 is even -> upper bound) */
    i128 s5_lo = 0, s5_hi = 0;
    for (int k = 0; k <= 15; k++) {
        u128 denom = (u128)(2 * k + 1) * p5;
        u128 term_lo = SCALE / denom;
        u128 term_hi = (SCALE + denom - 1) / denom;
        if (k % 2 == 0) {
            s5_lo += (i128)term_lo;
            s5_hi += (i128)term_hi;
        } else {
            s5_lo -= (i128)term_hi;
            s5_hi -= (i128)term_lo;
        }
        if (k == 14) a5_hi = (u128)s5_hi;
        if (k == 15) a5_lo = (u128)s5_lo;
        if (k < 15) p5 *= 25;
    }

    u128 p239 = 239;
    u128 a239_lo = 0, a239_hi = 0;
    i128 s239_lo = 0, s239_hi = 0;
    /* 6 terms: k=0..5 (239^11 > 10^26) */
    for (int k = 0; k <= 5; k++) {
        u128 denom = (u128)(2 * k + 1) * p239;
        u128 term_lo = SCALE / denom;
        u128 term_hi = (SCALE + denom - 1) / denom;
        if (k % 2 == 0) {
            s239_lo += (i128)term_lo;
            s239_hi += (i128)term_hi;
        } else {
            s239_lo -= (i128)term_hi;
            s239_hi -= (i128)term_lo;
        }
        if (k == 4) a239_hi = (u128)s239_hi;
        if (k == 5) a239_lo = (u128)s239_lo;
        if (k < 5) p239 *= (u128)(239 * 239);
    }

    /* pi in [16 * a5_lo - 4 * a239_hi, 16 * a5_hi - 4 * a239_lo] scaled by 2^60 */
    u128 pi60_lo = 16 * a5_lo - 4 * a239_hi;
    u128 pi60_hi = 16 * a5_hi - 4 * a239_lo;
    *pi_lo_out = (uint64_t)(pi60_lo >> 30);
    *pi_hi_out = (uint64_t)((pi60_hi + Q_MASK) >> 30);
}

/*
 * Exact lower bound on cos(x) for 0 <= x <= 1 (x at scale Q).
 * By Leibniz alternating series test (since x <= 1 => terms decrease strictly):
 *   cos(x) >= 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800.
 * Since cos is strictly decreasing on [0, pi], cos_lo(x_hi) <= cos(x) for all x <= x_hi.
 */
static uint64_t cos_lo(uint64_t x_hi) {
    if (x_hi > Q_ONE) die("cos_lo argument out of [0, 1]");
    uint64_t x2_lo = qmul_lo(x_hi, x_hi);
    uint64_t x2_hi = qmul_hi(x_hi, x_hi);
    uint64_t x4_lo = qmul_lo(x2_lo, x2_lo);
    uint64_t x4_hi = qmul_hi(x2_hi, x2_hi);
    uint64_t x6_hi = qmul_hi(x4_hi, x2_hi);
    uint64_t x8_lo = qmul_lo(x4_lo, x4_lo);
    uint64_t x10_hi = qmul_hi(qmul_hi(x4_hi, x4_hi), x2_hi);

    uint64_t t2_hi = (x2_hi + 1) / 2;
    uint64_t t4_lo = x4_lo / 24;
    uint64_t t6_hi = (x6_hi + 719) / 720;
    uint64_t t8_lo = x8_lo / 40320;
    uint64_t t10_hi = (x10_hi + 3628799) / 3628800;

    i128 val = (i128)Q_ONE - (i128)t2_hi + (i128)t4_lo - (i128)t6_hi
               + (i128)t8_lo - (i128)t10_hi;
    return (val > 0) ? (uint64_t)val : 0ULL;
}

static uint64_t cos_hi(uint64_t x_lo) {
    if (x_lo > Q_ONE) die("cos_hi argument out of [0, 1]");
    uint64_t x2_lo = qmul_lo(x_lo, x_lo);
    uint64_t x2_hi = qmul_hi(x_lo, x_lo);
    uint64_t x4_lo = qmul_lo(x2_lo, x2_lo);
    uint64_t x4_hi = qmul_hi(x2_hi, x2_hi);
    uint64_t x6_lo = qmul_lo(x4_lo, x2_lo);
    uint64_t x8_hi = qmul_hi(x4_hi, x4_hi);

    uint64_t t2_lo = x2_lo / 2;
    uint64_t t4_hi = (x4_hi + 23) / 24;
    uint64_t t6_lo = x6_lo / 720;
    uint64_t t8_hi = (x8_hi + 40319) / 40320;

    i128 val = (i128)Q_ONE - (i128)t2_lo + (i128)t4_hi - (i128)t6_lo + (i128)t8_hi;
    if (val < 0) return 0ULL;
    if (val > (i128)Q_ONE) return Q_ONE;
    return (uint64_t)val;
}

/*
 * Exact LOWER bound on arccos(t) = arcsin(sqrt(1 - t^2)) for t in [0, 1].
 * Every coefficient in the Maclaurin series of arcsin(y) is strictly positive:
 *   arcsin(y) >= y + (1/6) y^3 + (3/40) y^5 + (5/112) y^7
 *                + (35/1152) y^9 + (63/2816) y^11.
 * Evaluated at y_lo <= sqrt(1 - t_hi^2) with downward rounding.
 */
static uint64_t acos_lo(uint64_t t_hi) {
    if (t_hi >= Q_ONE) return 0ULL;
    uint64_t t2_hi = qmul_hi(t_hi, t_hi);
    if (t2_hi >= Q_ONE) return 0ULL;
    uint64_t y_lo = qsqrt_lo(Q_ONE - t2_hi);
    uint64_t y2 = qmul_lo(y_lo, y_lo);
    uint64_t y3 = qmul_lo(y_lo, y2);
    uint64_t y5 = qmul_lo(y3, y2);
    uint64_t y7 = qmul_lo(y5, y2);
    uint64_t y9 = qmul_lo(y7, y2);
    uint64_t y11 = qmul_lo(y9, y2);

    u128 acc = (u128)y_lo
             + (u128)y3 / 6
             + ((u128)3 * y5) / 40
             + ((u128)5 * y7) / 112
             + ((u128)35 * y9) / 1152
             + ((u128)63 * y11) / 2816;
    return (uint64_t)acc;
}

/*
 * Exact UPPER bound on F_{S^1}(t) = max(0, 1 - (8 / pi) * arccos(t))
 * for the regular octagon L_4^(2) (covering cosine c_2 = cos(pi/8)).
 */
static uint64_t F_S1_hi(uint64_t t_hi, uint64_t c2_lo) {
    if (t_hi <= c2_lo) return 0ULL;
    if (t_hi >= Q_ONE) return Q_ONE;
    uint64_t ac_lo = acos_lo(t_hi);
    /* Lower bound on (8 / pi) * arccos(t): floor(8 * ac_lo * Q / PI_HI) */
    uint64_t ratio_lo = (uint64_t)((((u128)8 * (u128)ac_lo) << Q_SHIFT) / (u128)PI_HI);
    if (ratio_lo >= Q_ONE) return 0ULL;
    return Q_ONE - ratio_lo;
}

/*
 * Verify all hardcoded integer constants independently from scratch.
 */
static void verify_constants(uint64_t *c2_sq_lo_out, uint64_t *c2_sq_hi_out,
                             uint64_t *c2_lo_out) {
    uint64_t m_pi_lo = 0, m_pi_hi = 0;
    compute_machin_pi_bounds(&m_pi_lo, &m_pi_hi);
    if (PI_LO > m_pi_lo || PI_HI < m_pi_hi || PI_LO >= PI_HI) {
        die("PI_LO / PI_HI failed Machin series self-check");
    }

    u128 q2 = (u128)Q_ONE * (u128)Q_ONE;
    if ((u128)SQRT2_LO * SQRT2_LO > 2 * q2 || (u128)SQRT2_HI * SQRT2_HI <= 2 * q2) {
        die("SQRT2_LO / SQRT2_HI failed exact square check");
    }
    if ((u128)SQRT5_LO * SQRT5_LO > 5 * q2 || (u128)SQRT5_HI * SQRT5_HI <= 5 * q2) {
        die("SQRT5_LO / SQRT5_HI failed exact square check");
    }
    /* r_1 = sqrt(1239) / 40  <=>  1600 * r_1^2 = 1239 */
    if ((u128)R1_SQ_DEN * R1_LO * R1_LO > (u128)R1_SQ_NUM * q2 ||
        (u128)R1_SQ_DEN * R1_HI * R1_HI <= (u128)R1_SQ_NUM * q2) {
        die("R1_LO / R1_HI failed 1600 * r_1^2 = 1239 exact check");
    }

    /* Check z_1^2 + r_1^2 = 1 exactly in integers: 19^2 + 1239 = 361 + 1239 = 1600 = 40^2 */
    if (Z1_NUM * Z1_NUM + R1_SQ_NUM != Z1_DEN * Z1_DEN || R1_SQ_DEN != Z1_DEN * Z1_DEN) {
        die("z_1^2 + r_1^2 != 1");
    }

    /* Check cos(pi/7) satisfies minimal polynomial P(c) = 8 c^3 - 4 c^2 - 4 c + 1 = 0
     * (P'(c) = 24 c^2 - 8 c - 4 > 0 near c ~ 0.901, so P(c_lo) < 0 < P(c_hi)). */
    uint64_t pi7_lo = PI_LO / 7;
    uint64_t pi7_hi = (PI_HI + 6) / 7;
    uint64_t c7_lo = cos_lo(pi7_hi);
    uint64_t c7_hi = cos_hi(pi7_lo);
    /* Evaluate P(c) * Q^3 in i128 */
    i128 Q128 = (i128)Q_ONE;
    i128 cL = (i128)c7_lo, cH = (i128)c7_hi;
    i128 pL = 8 * cL * cL * cL - 4 * cL * cL * Q128 - 4 * cL * Q128 * Q128 + Q128 * Q128 * Q128;
    i128 pH = 8 * cH * cH * cH - 4 * cH * cH * Q128 - 4 * cH * Q128 * Q128 + Q128 * Q128 * Q128;
    if (!(pL <= 0 && pH >= 0)) {
        die("cos(pi/7) enclosure failed minimal polynomial sign-change check");
    }

    /* Exact c_2^2 = cos^2(pi/8) = (2 + sqrt(2)) / 4 */
    uint64_t c2_sq_lo = (2 * Q_ONE + SQRT2_LO) / 4;
    uint64_t c2_sq_hi = (2 * Q_ONE + SQRT2_HI + 3) / 4;
    uint64_t c2_lo = qsqrt_lo(c2_sq_lo);
    /* Verify 2 c_2^2 - 1 = sqrt(2)/2 = cos(pi/4) */
    uint64_t lhs_lo = 2 * c2_sq_lo - Q_ONE;
    uint64_t lhs_hi = 2 * c2_sq_hi - Q_ONE;
    if (lhs_lo > SQRT2_HI / 2 + 1 || lhs_hi < SQRT2_LO / 2) {
        die("c_2^2 = (2+sqrt(2))/4 failed double-angle consistency check");
    }

    /* Also sanity-check acos_lo(c2_hi) <= pi/8 */
    uint64_t c2_hi = qsqrt_hi(c2_sq_hi);
    uint64_t ac_at_c2 = acos_lo(c2_hi);
    if (ac_at_c2 > (PI_HI + 7) / 8) {
        die("acos_lo(cos(pi/8)) exceeded pi/8 — soundness violation!");
    }

    *c2_sq_lo_out = c2_sq_lo;
    *c2_sq_hi_out = c2_sq_hi;
    *c2_lo_out = c2_lo;
}

/*
 * Exact lower bound on the Cauchy-Binet spectral gnomonic simplex volume bound:
 *   2 V_CB^(5)(s) = (25 * sqrt(5) / (128 * pi^2)) * sqrt((1 - s) * (1 - 2s)^3 * (8s - 3))
 * for s in (3/8, 2/5], evaluated at exact rational s = s_num / s_den.
 *
 * Monotonicity on (3/8, 2/5]:
 *   Let f(s) = (1 - s)(1 - 2s)^3 (8s - 3).
 *   f'(s)/f(s) = -1/(1-s) - 6/(1-2s) + 8/(8s-3).
 *   Each term is strictly decreasing on (3/8, 2/5], and at s = 2/5:
 *     -1/(3/5) - 6/(1/5) + 8/(1/5) = -5/3 - 30 + 40 = +25/3 > 0.
 *   Hence f'(s) > 0 everywhere on (3/8, 2/5], so 2 V_CB^(5)(s) is strictly
 *   increasing on [3/8, 2/5].
 *
 * Returns a certified lower bound scaled by 2^60 (Q60).
 */
static u128 two_V_CB_5_lo_q60(uint64_t s_num, uint64_t s_den) {
    /* Require 3/8 < s <= 2/5 */
    if (8 * s_num <= 3 * s_den || 5 * s_num > 2 * s_den) {
        die("s outside (3/8, 2/5] in two_V_CB_5_lo_q60");
    }
    if (s_den > 1000000ULL) die("s_den too large for overflow-free u128");

    /* Exact rational factors at scale Q = 2^30 (all rounded DOWN):
     *   a = 1 - s     = (s_den - s_num) / s_den
     *   b = 1 - 2s    = (s_den - 2*s_num) / s_den
     *   c = 8s - 3    = (8*s_num - 3*s_den) / s_den
     * Compute sqrt(a * b^3 * c) = b * sqrt(a * b * c) rounded DOWN!
     * Check exact u128 ranges for s_den <= 10^6:
     *   a_n, b_n, c_n <= s_den <= 10^6  =>  a_n * b_n * c_n <= 10^18 < 2^60.
     *   (a_n * b_n * c_n) << 60 < 2^120 < 2^128!
     *   den3 = s_den^3 <= 10^18.
     *   abc_q60 = floor((a_n * b_n * c_n << 60) / s_den^3) <= a*b*c * 2^60!
     *   sqrt_abc_q30 = isqrt128_lo(abc_q60) <= sqrt(a*b*c) * 2^30!
     *   Then b_lo_q30 = rat_lo(b_n, s_den) <= b * 2^30.
     *   Finally, rad_q60 = (u128)b_lo_q30 * (u128)sqrt_abc_q30 <= b*sqrt(a*b*c) * 2^60! */
    u128 a_n = (u128)(s_den - s_num);
    u128 b_n = (u128)(s_den - 2 * s_num);
    u128 c_n = (u128)(8 * s_num - 3 * s_den);
    u128 den3 = (u128)s_den * (u128)s_den * (u128)s_den;

    u128 abc_q60 = ((a_n * b_n * c_n) << 60) / den3;
    uint64_t sqrt_abc_q30 = isqrt128_lo(abc_q60);
    uint64_t b_lo_q30 = rat_lo((uint64_t)b_n, s_den);
    u128 rad_q60 = (u128)b_lo_q30 * (u128)sqrt_abc_q30; /* <= sqrt((1-s)(1-2s)^3(8s-3)) * 2^60 */

    /* Constant factor C = 25 * sqrt(5) / (128 * pi^2) ~ 0.044248086:
     *   num_c = 25 * SQRT5_LO * 2^60  (25 * 2.4e9 = 6e10 < 2^36; << 60 is < 2^96 < 2^128!)
     *   den_c = 128 * PI_HI^2         (128 * 1.14e19 = 1.46e21 ~ 2^70.3)
     *   Wait: SQRT5_LO is at scale 2^30, PI_HI^2 is at scale 2^60, so
     *   (25 * SQRT5_LO / (128 * PI_HI^2)) = C / 2^30!
     *   Multiply by 2^90 -> scale 2^60: 6e10 * 2^90 ~ 2^125.8 < 2^128!
     *   To leave 26 bits of overflow headroom, compute C_q30 at scale 2^30? No, C_q56:
     *   25 * SQRT5_LO < 2^36; << 86 is < 2^122 < 2^128; / (128 * PI_HI^2) -> scale 2^56 (~ 3.2e15)! */
    u128 pi_hi2 = (u128)PI_HI * (u128)PI_HI;
    u128 den_c = (u128)128 * pi_hi2;
    u128 num_c = ((u128)25 * (u128)SQRT5_LO) << 86;
    u128 C_q56 = num_c / den_c; /* <= C * 2^56 (~ 3.19e15 < 2^52) */

    /* Multiply C_q56 (scale 2^56, < 2^52) by rad_q60 (scale 2^60, <= 0.032 * 2^60 < 2^56):
     *   product < 2^108 << 2^128! Shift right by 56 -> scale 2^60! */
    u128 res_q60 = (C_q56 * rad_q60) >> 56;
    return res_q60;
}

/* Global histogram over the 2D fundamental domain of D_7d */
static uint64_t g_hist[HIST_BINS + 1];
static uint64_t g_pref[HIST_BINS + 1];

/*
 * Stage 1: Partition (alpha, z) in [0, 1]^2 into N_ALPHA x N_Z equal cells.
 * On cell [i/N_ALPHA, (i+1)/N_ALPHA] x [j/N_Z, (j+1)/N_Z], compute a certified
 * lower bound on max(f_p, f_{v_0}, f_{-v_4}) <= max_{l in L_8} |<u, l>|:
 *   f_p   = z >= z_L
 *   f_v0  = r_1 sqrt(1 - z^2) cos(phi) + z_1 z
 *         >= r_1_lo sqrt(1 - z_U^2)_lo cos_lo(phi_U) + z_1_lo z_L
 *   f_-v4 = r_1 sqrt(1 - z^2) cos(pi/7 - phi) - z_1 z
 *         >= r_1_lo sqrt(1 - z_U^2)_lo cos_lo(pi/7 - phi_L) - z_1_hi z_U
 *
 * Returns certified lower bound c1_lb (scale Q = 2^30).
 */
static uint64_t certify_D7d_and_build_histogram(uint64_t *total_cells_out) {
    uint64_t z1_lo = rat_lo(Z1_NUM, Z1_DEN);
    uint64_t z1_hi = rat_hi(Z1_NUM, Z1_DEN);

    /* Precompute cos_lo bounds for alpha grid indices 0..N_ALPHA */
    static uint64_t cos_phi_U[N_ALPHA];
    static uint64_t cos_rem_U[N_ALPHA];
    for (uint32_t i = 0; i < N_ALPHA; i++) {
        /* phi_U <= ((i+1) * PI_HI) / (7 * N_ALPHA) */
        uint64_t phi_U_hi = (uint64_t)((((u128)(i + 1) * (u128)PI_HI) + (u128)(7 * N_ALPHA - 1))
                                       / (u128)(7 * N_ALPHA));
        /* pi/7 - phi_L <= ((N_ALPHA - i) * PI_HI) / (7 * N_ALPHA) */
        uint64_t rem_U_hi = (uint64_t)((((u128)(N_ALPHA - i) * (u128)PI_HI) + (u128)(7 * N_ALPHA - 1))
                                       / (u128)(7 * N_ALPHA));
        cos_phi_U[i] = cos_lo(phi_U_hi);
        cos_rem_U[i] = cos_lo(rem_U_hi);
    }

    /* Precompute z_L, z_U, and r1_lo * sqrt(1 - z_U^2)_lo for j = 0..N_Z-1 */
    static uint64_t zL_arr[N_Z];
    static uint64_t zU_arr[N_Z];
    static uint64_t r1_sin_lo[N_Z];
    for (uint32_t j = 0; j < N_Z; j++) {
        uint64_t zL = rat_lo(j, N_Z);
        uint64_t zU = rat_hi(j + 1, N_Z);
        if (zU > Q_ONE) zU = Q_ONE;
        zL_arr[j] = zL;
        zU_arr[j] = zU;

        uint64_t zU2_hi = qmul_hi(zU, zU);
        uint64_t sin_lo = (zU2_hi >= Q_ONE) ? 0ULL : qsqrt_lo(Q_ONE - zU2_hi);
        r1_sin_lo[j] = qmul_lo(R1_LO, sin_lo);
    }

    for (uint32_t b = 0; b <= HIST_BINS; b++) g_hist[b] = 0;

    uint64_t c1_lb = Q_ONE;
    u128 cell_count = 0;

    for (uint32_t j = 0; j < N_Z; j++) {
        uint64_t f1 = zL_arr[j];
        uint64_t z1_zL_lo = qmul_lo(z1_lo, zL_arr[j]);
        uint64_t z1_zU_hi = qmul_hi(z1_hi, zU_arr[j]);
        uint64_t rs = r1_sin_lo[j];

        for (uint32_t i = 0; i < N_ALPHA; i++) {
            uint64_t f2 = qmul_lo(rs, cos_phi_U[i]) + z1_zL_lo;
            uint64_t t3 = qmul_lo(rs, cos_rem_U[i]);
            uint64_t f3 = (t3 > z1_zU_hi) ? (t3 - z1_zU_hi) : 0ULL;

            uint64_t g = f1;
            if (f2 > g) g = f2;
            if (f3 > g) g = f3;
            if (g > Q_ONE) g = Q_ONE;

            if (g < c1_lb) c1_lb = g;

            uint32_t bin = (g >= Q_ONE) ? HIST_BINS : (uint32_t)(g >> BIN_SHIFT);
            g_hist[bin]++;
            cell_count++;
        }
    }

    u128 expected_cells = (u128)N_ALPHA * (u128)N_Z;
    if (cell_count != expected_cells) {
        die("2D D_7d domain conservation failed");
    }

    u128 acc = 0;
    for (uint32_t b = 0; b <= HIST_BINS; b++) {
        acc += g_hist[b];
        g_pref[b] = (uint64_t)acc;
    }
    if (acc != expected_cells) {
        die("2D D_7d histogram prefix-sum conservation failed");
    }

    *total_cells_out = (uint64_t)expected_cells;
    return c1_lb;
}

/*
 * Exact UPPER bound on P_cap(S^4, s_U) scaled by 2^60 (Q60),
 * by summing over the full uniform partition a in [k/M_A, (k+1)/M_A] (k = 0..M_A-1):
 *   P_cap(S^4, s_U) = int_0^1 (3/2) sqrt(a) F_{S^2}(sqrt(s_U/a)) F_{S^1}(sqrt(s_U/(1-a))) da
 *   <= sum_{k=0}^{M_A-1} (a_U^(3/2) - a_L^(3/2))_hi
 *                        * F_{S^2,hi}(sqrt(s_U/a_L)_hi)
 *                        * F_{S^1,hi}(sqrt(s_U/(1-a_U))_hi).
 */
static u128 P_cap_S4_hi_q60(uint64_t s_num, uint64_t s_den,
                            uint64_t c2_lo, uint64_t total_cells,
                            uint64_t *active_cells_out) {
    uint64_t s_hi = rat_hi(s_num, s_den);
    u128 sum_q60 = 0;
    uint64_t active = 0;
    u128 a_cells_checked = 0;

    for (uint32_t k = 0; k < M_A; k++) {
        a_cells_checked++;

        /* Compute F_{S^1,hi}(sqrt(s_U / (1 - a_U))_hi) */
        uint64_t f1_hi;
        if (k == M_A - 1) {
            f1_hi = Q_ONE; /* 1 - a_U = 0: trivially F_{S^1} <= 1 */
        } else {
            uint64_t one_minus_aU_lo = rat_lo(M_A - (k + 1), M_A);
            if (s_hi >= one_minus_aU_lo) {
                f1_hi = Q_ONE;
            } else {
                uint64_t arg1_sq_hi = qdiv_hi(s_hi, one_minus_aU_lo);
                uint64_t arg1_hi = qsqrt_hi(arg1_sq_hi);
                f1_hi = F_S1_hi(arg1_hi, c2_lo);
            }
        }
        if (f1_hi == 0) continue;

        /* Compute F_{S^2,hi}(sqrt(s_U / a_L)_hi) = pref[bin] / total_cells */
        uint64_t pref_cnt;
        if (k == 0) {
            pref_cnt = total_cells; /* a_L = 0: trivially F_{S^2} <= 1 */
        } else {
            uint64_t aL_lo = rat_lo(k, M_A);
            if (s_hi >= aL_lo) {
                pref_cnt = total_cells;
            } else {
                uint64_t arg2_sq_hi = qdiv_hi(s_hi, aL_lo);
                uint64_t arg2_hi = qsqrt_hi(arg2_sq_hi);
                uint32_t bin = (arg2_hi >= Q_ONE) ? HIST_BINS : (uint32_t)(arg2_hi >> BIN_SHIFT);
                pref_cnt = g_pref[bin];
            }
        }
        if (pref_cnt == 0) continue;

        active++;

        /* Exact upper bound on int_{a_L}^{a_U} (3/2) sqrt(a) da = a_U^(3/2) - a_L^(3/2)
         * Wait: even simpler and strictly sound:
         *   w_hi = ceil( (3/2) * sqrt(a_U)_hi * (1/M_A) * Q )
         * Let's use the exact tighter bound:
         *   a_U^(3/2)_hi - a_L^(3/2)_lo (at scale Q = 2^30):
         *   For a_U = (k+1)/M_A, a_U^(3/2) = sqrt((k+1)^3 / M_A^3).
         *   Note (k+1)^3 <= 8192^3 = 2^39; (k+1)^3 << 60 = 2^99 < 2^128!
         *   So a_U^(3/2) in Q30 is exact isqrt(( (k+1)^3 << 60 ) / M_A^3)! */
        u128 ma3 = (u128)M_A * (u128)M_A * (u128)M_A;
        u128 k1 = (u128)(k + 1);
        u128 k0 = (u128)k;
        u128 u3_q60 = (((k1 * k1 * k1) << 60) + ma3 - 1) / ma3;
        u128 l3_q60 = ((k0 * k0 * k0) << 60) / ma3;

        uint64_t aU32_hi = isqrt128_lo(u3_q60);
        if ((u128)aU32_hi * (u128)aU32_hi < u3_q60) aU32_hi++;
        uint64_t aL32_lo = isqrt128_lo(l3_q60);
        if (aU32_hi < aL32_lo) die("a^(3/2) monotonicity violated");
        uint64_t da_weight_hi = aU32_hi - aL32_lo; /* scale 2^30 */

        /* Cell contribution in Q60:
         *   ceil( da_weight_hi (2^30) * f1_hi (2^30) * pref_cnt / total_cells )
         * Note da_weight_hi * f1_hi <= 2^60, * pref_cnt <= 2^82 << 2^128! */
        u128 num = (u128)da_weight_hi * (u128)f1_hi * (u128)pref_cnt;
        u128 contrib_q60 = (num + (u128)total_cells - 1) / (u128)total_cells;
        sum_q60 += contrib_q60;
    }

    if (a_cells_checked != (u128)M_A) {
        die("1D a-domain [0, 1] conservation failed");
    }
    if (active_cells_out) *active_cells_out = active;
    return sum_q60;
}

/* Format a Q60 integer value as fixed-point decimal string (no floats!):
 *   format_q60_floor: outward-rounded floor for certified LOWER bounds.
 *   format_q60_ceil:  outward-rounded ceiling for certified UPPER bounds. */
static void format_q60_floor(u128 v_q60, char *buf, size_t bufsz) {
    u128 scaled = (v_q60 * 1000000000ULL) >> 60;
    uint64_t whole = (uint64_t)(scaled / 1000000000ULL);
    uint64_t frac  = (uint64_t)(scaled % 1000000000ULL);
    snprintf(buf, bufsz, "%llu.%09llu",
             (unsigned long long)whole, (unsigned long long)frac);
}

static void format_q60_ceil(u128 v_q60, char *buf, size_t bufsz) {
    u128 scaled = (v_q60 * 1000000000ULL + (((u128)1 << 60) - 1)) >> 60;
    uint64_t whole = (uint64_t)(scaled / 1000000000ULL);
    uint64_t frac  = (uint64_t)(scaled % 1000000000ULL);
    snprintf(buf, bufsz, "%llu.%09llu",
             (unsigned long long)whole, (unsigned long long)frac);
}

static void format_q30(uint64_t v_q30, char *buf, size_t bufsz) {
    u128 scaled = ((u128)v_q30 * 1000000000ULL) >> Q_SHIFT;
    uint64_t whole = (uint64_t)(scaled / 1000000000ULL);
    uint64_t frac  = (uint64_t)(scaled % 1000000000ULL);
    snprintf(buf, bufsz, "%llu.%09llu",
             (unsigned long long)whole, (unsigned long long)frac);
}

int main(void) {
    printf("=== 5D Constant-Width Pure-Integer Certifier: X(W) <= 12, I(W) <= 24 ===\n");
    printf("Config: L_12 = L_8^(3)(D_7d, z_1 = %llu/%llu) (+) L_4^(2)(octagon)\n",
           (unsigned long long)Z1_NUM, (unsigned long long)Z1_DEN);
    printf("Grid: N_ALPHA=%u, N_Z=%u (%llu cells), HIST_BINS=%u, M_A=%u\n\n",
           N_ALPHA, N_Z, (unsigned long long)N_ALPHA * N_Z, HIST_BINS, M_A);

    /* Stage 0: Verify constants */
    uint64_t c2_sq_lo = 0, c2_sq_hi = 0, c2_lo = 0;
    verify_constants(&c2_sq_lo, &c2_sq_hi, &c2_lo);
    char b1[64], b2[64];
    format_q30(c2_sq_lo, b1, sizeof(b1));
    format_q30(c2_lo, b2, sizeof(b2));
    printf("[Stage 0] PASS: all constants self-verified (PI, SQRT2, SQRT5, R1, cos(pi/7), c_2).\n");
    printf("          c_2^2 >= %s,  c_2 >= %s\n\n", b1, b2);

    /* Stage 1: Certify D_7d covering cosine c_1 and product threshold s_0 > 3/8 */
    uint64_t total_cells = 0;
    uint64_t c1_lb = certify_D7d_and_build_histogram(&total_cells);
    uint64_t c1_sq_lo = qmul_lo(c1_lb, c1_lb);

    /* Product threshold s_0 = (c_1^2 * c_2^2) / (c_1^2 + c_2^2)
     * Since x*y/(x+y) = 1/(1/x + 1/y) is strictly increasing in both x, y > 0:
     *   s_0 >= (c1_sq_lo * c2_sq_lo) / (c1_sq_lo + c2_sq_lo)
     * Compute exact lower bound in Q30: */
    u128 s0_num = (u128)c1_sq_lo * (u128)c2_sq_lo;
    u128 s0_den = (u128)c1_sq_lo + (u128)c2_sq_lo;
    uint64_t s0_lb = (uint64_t)(s0_num / s0_den); /* scale Q30 (exact floor!) */

    /* Extract a clean certified rational lower bound s0_rat = s0_n / 100000 <= s0_lb */
    uint64_t s0_den_rat = 100000ULL;
    uint64_t s0_num_rat = (uint64_t)(((u128)s0_lb * (u128)s0_den_rat) >> Q_SHIFT);
    /* Verify s0_num_rat / s0_den_rat <= s0_lb strictly */
    if (rat_hi(s0_num_rat, s0_den_rat) > s0_lb) {
        if (s0_num_rat == 0) die("s0_num_rat underflow");
        s0_num_rat--;
    }
    if (rat_hi(s0_num_rat, s0_den_rat) > s0_lb) die("s0 rational floor check failed");

    /* Verify s0_num_rat / s0_den_rat > 3/8 (zero-volume threshold!) */
    if (8 * s0_num_rat <= 3 * s0_den_rat) {
        die("s_0_lb failed to exceed 3/8 — B_0(W) = empty NOT proved!");
    }

    format_q30(c1_lb, b1, sizeof(b1));
    format_q30(s0_lb, b2, sizeof(b2));
    printf("[Stage 1] PASS: D_7d 2D domain conserved (%llu/%llu cells).\n",
           (unsigned long long)total_cells, (unsigned long long)N_ALPHA * N_Z);
    printf("          c_1 >= %s,  s_0 >= %s >= %llu/%llu > 3/8 = 0.375000000\n",
           b1, b2, (unsigned long long)s0_num_rat, (unsigned long long)s0_den_rat);
    printf("          => B_0(W) = EMPTY unconditionally for every 5D constant-width body!\n\n");

    /* Stage 2A: ONE-SHOT certification on the ENTIRE interval [s0_rat, 2/5] */
    uint64_t active_oneshot = 0;
    u128 P_oneshot = P_cap_S4_hi_q60(2, 5, c2_lo, total_cells, &active_oneshot);
    u128 V_oneshot = two_V_CB_5_lo_q60(s0_num_rat, s0_den_rat);

    char bp[64], bv[64];
    format_q60_ceil(P_oneshot, bp, sizeof(bp));
    format_q60_floor(V_oneshot, bv, sizeof(bv));
    printf("[Stage 2A] One-shot global check on [%llu/%llu, 2/5]:\n",
           (unsigned long long)s0_num_rat, (unsigned long long)s0_den_rat);
    printf("           P_cap_hi(2/5)     = %s  (active a-cells: %llu/%u)\n",
           bp, (unsigned long long)active_oneshot, M_A);
    printf("           2 V_CB_lo(s_0_lb) = %s\n", bv);
    if (P_oneshot >= V_oneshot) {
        die("Stage 2A one-shot inequality P_cap_hi(2/5) < 2 V_CB_lo(s_0_lb) FAILED!");
    }
    /* Compute exact ceiling of ratio P/V in basis points (10^-4) */
    uint64_t ratio_oneshot_bp = (uint64_t)((P_oneshot * 10000ULL + V_oneshot - 1) / V_oneshot);
    printf("           PASS (ONE-SHOT!): ratio P/V <= %llu.%04llu (< 1.0000)\n\n",
           (unsigned long long)(ratio_oneshot_bp / 10000ULL),
           (unsigned long long)(ratio_oneshot_bp % 10000ULL));

    /* Stage 2B: 16-band contiguous refinement on [s0_rat, 40000/100000 = 2/5] */
    const uint32_t NBANDS = 16;
    const uint64_t S_MAX_NUM = 40000ULL; /* 40000 / 100000 = 2/5 exactly */
    if (S_MAX_NUM * 5 != 2 * s0_den_rat) die("S_MAX_NUM != 2/5");

    uint64_t prev_hi = s0_num_rat;
    u128 s_width_covered = 0;
    uint64_t worst_ratio_bp = 0;

    printf("[Stage 2B] 16-band contiguous refinement on [%llu/%llu, %llu/%llu]:\n",
           (unsigned long long)s0_num_rat, (unsigned long long)s0_den_rat,
           (unsigned long long)S_MAX_NUM, (unsigned long long)s0_den_rat);

    for (uint32_t b = 0; b < NBANDS; b++) {
        uint64_t lo_n = s0_num_rat + ((S_MAX_NUM - s0_num_rat) * b) / NBANDS;
        uint64_t hi_n = s0_num_rat + ((S_MAX_NUM - s0_num_rat) * (b + 1)) / NBANDS;
        if (lo_n != prev_hi || hi_n <= lo_n) {
            die("s-band contiguity check failed");
        }
        prev_hi = hi_n;
        s_width_covered += (u128)(hi_n - lo_n);

        uint64_t act = 0;
        u128 P_hi = P_cap_S4_hi_q60(hi_n, s0_den_rat, c2_lo, total_cells, &act);
        u128 V_lo = two_V_CB_5_lo_q60(lo_n, s0_den_rat);

        if (P_hi >= V_lo) {
            fprintf(stderr, "Band %u [%llu, %llu]/%llu FAILED!\n", b,
                    (unsigned long long)lo_n, (unsigned long long)hi_n,
                    (unsigned long long)s0_den_rat);
            die("Stage 2B band inequality P_cap_hi(s_U) < 2 V_CB_lo(s_L) FAILED!");
        }
        uint64_t r_bp = (uint64_t)((P_hi * 10000ULL + V_lo - 1) / V_lo);
        if (r_bp > worst_ratio_bp) worst_ratio_bp = r_bp;

        format_q60_ceil(P_hi, bp, sizeof(bp));
        format_q60_floor(V_lo, bv, sizeof(bv));
        printf("  Band %2u [%5llu, %5llu]/100000: P_hi=%s < V_lo=%s (ratio<=%llu.%04llu, act=%llu)\n",
               b + 1, (unsigned long long)lo_n, (unsigned long long)hi_n,
               bp, bv,
               (unsigned long long)(r_bp / 10000ULL),
               (unsigned long long)(r_bp % 10000ULL),
               (unsigned long long)act);
    }

    if (prev_hi != S_MAX_NUM || s_width_covered != (u128)(S_MAX_NUM - s0_num_rat)) {
        die("s-domain [s_0_lb, 2/5] conservation failed");
    }

    printf("\n=== ALL STAGES PASSED ===\n");
    printf("Domain conservation: s-interval [%llu/%llu, 2/5] exact (%llu/%llu ticks), "
           "D_7d 2D grid exact (%llu cells), a-interval [0,1] exact (%u cells/band).\n",
           (unsigned long long)s0_num_rat, (unsigned long long)s0_den_rat,
           (unsigned long long)s_width_covered, (unsigned long long)(S_MAX_NUM - s0_num_rat),
           (unsigned long long)total_cells, M_A);
    printf("Worst 16-band ratio P_cap_hi(s_U) / 2 V_CB_lo(s_L) <= %llu.%04llu (< 1.0000).\n",
           (unsigned long long)(worst_ratio_bp / 10000ULL),
           (unsigned long long)(worst_ratio_bp % 10000ULL));
    printf("CERTIFIED: P_cap(S^4, s) < 2 V_CB^(5)(s) for all s in [s_0, 2/5], and s_0 > 3/8.\n");
    return 0;
}
