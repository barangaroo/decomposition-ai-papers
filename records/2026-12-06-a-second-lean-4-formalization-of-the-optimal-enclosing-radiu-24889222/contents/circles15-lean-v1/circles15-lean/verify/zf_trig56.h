/*
 * zf_trig56.h — Pure-integer (zero-FP, zero-libm) Q56 outward-rounded pi,
 * cos, and arccos lower/upper bounds built strictly on engine-kit's zf_arith.h.
 *
 * All functions use only int64_t / __int128 / u256 integer operations.
 */
#ifndef CIRCLES15_ZF_TRIG56_H
#define CIRCLES15_ZF_TRIG56_H

#define ZF_SHIFT 56U
#include "zf_arith.h"

/* Compute pi in Q56 via Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239)
 * using internal Q80-like precision (actually Q64 via u128 shifted by 64, then rounded out to Q56). */
static inline zf_iv zf_pi_q56(void) {
    /* Internal scale 2^64 (fits comfortably in u128 since 2^64 * 16 < 2^68) */
    const unsigned int ISH = 64U;
    const zf_u128 S = ((zf_u128)1U) << ISH;

    /* atan(1/5) = sum_{k=0}^{infty} (-1)^k / ((2k+1) * 5^(2k+1))
     * At k=14: 29 * 5^29 ~ 5.4e21 > 2^72 > 2^64, so remainder < 1 ULP of Q64! */
    zf_u128 p5 = 5U;
    zf_i128 s5_lo = 0, s5_hi = 0;
    zf_u128 a5_lo = 0, a5_hi = 0;
    for (int k = 0; k <= 15; ++k) {
        zf_u128 denom = (zf_u128)(2 * k + 1) * p5;
        zf_u128 t_lo = S / denom;
        zf_u128 t_hi = (S + denom - (zf_u128)1U) / denom;
        if ((k & 1) == 0) {
            s5_lo += (zf_i128)t_lo;
            s5_hi += (zf_i128)t_hi;
        } else {
            s5_lo -= (zf_i128)t_hi;
            s5_hi -= (zf_i128)t_lo;
        }
        if (k == 14) a5_hi = (zf_u128)s5_hi; /* even partial sum > true value */
        if (k == 15) a5_lo = (zf_u128)s5_lo; /* odd partial sum < true value */
        if (k < 15) p5 *= (zf_u128)25U;
    }

    /* atan(1/239): at k=5, 11 * 239^11 > 2^89 >> 2^64 */
    zf_u128 p239 = 239U;
    zf_i128 s239_lo = 0, s239_hi = 0;
    zf_u128 a239_lo = 0, a239_hi = 0;
    for (int k = 0; k <= 5; ++k) {
        zf_u128 denom = (zf_u128)(2 * k + 1) * p239;
        zf_u128 t_lo = S / denom;
        zf_u128 t_hi = (S + denom - (zf_u128)1U) / denom;
        if ((k & 1) == 0) {
            s239_lo += (zf_i128)t_lo;
            s239_hi += (zf_i128)t_hi;
        } else {
            s239_lo -= (zf_i128)t_hi;
            s239_hi -= (zf_i128)t_lo;
        }
        if (k == 4) a239_hi = (zf_u128)s239_hi;
        if (k == 5) a239_lo = (zf_u128)s239_lo;
        if (k < 5) p239 *= (zf_u128)(239U * 239U);
    }

    zf_u128 pi64_lo = (zf_u128)16U * a5_lo - (zf_u128)4U * a239_hi;
    zf_u128 pi64_hi = (zf_u128)16U * a5_hi - (zf_u128)4U * a239_lo;
    /* Round outward from Q64 to Q56 (shift right by 8) */
    zf_u128 lo56 = pi64_lo >> 8U;
    zf_u128 hi56 = (pi64_hi + (zf_u128)255U) >> 8U;
    return iv_make((zf_i128)lo56, (zf_i128)hi56);
}

/* Certified interval enclosure of cos(y) for y in [0, pi/2 + 0.1] (specifically 0 <= y <= 2).
 * Uses alternating Taylor series up to y^18 / 18! (for y <= 2, y^20/20! < 4.3e-13?
 * Wait: for y <= pi/2 ~ 1.571, (1.571)^20 / 20! ~ 3.4e-15; at y^22/22! ~ 1.8e-17 < 2^-55!).
 * Let's reduce to [0, pi/2] using pi_iv, and run terms up to k = 12 (y^24 / 24! < 2^-68 for y <= pi/2!). */
static inline zf_iv zf_cos_small_q56(zf_iv y) {
    /* Requires 0 <= y.lo <= y.hi <= 2.0 (in Q56) */
    ZF_ASSERT(y.lo >= 0 && y.hi <= (zf_i128)2 * ZF_SCALE, "zf_cos_small_q56 out of [0, 2]");
    /* Term k is (-1)^k * y^(2k) / (2k)!.
     * For y <= 2, consecutive term ratio is y^2 / ((2k+1)(2k+2)) <= 4 / (2*3) = 2/3 < 1 for ALL k >= 1!
     * So for EVERY point t in [y.lo, y.hi], the series is strictly alternating with decreasing magnitudes:
     *   S_{2m+1}(t) <= cos(t) <= S_{2m}(t).
     * Evaluating partial sum S_N in interval arithmetic on [y.lo, y.hi] plus remainder bound:
     *   Even tighter: since cos is DECREASING on [0, 2], cos(y) in [cos(y.hi), cos(y.lo)]!
     *   So evaluate at point intervals y.hi (for lo) and y.lo (for hi) to avoid interval wrapping! */
    zf_iv res;
    zf_i128 pts[2] = { y.hi, y.lo };
    zf_i128 out[2];
    for (int p = 0; p < 2; ++p) {
        zf_iv t = iv_make(pts[p], pts[p]);
        zf_iv t2 = iv_mul(t, t);
        zf_iv term = iv_from_int(1);
        zf_iv sum = term;
        /* Run k = 1 .. 11 (ending at odd k=11 gives lower bound; k=12 gives upper bound) */
        zf_iv sum11 = sum, sum12 = sum;
        for (int k = 1; k <= 12; ++k) {
            term = iv_div_int(iv_mul(term, t2), (int64_t)(2 * k - 1) * (int64_t)(2 * k));
            if (k & 1) {
                sum = iv_sub(sum, term);
                if (k == 11) sum11 = sum;
            } else {
                sum = iv_add(sum, term);
                if (k == 12) sum12 = sum;
            }
        }
        /* For p==0 (y.hi), we want lower bound on cos(y.hi) => sum11.lo!
         * For p==1 (y.lo), we want upper bound on cos(y.lo) => sum12.hi! */
        out[p] = (p == 0) ? sum11.lo : sum12.hi;
    }
    if (out[0] < -ZF_SCALE) out[0] = -ZF_SCALE;
    if (out[1] > ZF_SCALE) out[1] = ZF_SCALE;
    res = iv_make(out[0], out[1]);
    return res;
}

/* Certified cos(y) interval for ANY y in [0, pi_hi] */
static inline zf_iv zf_cos_q56(zf_iv y, zf_iv pi_iv) {
    ZF_ASSERT(y.lo >= 0 && y.hi <= pi_iv.hi, "zf_cos_q56 out of [0, pi]");
    zf_i128 half_pi_lo = pi_iv.lo >> 1U;
    /* Evaluate at endpoints since cos is strictly decreasing on [0, pi] */
    zf_i128 lo_out, hi_out;
    /* lower bound = cos_lo(y.hi) */
    if (y.hi <= half_pi_lo) {
        lo_out = zf_cos_small_q56(iv_make(y.hi, y.hi)).lo;
    } else {
        /* cos(y.hi) = -cos(pi - y.hi); pi - y.hi in [max(0, pi.lo - y.hi), pi.hi - y.hi] */
        zf_i128 r_lo = pi_iv.lo - y.hi;
        if (r_lo < 0) r_lo = 0;
        zf_i128 r_hi = pi_iv.hi - y.hi;
        zf_iv c = zf_cos_small_q56(iv_make(r_lo, r_hi));
        lo_out = -c.hi;
    }
    /* upper bound = cos_hi(y.lo) */
    if (y.lo <= half_pi_lo) {
        hi_out = zf_cos_small_q56(iv_make(y.lo, y.lo)).hi;
    } else {
        zf_i128 r_lo = pi_iv.lo - y.lo;
        if (r_lo < 0) r_lo = 0;
        zf_i128 r_hi = pi_iv.hi - y.lo;
        zf_iv c = zf_cos_small_q56(iv_make(r_lo, r_hi));
        hi_out = -c.lo;
    }
    if (lo_out < -ZF_SCALE) lo_out = -ZF_SCALE;
    if (hi_out > ZF_SCALE) hi_out = ZF_SCALE;
    return iv_make(lo_out, hi_out);
}

/* Certified LOWER bound on arccos(c) given UPPER bound c_hi on c (in Q56).
 * Since arccos is strictly decreasing:
 *   y <= arccos(c_hi)  <==  cos(y) >= c_hi  <==  cos_lo(y) >= c_hi!
 * Binary searches y in [0, pi_iv.lo] to exact Q56 ULP! */
static inline zf_i128 zf_acos_lo_q56(zf_i128 c_hi, zf_iv pi_iv) {
    if (c_hi >= ZF_SCALE) return 0;
    if (c_hi <= -ZF_SCALE) return pi_iv.lo;
    zf_i128 lo = 0;
    zf_i128 hi = pi_iv.lo;
    while (lo < hi) {
        zf_i128 mid = lo + ((hi - lo + 1) >> 1U);
        zf_i128 c_mid_lo = zf_cos_q56(iv_make(mid, mid), pi_iv).lo;
        if (c_mid_lo >= c_hi) {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    /* Post-condition assertion: cos_lo(lo) >= c_hi (or lo == 0) */
    if (lo > 0) {
        ZF_ASSERT(zf_cos_q56(iv_make(lo, lo), pi_iv).lo >= c_hi, "zf_acos_lo_q56 postcondition failed");
    }
    return lo;
}

/* Certified UPPER bound on arccos(c) given LOWER bound c_lo on c (in Q56).
 * y >= arccos(c_lo)  <==  cos(y) <= c_lo  <==  cos_hi(y) <= c_lo! */
static inline zf_i128 zf_acos_hi_q56(zf_i128 c_lo, zf_iv pi_iv) {
    if (c_lo <= -ZF_SCALE) return pi_iv.hi;
    if (c_lo >= ZF_SCALE) return 0;
    zf_i128 lo = 0;
    zf_i128 hi = pi_iv.hi;
    while (lo < hi) {
        zf_i128 mid = lo + ((hi - lo) >> 1U);
        zf_i128 c_mid_hi = zf_cos_q56(iv_make(mid, mid), pi_iv).hi;
        if (c_mid_hi <= c_lo) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    ZF_ASSERT(zf_cos_q56(iv_make(hi, hi), pi_iv).hi <= c_lo, "zf_acos_hi_q56 postcondition failed");
    return hi;
}

#endif /* CIRCLES15_ZF_TRIG56_H */
