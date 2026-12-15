/*
 * Zero-float-trust exact integer-interval certifier for Branch A of c(K) <= 4
 * for all 3D convex bodies of constant width.
 *
 * Proves: For every closed spherically convex set C subset S^2 with sigma(C) > 0
 * and diam_{S^2}(C) <= delta_0 := 2*arcsin(105/233) (~53.56999 deg),
 *     4 * pi * p_4(C) < 2 * sigma(C)   (i.e. p_4(C) < sigma(C) / (2*pi)).
 *
 * Reduction (4 parameters: D, y_T, u_B = -y_B/y_T, x_T):
 *   - D <= 2*arcsin(1/(2*sqrt(3))): Spherical Jung gives R_C <= arcsin(1/3), p_4(C) = 0.
 *   - y_T <= y_thin(D): Exact analytic thin-strip theorem gives p_4(C) = 0.
 *   - Otherwise, C subset Lambda_1(D, y_B, y_T, x_T) :=
 *       B(u_L(D), D) cap B(u_R(D), D) cap B(p_T(x_T, y_T), D) cap {y_B <= y <= y_T},
 *     and sigma(C) >= sigma_tri(u_L, u_R, p_T) + min_{x_B valid} sigma_tri(u_L, u_R, (x_B, y_B)).
 *
 * Arithmetic: 100% exact outward-rounded integer-interval arithmetic at scale S = 10^9
 * using int64_t / __int128. ZERO IEEE-754 float/double, ZERO libm calls!
 *
 * Build: clang -O3 -Wall -Wextra -Werror -pthread certify_branch_a.c -o certify_branch_a
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

#define SCALE 1000000000LL  /* 10^9 */
#define SCALE_U ((u128)1000000000ULL)

typedef struct {
    int64_t lo;
    int64_t hi;
} Iv;

static inline int64_t i64_min(int64_t a, int64_t b) { return a < b ? a : b; }
static inline int64_t i64_max(int64_t a, int64_t b) { return a > b ? a : b; }
static inline int64_t i64_abs(int64_t a) { return a < 0 ? -a : a; }

static void die(const char *msg) {
    fprintf(stderr, "FATAL: %s\n", msg);
    exit(1);
}

/* Exact floor and ceil division of i128 by positive i128 d */
static inline int64_t div_floor_128(i128 a, i128 d) {
    if (d <= 0) die("div_floor_128 nonpositive divisor");
    i128 q = a / d;
    i128 r = a % d;
    if (r < 0) q -= 1;
    if (q < (i128)INT64_MIN || q > (i128)INT64_MAX) die("div_floor_128 overflow");
    return (int64_t)q;
}

static inline int64_t div_ceil_128(i128 a, i128 d) {
    if (d <= 0) die("div_ceil_128 nonpositive divisor");
    i128 q = a / d;
    i128 r = a % d;
    if (r > 0) q += 1;
    if (q < (i128)INT64_MIN || q > (i128)INT64_MAX) die("div_ceil_128 overflow");
    return (int64_t)q;
}

/* Exact integer sqrt floor for u128 via Newton's method with exact bracket check */
static u128 isqrt_floor_u128(u128 n) {
    if (n == 0) return 0;
    /* Find initial upper bound power of 2 */
    u128 x = 1;
    u128 tmp = n;
    int bits = 0;
    while (tmp > 0) { tmp >>= 1; bits++; }
    x = (u128)1 << ((bits + 1) / 2);
    for (;;) {
        u128 y = (x + n / x) >> 1;
        if (y >= x) break;
        x = y;
    }
    while (x * x > n) x--;
    while ((x + 1) * (x + 1) <= n) x++;
    return x;
}

static inline u128 isqrt_ceil_u128(u128 n) {
    u128 r = isqrt_floor_u128(n);
    return (r * r == n) ? r : (r + 1);
}

static inline Iv iv_const(int64_t v) { Iv r = {v, v}; return r; }
static inline Iv iv_make(int64_t lo, int64_t hi) {
    if (lo > hi) die("iv_make lo > hi");
    Iv r = {lo, hi};
    return r;
}
static inline Iv iv_neg(Iv a) { Iv r = {-a.hi, -a.lo}; return r; }
static inline Iv iv_add(Iv a, Iv b) {
    i128 lo = (i128)a.lo + (i128)b.lo;
    i128 hi = (i128)a.hi + (i128)b.hi;
    if (lo < INT64_MIN || hi > INT64_MAX) die("iv_add overflow");
    Iv r = {(int64_t)lo, (int64_t)hi};
    return r;
}
static inline Iv iv_sub(Iv a, Iv b) { return iv_add(a, iv_neg(b)); }

static inline Iv iv_mul(Iv a, Iv b) {
    i128 p1 = (i128)a.lo * (i128)b.lo;
    i128 p2 = (i128)a.lo * (i128)b.hi;
    i128 p3 = (i128)a.hi * (i128)b.lo;
    i128 p4 = (i128)a.hi * (i128)b.hi;
    i128 mn = p1, mx = p1;
    if (p2 < mn) mn = p2;
    if (p2 > mx) mx = p2;
    if (p3 < mn) mn = p3;
    if (p3 > mx) mx = p3;
    if (p4 < mn) mn = p4;
    if (p4 > mx) mx = p4;
    Iv r = {div_floor_128(mn, SCALE), div_ceil_128(mx, SCALE)};
    return r;
}

static inline Iv iv_sq(Iv a) {
    if (a.lo >= 0) {
        Iv r = {div_floor_128((i128)a.lo * a.lo, SCALE),
                div_ceil_128((i128)a.hi * a.hi, SCALE)};
        return r;
    } else if (a.hi <= 0) {
        Iv r = {div_floor_128((i128)a.hi * a.hi, SCALE),
                div_ceil_128((i128)a.lo * a.lo, SCALE)};
        return r;
    } else {
        int64_t m = i64_max(-a.lo, a.hi);
        Iv r = {0, div_ceil_128((i128)m * m, SCALE)};
        return r;
    }
}

static inline Iv iv_div(Iv a, Iv b) {
    if (b.lo <= 0 && b.hi >= 0) die("iv_div by interval containing 0");
    if (b.hi < 0) return iv_div(iv_neg(a), iv_neg(b));
    /* Now b.lo > 0 */
    int64_t lo = (a.lo >= 0) ? div_floor_128((i128)a.lo * SCALE, b.hi)
                             : div_floor_128((i128)a.lo * SCALE, b.lo);
    int64_t hi = (a.hi >= 0) ? div_ceil_128((i128)a.hi * SCALE, b.lo)
                             : div_ceil_128((i128)a.hi * SCALE, b.hi);
    Iv r = {lo, hi};
    return r;
}

static inline Iv iv_sqrt(Iv a) {
    if (a.hi < 0) die("iv_sqrt negative interval");
    int64_t lo_in = a.lo < 0 ? 0 : a.lo;
    int64_t lo = (int64_t)isqrt_floor_u128((u128)lo_in * SCALE_U);
    int64_t hi = (int64_t)isqrt_ceil_u128((u128)a.hi * SCALE_U);
    Iv r = {lo, hi};
    return r;
}

/* Global self-verified mathematical constants at scale 10^9 */
static Iv PI_IV;
static Iv HALF_PI_IV;
static Iv TWO_PI_IV;
static Iv TWO_PI_3_IV;
static Iv FOUR_PI_3_IV;
static Iv SQRT2_IV;
static Iv SQRT3_IV;
static Iv SQRT8_IV;
static Iv ASIN_THIRD_IV;
static Iv ACOS_INV_SQRT3_IV;
static Iv DELTA0_IV;       /* 2 * arcsin(105/233) */
static Iv DMIN_JUNG_IV;    /* 2 * arcsin(1/(2*sqrt(3))) */

/* Exact atan on [0, 0.25] via 7-term alternating Taylor series:
 * atan(x) = x - x^3/3 + x^5/5 - ... + x^13/13 - R, with 0 <= R <= x^15/15.
 * For x <= 0.25: 0.25^15 / 15 < 6.2e-11 << 10^-9!
 */
static Iv atan_small_iv(Iv x) {
    if (x.lo < 0 || x.hi > 260000000LL) die("atan_small_iv out of range");
    /* Pointwise monotone increasing, so evaluate at lo (lower bound) and hi (upper bound) */
    int64_t out[2];
    int64_t xs[2] = {x.lo, x.hi};
    int nside = (x.lo == x.hi) ? 1 : 2;
    for (int side = 0; side < nside; side++) {
        Iv xv = iv_const(xs[side]);
        Iv x2 = iv_sq(xv);
        Iv term = xv;
        Iv sum = xv;
        for (int k = 1; k <= 6; k++) {
            term = iv_mul(term, x2);
            Iv contrib = iv_div(term, iv_const((int64_t)(2 * k + 1) * SCALE));
            if (k % 2 == 1) sum = iv_sub(sum, contrib);
            else            sum = iv_add(sum, contrib);
        }
        /* Next term is -x^15/15 <= 0, magnitude <= (0.26)^15/15 < 2e-10 < 1 ulp.
         * Subtract 2 ulps from lo for exact remainder enclosure. */
        if (nside == 1) {
            out[0] = sum.lo - 2;
            out[1] = sum.hi + 1;
        } else if (side == 0) out[0] = sum.lo - 2;
        else                  out[1] = sum.hi + 1;
    }
    if (out[0] < 0) out[0] = 0;
    return iv_make(out[0], out[1]);
}

/* Exact atan(x) for any x >= 0 via halving identity atan(t) = 2*atan(t/(1+sqrt(1+t^2))) */
static Iv atan_nonneg_iv(Iv x) {
    if (x.lo < 0) die("atan_nonneg_iv negative");
    /* Evaluate at lo and hi using monotonicity */
    int64_t xs[2] = {x.lo, x.hi};
    int64_t res[2];
    int nside = (x.lo == x.hi) ? 1 : 2;
    for (int side = 0; side < nside; side++) {
        Iv t = iv_const(xs[side]);
        int inv = 0;
        if (t.lo > SCALE) {
            t = iv_div(iv_const(SCALE), t);
            inv = 1;
        }
        /* Halve twice: [0, 1] -> [0, 0.4143] -> [0, 0.199] <= 0.25 */
        for (int h = 0; h < 2; h++) {
            Iv denom = iv_add(iv_const(SCALE), iv_sqrt(iv_add(iv_const(SCALE), iv_sq(t))));
            t = iv_div(t, denom);
        }
        Iv a = atan_small_iv(t);
        a = iv_make(a.lo * 4, a.hi * 4);
        if (inv) a = iv_sub(HALF_PI_IV, a);
        if (nside == 1) {
            res[0] = a.lo;
            res[1] = a.hi;
        } else {
            res[side] = (side == 0) ? a.lo : a.hi;
        }
    }
    return iv_make(res[0], res[1]);
}

/* Exact sin and cos on [0, pi/2] via Taylor series around 0 on [0, pi/4] + cofunction */
static Iv sin_0_pi4_pt(int64_t xval) {
    if (xval < 0 || xval > 786000000LL) die("sin_0_pi4_pt range");
    Iv x = iv_const(xval);
    Iv x2 = iv_sq(x);
    Iv term = x;
    Iv sum = x;
    /* k=1..6: x^13/13! for x<=0.786 is < 7e-12 << 10^-9 */
    for (int k = 1; k <= 6; k++) {
        term = iv_mul(term, x2);
        term = iv_div(term, iv_const((int64_t)(2*k) * (2*k + 1) * SCALE));
        if (k % 2 == 1) sum = iv_sub(sum, term);
        else            sum = iv_add(sum, term);
    }
    /* Next term is -x^15/15! < 0, magnitude < 1e-13 */
    return iv_make(i64_max(0, sum.lo - 1), i64_min(SCALE, sum.hi + 1));
}

static Iv cos_0_pi4_pt(int64_t xval) {
    if (xval < 0 || xval > 786000000LL) die("cos_0_pi4_pt range");
    Iv x = iv_const(xval);
    Iv x2 = iv_sq(x);
    Iv term = iv_const(SCALE);
    Iv sum = iv_const(SCALE);
    for (int k = 1; k <= 6; k++) {
        term = iv_mul(term, x2);
        term = iv_div(term, iv_const((int64_t)(2*k - 1) * (2*k) * SCALE));
        if (k % 2 == 1) sum = iv_sub(sum, term);
        else            sum = iv_add(sum, term);
    }
    return iv_make(i64_max(0, sum.lo - 1), i64_min(SCALE, sum.hi + 1));
}

static Iv sin_0_pi2_pt(int64_t xval) {
    if (xval < 0) return iv_neg(sin_0_pi2_pt(-xval));
    if (xval <= 785400000LL) return sin_0_pi4_pt(xval);
    Iv rem = iv_sub(HALF_PI_IV, iv_const(xval));
    if (rem.lo < 0) rem.lo = 0;
    /* cos is decreasing on [0, pi/4] */
    Iv c_hi = cos_0_pi4_pt(rem.lo);
    Iv c_lo = cos_0_pi4_pt(rem.hi);
    return iv_make(c_lo.lo, c_hi.hi);
}

static Iv cos_0_pi2_pt(int64_t xval) {
    if (xval < 0) xval = -xval;
    if (xval <= 785400000LL) return cos_0_pi4_pt(xval);
    Iv rem = iv_sub(HALF_PI_IV, iv_const(xval));
    if (rem.lo < 0) rem.lo = 0;
    /* sin is increasing on [0, pi/4] */
    Iv s_lo = sin_0_pi4_pt(rem.lo);
    Iv s_hi = sin_0_pi4_pt(rem.hi);
    return iv_make(s_lo.lo, s_hi.hi);
}

/* sin/cos for x in [-pi, pi] */
static Iv sin_pt(int64_t xval) {
    if (xval < 0) return iv_neg(sin_pt(-xval));
    if (xval <= HALF_PI_IV.lo) return sin_0_pi2_pt(xval);
    if (xval <= HALF_PI_IV.hi) {
        Iv s1 = sin_0_pi2_pt(HALF_PI_IV.lo);
        return iv_make(s1.lo, SCALE);
    }
    if (xval <= PI_IV.hi) {
        Iv rem = iv_sub(PI_IV, iv_const(xval));
        if (rem.lo < 0) rem.lo = 0;
        Iv s_lo = sin_0_pi2_pt(rem.lo);
        Iv s_hi = sin_0_pi2_pt(rem.hi);
        return iv_make(s_lo.lo, s_hi.hi);
    }
    die("sin_pt out of [-pi, pi]");
    return iv_const(0);
}

static Iv cos_pt(int64_t xval) {
    if (xval < 0) xval = -xval;
    if (xval <= HALF_PI_IV.lo) return cos_0_pi2_pt(xval);
    if (xval <= HALF_PI_IV.hi) {
        int64_t d = HALF_PI_IV.hi - HALF_PI_IV.lo + 2;
        return iv_make(-d, d);
    }
    if (xval <= PI_IV.hi) {
        Iv rem = iv_sub(PI_IV, iv_const(xval));
        if (rem.lo < 0) rem.lo = 0;
        Iv c_hi = cos_0_pi2_pt(rem.lo);
        Iv c_lo = cos_0_pi2_pt(rem.hi);
        return iv_neg(iv_make(c_lo.lo, c_hi.hi));
    }
    die("cos_pt out of [-pi, pi]");
    return iv_const(0);
}

/* Monotone interval sin on [0, pi/2] */
static Iv iv_sin_0_pi2(Iv x) {
    if (x.lo < 0 || x.hi > HALF_PI_IV.lo) die("iv_sin_0_pi2 range");
    Iv a = sin_0_pi2_pt(x.lo);
    Iv b = sin_0_pi2_pt(x.hi);
    return iv_make(a.lo, b.hi);
}

/* Monotone interval cos on [0, pi/2] */
static Iv iv_cos_0_pi2(Iv x) {
    if (x.lo < 0 || x.hi > HALF_PI_IV.lo) die("iv_cos_0_pi2 range");
    Iv a = cos_0_pi2_pt(x.hi);
    Iv b = cos_0_pi2_pt(x.lo);
    return iv_make(a.lo, b.hi);
}

/* Exact asin on [-1, 1] */
static Iv iv_asin(Iv x) {
    if (x.lo < -SCALE) x.lo = -SCALE;
    if (x.hi > SCALE)  x.hi = SCALE;
    if (x.lo > x.hi) die("iv_asin invalid");
    int64_t xs[2] = {x.lo, x.hi};
    int64_t out[2];
    int nside = (x.lo == x.hi) ? 1 : 2;
    for (int side = 0; side < nside; side++) {
        int64_t v = xs[side];
        int neg = 0;
        if (v < 0) { v = -v; neg = 1; }
        Iv r;
        if (v == SCALE) {
            r = HALF_PI_IV;
        } else if (v <= 710000000LL) {
            Iv vv = iv_const(v);
            Iv denom = iv_sqrt(iv_sub(iv_const(SCALE), iv_sq(vv)));
            r = atan_nonneg_iv(iv_div(vv, denom));
        } else {
            Iv vv = iv_const(v);
            Iv num = iv_sqrt(iv_sub(iv_const(SCALE), iv_sq(vv)));
            r = iv_sub(HALF_PI_IV, atan_nonneg_iv(iv_div(num, vv)));
        }
        if (neg) r = iv_neg(r);
        if (nside == 1) {
            out[0] = r.lo;
            out[1] = r.hi;
        } else {
            out[side] = (side == 0) ? r.lo : r.hi;
        }
    }
    return iv_make(out[0], out[1]);
}

static Iv iv_acos(Iv x) {
    return iv_sub(HALF_PI_IV, iv_asin(x));
}

static void init_constants(void) {
    /* Self-verify pi via Machin's formula at scale 10^15 in i128:
     * pi = 16*atan(1/5) - 4*atan(1/239), alternating series truncated after k=11 (odd term < 0).
     */
    const i128 S15 = (i128)1000000000000000LL;
    /* Exact bracket for atan(1/q) at scale S15 via alternating series */
    i128 qs[2] = {5, 239};
    i128 alo[2], ahi[2];
    for (int idx = 0; idx < 2; idx++) {
        i128 q = qs[idx], q2 = q * q;
        i128 pow_lo = S15 / q, pow_hi = (S15 + q - 1) / q;
        i128 slo = pow_lo, shi = pow_hi;
        for (int k = 1; k <= 12; k++) {
            pow_lo = pow_lo / q2;
            pow_hi = (pow_hi + q2 - 1) / q2;
            i128 d = 2 * k + 1;
            i128 t_lo = pow_lo / d;
            i128 t_hi = (pow_hi + d - 1) / d;
            if (k % 2 == 1) { slo -= t_hi; shi -= t_lo; }
            else            { slo += t_lo; shi += t_hi; }
        }
        /* Next term k=13 is negative, magnitude < (1/5)^27/27 < 5e-21 << 10^-15 */
        alo[idx] = slo - 1;
        ahi[idx] = shi + 1;
    }
    i128 pi15_lo = 16 * alo[0] - 4 * ahi[1];
    i128 pi15_hi = 16 * ahi[0] - 4 * alo[1];
    Iv pi_est = iv_make(div_floor_128(pi15_lo, 1000000LL), div_ceil_128(pi15_hi, 1000000LL));
    if (pi_est.lo != 3141592653LL || pi_est.hi != 3141592654LL) {
        fprintf(stderr, "Machin pi_est = [%lld, %lld]\n", (long long)pi_est.lo, (long long)pi_est.hi);
        die("Machin pi sanity failed");
    }
    PI_IV = pi_est;
    HALF_PI_IV = iv_make(div_floor_128(PI_IV.lo, 2), div_ceil_128(PI_IV.hi, 2));
    TWO_PI_IV = iv_make(PI_IV.lo * 2, PI_IV.hi * 2);
    TWO_PI_3_IV = iv_make(div_floor_128((i128)TWO_PI_IV.lo, 3), div_ceil_128((i128)TWO_PI_IV.hi, 3));
    FOUR_PI_3_IV = iv_make(div_floor_128((i128)PI_IV.lo * 4, 3), div_ceil_128((i128)PI_IV.hi * 4, 3));

    SQRT2_IV = iv_sqrt(iv_const(2 * SCALE));
    SQRT3_IV = iv_sqrt(iv_const(3 * SCALE));
    SQRT8_IV = iv_sqrt(iv_const(8 * SCALE));

    ASIN_THIRD_IV = iv_asin(iv_div(iv_const(SCALE), iv_const(3 * SCALE)));
    ACOS_INV_SQRT3_IV = iv_acos(iv_div(iv_const(SCALE), SQRT3_IV));

    Iv s0 = iv_div(iv_const(105 * SCALE), iv_const(233 * SCALE));
    Iv half_d0 = iv_asin(s0);
    DELTA0_IV = iv_make(half_d0.lo * 2, half_d0.hi * 2);

    Iv sj = iv_div(iv_const(SCALE), iv_make(SQRT3_IV.lo * 2, SQRT3_IV.hi * 2));
    Iv half_dj = iv_asin(sj);
    DMIN_JUNG_IV = iv_make(half_dj.lo * 2, half_dj.hi * 2);

    printf("Self-verified integer constants (scale 10^9):\n");
    printf("  pi             in [%lld, %lld]\n", (long long)PI_IV.lo, (long long)PI_IV.hi);
    printf("  arcsin(1/3)    in [%lld, %lld]\n", (long long)ASIN_THIRD_IV.lo, (long long)ASIN_THIRD_IV.hi);
    printf("  arccos(1/sq3)  in [%lld, %lld]\n", (long long)ACOS_INV_SQRT3_IV.lo, (long long)ACOS_INV_SQRT3_IV.hi);
    printf("  D_min_Jung     in [%lld, %lld]\n", (long long)DMIN_JUNG_IV.lo, (long long)DMIN_JUNG_IV.hi);
    printf("  delta_0        in [%lld, %lld]  (2*arcsin(105/233))\n", (long long)DELTA0_IV.lo, (long long)DELTA0_IV.hi);
}

/* Self-verified exact integer monotone lookup tables for atan([0,1]) and acos([-1,1]).
 * Populated at startup solely via exact zero-float atan_nonneg_iv / iv_acos and checked
 * for exact monotonicity; used ONLY for outward-rounded bounds inside qw_ub_iv! */
#define ATAN_N 2048
#define ACOS_N 4096
static int64_t ATAN_X[ATAN_N + 1], ATAN_LO[ATAN_N + 1], ATAN_HI[ATAN_N + 1];
static int64_t ACOS_X[ACOS_N + 1], ACOS_HI[ACOS_N + 1];

static void init_trig_tables(void) {
    for (int k = 0; k <= ATAN_N; k++) {
        int64_t xk = (k == ATAN_N) ? SCALE : (int64_t)((i128)k * SCALE / ATAN_N);
        ATAN_X[k] = xk;
        Iv a = atan_nonneg_iv(iv_const(xk));
        ATAN_LO[k] = a.lo;
        ATAN_HI[k] = a.hi;
        if (k > 0 && (ATAN_X[k] < ATAN_X[k - 1] || ATAN_LO[k] < ATAN_LO[k - 1] || ATAN_HI[k] < ATAN_HI[k - 1])) {
            die("ATAN_TAB monotonicity failed");
        }
    }
    for (int k = 0; k <= ACOS_N; k++) {
        int64_t xk = (k == ACOS_N) ? SCALE : (-SCALE + (int64_t)((i128)k * 2 * SCALE / ACOS_N));
        ACOS_X[k] = xk;
        Iv a = iv_acos(iv_const(xk));
        ACOS_HI[k] = a.hi;
        if (k > 0 && (ACOS_X[k] < ACOS_X[k - 1] || ACOS_HI[k] > ACOS_HI[k - 1])) {
            die("ACOS_TAB monotonicity failed");
        }
    }
}

static inline int64_t acos_pt_hi_fast(int64_t r) {
    if (r <= -SCALE) return PI_IV.hi;
    if (r >=  SCALE) return 0;
    if (r > 960000000LL || r < -960000000LL) return iv_acos(iv_const(r)).hi;
    int k = (int)((i128)(r + SCALE) * (ACOS_N / 2) / SCALE);
    if (k < 0) k = 0;
    if (k > ACOS_N) k = ACOS_N;
    while (k > 0 && ACOS_X[k] > r) k--;
    /* ACOS_X[k] <= r and acos is strictly decreasing => acos(r) <= acos(ACOS_X[k]) <= ACOS_HI[k] */
    return ACOS_HI[k];
}

static inline Iv atan_unit_fast(Iv x) {
    /* x subset [0, SCALE] */
    int klo = (int)((i128)x.lo * ATAN_N / SCALE);
    if (klo < 0) klo = 0;
    if (klo > ATAN_N) klo = ATAN_N;
    while (klo > 0 && ATAN_X[klo] > x.lo) klo--;
    int khi = (int)(((i128)x.hi * ATAN_N + SCALE - 1) / SCALE);
    if (khi < 0) khi = 0;
    if (khi > ATAN_N) khi = ATAN_N;
    while (khi < ATAN_N && ATAN_X[khi] < x.hi) khi++;
    return iv_make(ATAN_LO[klo], ATAN_HI[khi]);
}

static inline Iv atan_nonneg_fast(Iv x) {
    if (x.lo < 0) die("atan_nonneg_fast negative");
    if (x.hi <= SCALE) return atan_unit_fast(x);
    if (x.lo >= SCALE) return iv_sub(HALF_PI_IV, atan_unit_fast(iv_div(iv_const(SCALE), x)));
    Iv a_lo = atan_unit_fast(iv_const(x.lo));
    Iv a_hi = iv_sub(HALF_PI_IV, atan_unit_fast(iv_div(iv_const(SCALE), iv_const(x.hi))));
    return iv_make(a_lo.lo, a_hi.hi);
}

static inline Iv iv_atan_fast(Iv x) {
    if (x.lo >= 0) return atan_nonneg_fast(x);
    if (x.hi <= 0) return iv_neg(atan_nonneg_fast(iv_neg(x)));
    Iv lp = iv_neg(atan_nonneg_fast(iv_const(-x.lo)));
    Iv hp = atan_nonneg_fast(iv_const(x.hi));
    return iv_make(lp.lo, hp.hi);
}

static inline Iv iv_atan2_pos_fast(Iv y, Iv x) {
    if (x.lo > 0) {
        Iv ang = iv_atan_fast(iv_div(y, x));
        if (ang.lo < 0 && ang.hi < 0) return iv_add(ang, TWO_PI_IV);
        return ang;
    } else if (x.hi < 0) {
        return iv_add(iv_atan_fast(iv_div(y, x)), PI_IV);
    } else if (y.lo > 0) {
        return iv_add(HALF_PI_IV, iv_atan_fast(iv_div(iv_neg(x), y)));
    } else if (y.hi < 0) {
        return iv_add(iv_add(PI_IV, HALF_PI_IV), iv_atan_fast(iv_div(iv_neg(x), y)));
    }
    die("iv_atan2_pos_fast contains origin");
    return iv_const(0);
}

/* ============================================================================
 * Geometry of Lambda_1(D, y_B, y_T, x_T) in exact integer-interval arithmetic
 * ============================================================================ */

/* Given point Dval and yval, return exact interval for x_max(yval; Dval), or valid=0 if infeasible.
 * Equation: (cD^2 - s^2) x^2 + (2 s c) x + (cD^2 (1 + y^2) - c^2) = 0, x >= 0
 * where s = sin(D/2), c = cos(D/2), cD = cos(D).
 */
static int lens_xmax_iv(Iv D_iv, Iv y_iv, Iv *out_x) {
    Iv halfD = iv_make(div_floor_128(D_iv.lo, 2), div_ceil_128(D_iv.hi, 2));
    Iv s = iv_sin_0_pi2(halfD);
    Iv c = iv_cos_0_pi2(halfD);
    Iv cD = iv_cos_0_pi2(D_iv);
    Iv cD2 = iv_sq(cD);
    Iv A = iv_sub(cD2, iv_sq(s));
    if (A.lo <= 0) die("lens_xmax_iv A <= 0");
    Iv B = iv_make(iv_mul(s, c).lo * 2, iv_mul(s, c).hi * 2);
    Iv y2p1 = iv_add(iv_const(SCALE), iv_sq(y_iv));
    Iv C = iv_sub(iv_mul(cD2, y2p1), iv_sq(c));
    if (C.lo > 0) return 0; /* Guaranteed strictly outside lens */
    Iv disc = iv_sub(iv_sq(B), iv_make(iv_mul(A, C).lo * 4, iv_mul(A, C).hi * 4));
    if (disc.hi < 0) return 0;
    if (disc.lo < 0) disc.lo = 0;
    Iv sdisc = iv_sqrt(disc);
    Iv num = iv_sub(sdisc, B);
    if (num.hi < 0) return 0;
    if (num.lo < 0) num.lo = 0;
    Iv twoA = iv_make(A.lo * 2, A.hi * 2);
    *out_x = iv_div(num, twoA);
    return 1;
}

/* Exact outer polygon in gnomonic coords (x, y) via Sutherland-Hodgman clipping
 * against certified supporting half-planes a*x + b*y <= c.
 * Each half-plane is independently verified by the 1-line cap duality test:
 *   n = (-a, -b, c), <n, u0> >= ||n||_2 * sin(alpha), <n, u0> > 0!
 */
#define MAX_POLY 64
typedef struct {
    Iv x, y;
} Pt2Iv;

typedef struct {
    int64_t a, b, c; /* a*x + b*y <= c (all scaled by SCALE; dot product divided by SCALE) */
} HalfPlane;

/* Verify that a*x + b*y <= c holds for ALL (x, y) in Pi_m(B(u0, alpha)) */
static int verify_hp_supports_cap(HalfPlane hp, Iv u0x, Iv u0y, Iv u0z, Iv sin_alpha) {
    /* n = (-a, -b, c) */
    Iv nx = iv_const(-hp.a), ny = iv_const(-hp.b), nz = iv_const(hp.c);
    Iv dot = iv_add(iv_add(iv_mul(nx, u0x), iv_mul(ny, u0y)), iv_mul(nz, u0z));
    if (dot.lo <= 0) return 0;
    Iv n2 = iv_add(iv_add(iv_sq(nx), iv_sq(ny)), iv_sq(nz));
    Iv nnorm = iv_sqrt(n2);
    Iv rhs = iv_mul(nnorm, sin_alpha);
    return (dot.lo >= rhs.hi);
}

/* Construct a guaranteed supporting half-plane to B(u0, alpha) tangent at unit direction
 * p = cos(alpha)*u0 + sin(alpha)*e_tan (approx), then inflate c upward until verified! */
static int make_certified_hp_for_cap(
    Iv u0x, Iv u0y, Iv u0z, Iv cos_a, Iv sin_a,
    int64_t tx, int64_t ty, int64_t tz, /* approximate unit tangent perp to u0 */
    HalfPlane *out_hp
) {
    /* Tangent point on boundary of cap B(u0, alpha) has normal
     * n = sin(alpha)*u0 - cos(alpha)*t  =>  <n, u0> = sin(alpha), <n, p> = 0, ||n|| = 1!
     * Wait: check sign! p = cos(alpha)*u0 + sin(alpha)*t =>
     * <sin(alpha)*u0 - cos(alpha)*t, cos(alpha)*u0 + sin(alpha)*t> = 0!
     * And <n, u0> = sin(alpha) > 0!
     * So n = (nx, ny, nz) gives a = -nx, b = -ny, c = nz!
     * To guarantee dot.lo >= rhs.hi despite integer rounding, slightly increase sin(alpha) by eps!
     */
    Iv eps = iv_const(200); /* 2e-7 */
    Iv sa = iv_add(sin_a, eps);
    Iv ca = cos_a;
    Iv nx = iv_sub(iv_mul(sa, u0x), iv_mul(ca, iv_const(tx)));
    Iv ny = iv_sub(iv_mul(sa, u0y), iv_mul(ca, iv_const(ty)));
    Iv nz = iv_sub(iv_mul(sa, u0z), iv_mul(ca, iv_const(tz)));
    HalfPlane hp;
    hp.a = -((nx.lo + nx.hi) / 2);
    hp.b = -((ny.lo + ny.hi) / 2);
    hp.c = ((nz.lo + nz.hi) / 2);
    /* Nudge c upward (wait: increasing c increases <n, u0> since u0z > 0!) */
    for (int k = 0; k < 20; k++) {
        if (verify_hp_supports_cap(hp, u0x, u0y, u0z, sin_a)) {
            *out_hp = hp;
            return 1;
        }
        hp.c += 2000; /* +2e-6 */
    }
    return 0;
}

/* Clip interval polygon P[0..n-1] against a*x + b*y <= c.
 * SOUNDNESS: If an edge endpoint interval straddles the line, we keep the endpoint
 * (never discard any point that might satisfy a*x + b*y <= c!).
 * If an edge clearly crosses from strictly inside to strictly outside (or vice versa),
 * we insert the exact interval intersection point!
 */
static int clip_poly_iv(Pt2Iv *poly, int n, HalfPlane hp) {
    if (n < 3) return 0;
    Pt2Iv out[MAX_POLY];
    int m = 0;
    Iv ha = iv_const(hp.a), hb = iv_const(hp.b), hc = iv_const(hp.c);

    Iv vals[MAX_POLY];
    int all_out = 1, all_in = 1;
    for (int i = 0; i < n; i++) {
        vals[i] = iv_sub(iv_add(iv_mul(ha, poly[i].x), iv_mul(hb, poly[i].y)), hc);
        if (vals[i].lo <= 0) all_out = 0;
        if (vals[i].hi > 0)  all_in = 0;
    }
    if (all_out) return 0; /* Entire polygon strictly outside half-plane -> infeasible! */
    if (all_in)  return n; /* Entire polygon strictly inside -> unchanged */

    for (int i = 0; i < n; i++) {
        int j = (i + 1) % n;
        Iv vi = vals[i], vj = vals[j];
        int i_out = (vi.lo > 0); /* strictly outside */
        int j_out = (vj.lo > 0); /* strictly outside */
        if (!i_out) {
            if (m < MAX_POLY) out[m++] = poly[i];
        }
        if (i_out != j_out) {
            /* Edge crosses: one is strictly outside (>0), other has lo <= 0.
             * To guarantee intersection denominator != 0, check if non-out vertex is strictly < 0. */
            Iv denom = iv_sub(vi, vj);
            if (denom.lo > 500 || denom.hi < -500) {
                Iv t = iv_div(vi, denom);
                if (t.lo < 0) t.lo = 0;
                if (t.hi > SCALE) t.hi = SCALE;
                Pt2Iv inter;
                inter.x = iv_add(poly[i].x, iv_mul(t, iv_sub(poly[j].x, poly[i].x)));
                inter.y = iv_add(poly[i].y, iv_mul(t, iv_sub(poly[j].y, poly[i].y)));
                if (m < MAX_POLY) out[m++] = inter;
            } else {
                /* Near-zero denom: conservatively keep the outside endpoint too! */
                Pt2Iv keep = i_out ? poly[i] : poly[j];
                if (m < MAX_POLY) out[m++] = keep;
            }
        }
    }
    if (m < 3 || m >= MAX_POLY) return n; /* conservative fallback: don't clip */
    memcpy(poly, out, (size_t)m * sizeof(Pt2Iv));
    return m;
}

/* ============================================================================
 * Exact Zero-Float-Trust Upper Bound on p_4(V_out)
 * ============================================================================ */

typedef struct {
    int64_t x, y, z; /* midpoint on S^2, scaled by SCALE */
    int64_t err;     /* certified Euclidean error ||v_true - v_mid||_2 <= err / SCALE */
} Vert3;

typedef struct {
    int64_t a, b;
} Seg;

static int cmp_seg(const void *p1, const void *p2) {
    const Seg *s1 = (const Seg *)p1, *s2 = (const Seg *)p2;
    if (s1->a < s2->a) return -1;
    if (s1->a > s2->a) return 1;
    if (s1->b < s2->b) return -1;
    if (s1->b > s2->b) return 1;
    return 0;
}

static int merge_segs(Seg *segs, int n) {
    if (n <= 1) return n;
    qsort(segs, (size_t)n, sizeof(Seg), cmp_seg);
    int m = 0;
    for (int i = 1; i < n; i++) {
        if (segs[i].a <= segs[m].b) {
            if (segs[i].b > segs[m].b) segs[m].b = segs[i].b;
        } else {
            segs[++m] = segs[i];
        }
    }
    return m + 1;
}

static int slice_mod_ub(const Seg *in, int n, int64_t shift_lo, int64_t shift_hi, int64_t T_hi, Seg *out) {
    /* Outer bound on (in - shift) mod 2pi restricted to [0, T_hi]:
     * a_new = a - shift_hi + k*2pi_lo (wait: if k<0, use 2pi_lo; if k>0, use 2pi_hi for b and 2pi_lo for a!) */
    int m = 0;
    int64_t tp_lo = TWO_PI_IV.lo, tp_hi = TWO_PI_IV.hi;
    for (int i = 0; i < n; i++) {
        for (int k = -1; k <= 1; k++) {
            int64_t aa = in[i].a - shift_hi + (k < 0 ? k * tp_hi : k * tp_lo);
            int64_t bb = in[i].b - shift_lo + (k < 0 ? k * tp_lo : k * tp_hi);
            if (aa < 0) aa = 0;
            if (bb > T_hi) bb = T_hi;
            if (bb > aa) {
                out[m].a = aa;
                out[m].b = bb;
                m++;
            }
        }
    }
    return merge_segs(out, m);
}

static int intersect_segs(const Seg *A, int nA, const Seg *B, int nB, Seg *out) {
    int i = 0, j = 0, m = 0;
    while (i < nA && j < nB) {
        int64_t a = i64_max(A[i].a, B[j].a);
        int64_t b = i64_min(A[i].b, B[j].b);
        if (b > a) { out[m].a = a; out[m].b = b; m++; }
        if (A[i].b < B[j].b) i++;
        else j++;
    }
    return m;
}

/* Exact outward-rounded upper bound on q_w(V) when w varies within eps_w of w_mid.
 * Returns integer in [0, SCALE] representing upper bound on q_w * SCALE.
 */
static int64_t qw_ub_iv(const Vert3 *V, int nv, Iv wx, Iv wy, Iv wz, int64_t delta_rhs_w) {
    /* Build orthonormal tangent frame (e1, e2) at w (certified intervals!).
     * Choose ref = (0,0,1) if |wz| < 0.85, else (1,0,0). */
    Iv e1x, e1y, e1z;
    if (i64_abs(wz.lo) < 850000000LL && i64_abs(wz.hi) < 850000000LL) {
        /* ref x w = (-wy, wx, 0) */
        Iv nrm = iv_sqrt(iv_add(iv_sq(wx), iv_sq(wy)));
        e1x = iv_div(iv_neg(wy), nrm);
        e1y = iv_div(wx, nrm);
        e1z = iv_const(0);
    } else {
        /* (1,0,0) x w = (0, -wz, wy) */
        Iv nrm = iv_sqrt(iv_add(iv_sq(wy), iv_sq(wz)));
        e1x = iv_const(0);
        e1y = iv_div(iv_neg(wz), nrm);
        e1z = iv_div(wy, nrm);
    }
    /* e2 = w x e1 */
    Iv e2x = iv_sub(iv_mul(wy, e1z), iv_mul(wz, e1y));
    Iv e2y = iv_sub(iv_mul(wz, e1x), iv_mul(wx, e1z));
    Iv e2z = iv_sub(iv_mul(wx, e1y), iv_mul(wy, e1x));

    Seg segs[MAX_POLY * 2 + 4];
    int nseg = 0;

    for (int i = 0; i < nv; i++) {
        Iv ux = iv_const(V[i].x), uy = iv_const(V[i].y), uz = iv_const(V[i].z);
        Iv uw = iv_add(iv_add(iv_mul(ux, wx), iv_mul(uy, wy)), iv_mul(uz, wz));
        Iv u1 = iv_add(iv_add(iv_mul(ux, e1x), iv_mul(uy, e1y)), iv_mul(uz, e1z));
        Iv u2 = iv_add(iv_add(iv_mul(ux, e2x), iv_mul(uy, e2y)), iv_mul(uz, e2z));
        Iv R2 = iv_add(iv_sq(u1), iv_sq(u2));
        Iv R = iv_sqrt(R2);

        /* Total perturbation: delta_rhs = delta_rhs_w + V[i].err!
         * Condition for failing: <v(theta), u> >= -delta_rhs
         * <=> sqrt(8)*R*cos(theta - alpha) >= uw - 3*delta_rhs.
         * For an UPPER bound on the bad interval, we need a LOWER bound on rhs_ratio = (uw - 3*dr)/(sqrt(8)*R)!
         */
        int64_t dr = delta_rhs_w + V[i].err;
        int64_t num_lo = uw.lo - 3 * dr;
        if (R.hi <= 1000) {
            if (num_lo <= 0) {
                segs[nseg].a = 0; segs[nseg].b = TWO_PI_IV.hi; nseg++;
            }
            continue;
        }
        /* Lower bound on num / (sqrt(8)*R) */
        Iv denom = iv_mul(SQRT8_IV, R);
        int64_t ratio_lo;
        if (num_lo >= 0) {
            ratio_lo = div_floor_128((i128)num_lo * SCALE, denom.hi);
        } else {
            if (denom.lo <= 1000) ratio_lo = -SCALE - 1;
            else ratio_lo = div_floor_128((i128)num_lo * SCALE, denom.lo);
        }
        if (ratio_lo <= -SCALE) {
            segs[nseg].a = 0; segs[nseg].b = TWO_PI_IV.hi; nseg++;
            continue;
        }
        if (ratio_lo >= SCALE) {
            continue;
        }
        /* Half-width upper bound: d_hi = acos_pt_hi_fast(ratio_lo) */
        int64_t d_hi = acos_pt_hi_fast(ratio_lo);
        /* Azimuth interval alpha_iv */
        Iv alpha_iv;
        if ((u1.lo <= 0 && u1.hi >= 0) && (u2.lo <= 0 && u2.hi >= 0)) {
            segs[nseg].a = 0; segs[nseg].b = TWO_PI_IV.hi; nseg++;
            continue;
        }
        alpha_iv = iv_atan2_pos_fast(u2, u1);
        /* Expand [alpha.lo - d_hi, alpha.hi + d_hi] modulo [0, 2*pi] */
        int64_t a = alpha_iv.lo - d_hi;
        int64_t b = alpha_iv.hi + d_hi;
        if (b - a >= TWO_PI_IV.lo) {
            segs[nseg].a = 0; segs[nseg].b = TWO_PI_IV.hi; nseg++;
        } else if (a < 0) {
            int64_t a2 = a + TWO_PI_IV.lo;
            if (a2 < 0) a2 = 0;
            segs[nseg].a = a2; segs[nseg].b = TWO_PI_IV.hi; nseg++;
            if (b > 0) {
                segs[nseg].a = 0; segs[nseg].b = i64_min(b, TWO_PI_IV.hi); nseg++;
            }
        } else if (b > TWO_PI_IV.lo) {
            segs[nseg].a = a; segs[nseg].b = TWO_PI_IV.hi; nseg++;
            int64_t b2 = b - TWO_PI_IV.lo;
            if (b2 > 0) {
                segs[nseg].a = 0; segs[nseg].b = i64_min(b2, TWO_PI_IV.hi); nseg++;
            }
        } else {
            segs[nseg].a = a; segs[nseg].b = b; nseg++;
        }
    }
    if (nseg == 0) return 0;
    int nm = merge_segs(segs, nseg);

    Seg s0[MAX_POLY * 4], s1[MAX_POLY * 4], s2[MAX_POLY * 4];
    Seg t01[MAX_POLY * 4], bad[MAX_POLY * 4];
    int n0 = slice_mod_ub(segs, nm, 0, 0, TWO_PI_3_IV.hi, s0);
    if (n0 == 0) return 0;
    int n1 = slice_mod_ub(segs, nm, TWO_PI_3_IV.lo, TWO_PI_3_IV.hi, TWO_PI_3_IV.hi, s1);
    if (n1 == 0) return 0;
    int n01 = intersect_segs(s0, n0, s1, n1, t01);
    if (n01 == 0) return 0;
    int n2 = slice_mod_ub(segs, nm, FOUR_PI_3_IV.lo, FOUR_PI_3_IV.hi, TWO_PI_3_IV.hi, s2);
    if (n2 == 0) return 0;
    int nbad = intersect_segs(t01, n01, s2, n2, bad);
    if (nbad == 0) return 0;

    i128 total_len = 0;
    for (int i = 0; i < nbad; i++) total_len += (i128)(bad[i].b - bad[i].a);
    int64_t q_ub = div_ceil_128(total_len * SCALE, TWO_PI_3_IV.lo);
    if (q_ub > SCALE) q_ub = SCALE;
    return q_ub;
}

/* Best-first adaptive 2D polar cell integrator:
 * Maintains an exact disjoint partition of [0, gamma_hi] x [psi_start, psi_end]
 * and exact certified upper bound total_ub = sum_{cells} cell.ub in i128.
 * Repeatedly splits the cell with the largest estimated perturbation error
 * until total_ub < target_limit (immediate certified PASS!) or max_splits reached.
 */
#define MAX_POLAR_CELLS 16384

typedef struct {
    const Vert3 *V;
    int nv;
    Iv c_iv_x, c_iv_y, c_iv_z;
    Iv e1x, e1y, e1z;
    Iv e2x, e2y, e2z;
    int64_t sym_mult;
} PolarCtx;

typedef struct {
    int64_t g0, g1, p0, p1;
    int64_t ub;
    int64_t prio;
    int64_t wg, wp;
    int depth;
} PolarCell;

static void eval_polar_cell_one(const PolarCtx *ctx, int64_t g0, int64_t g1, int64_t p0, int64_t p1, int depth, PolarCell *out) {
    out->g0 = g0; out->g1 = g1; out->p0 = p0; out->p1 = p1;
    out->depth = depth;
    out->ub = 0; out->prio = 0; out->wg = 0; out->wp = 0;

    int64_t gm = g0 + (g1 - g0) / 2;
    int64_t pm = p0 + (p1 - p0) / 2;
    if (pm < -PI_IV.lo) pm = -PI_IV.lo;
    if (pm >  PI_IV.lo) pm =  PI_IV.lo;
    /* Angular half-width of the cell measured from the (possibly clamped) midpoint pm:
     * every psi in [p0, p1] satisfies |psi - pm| <= half_dp_hi. (Publication copy: this
     * replaces ceil((p1 - p0)/2), which is only valid when pm is not clamped.) */

    Iv cg0 = cos_0_pi2_pt(g0), cg1 = cos_0_pi2_pt(g1);
    Iv sg0 = sin_0_pi2_pt(g0), sg1 = sin_0_pi2_pt(g1);
    Iv cgm = cos_0_pi2_pt(gm), sgm = sin_0_pi2_pt(gm);

    int64_t ring_dc_hi = cg0.hi - cg1.lo;
    if (ring_dc_hi <= 0) return;

    int64_t dpsi_hi = (p1 - p0);
    int64_t half_dp_hi = i64_max(i64_abs(pm - p0), i64_abs(p1 - pm));
    if (half_dp_hi > HALF_PI_IV.lo) die("polar cell half-width exceeds pi/2");

    Iv cdp = cos_0_pi2_pt(half_dp_hi);
    int64_t mc0 = iv_add(iv_mul(cg0, cgm), iv_mul(iv_mul(sg0, sgm), cdp)).lo;
    int64_t mc1 = iv_add(iv_mul(cg1, cgm), iv_mul(iv_mul(sg1, sgm), cdp)).lo;
    int64_t min_cos_lo = i64_min(mc0, mc1);
    if (min_cos_lo > SCALE) min_cos_lo = SCALE;
    int64_t omc = SCALE - min_cos_lo;
    if (omc < 0) omc = 0;
    int64_t delta_rhs_w = (int64_t)isqrt_ceil_u128((u128)2 * (u128)omc * SCALE_U);

    Iv cpm = cos_pt(pm), spm = sin_pt(pm);
    Iv dirx = iv_add(iv_mul(cpm, ctx->e1x), iv_mul(spm, ctx->e2x));
    Iv diry = iv_add(iv_mul(cpm, ctx->e1y), iv_mul(spm, ctx->e2y));
    Iv dirz = iv_add(iv_mul(cpm, ctx->e1z), iv_mul(spm, ctx->e2z));
    Iv wx = iv_add(iv_mul(cgm, ctx->c_iv_x), iv_mul(sgm, dirx));
    Iv wy = iv_add(iv_mul(cgm, ctx->c_iv_y), iv_mul(sgm, diry));
    Iv wz = iv_add(iv_mul(cgm, ctx->c_iv_z), iv_mul(sgm, dirz));

    int64_t qw_hi = qw_ub_iv(ctx->V, ctx->nv, wx, wy, wz, delta_rhs_w);
    if (qw_hi == 0) return;

    int64_t cell_w_hi = div_ceil_128((i128)ctx->sym_mult * ring_dc_hi * dpsi_hi, SCALE);
    out->ub = div_ceil_128((i128)cell_w_hi * qw_hi, SCALE);
    out->wg = g1 - g0;
    out->wp = (int64_t)((i128)sg1.hi * dpsi_hi / SCALE);

    int64_t wmax = i64_max(out->wg, out->wp);
    if (depth >= 12 || wmax <= 2000000LL) return; /* prio stays 0 */
    if (qw_hi == SCALE && depth >= 2) {
        if (qw_ub_iv(ctx->V, ctx->nv, wx, wy, wz, -delta_rhs_w) == SCALE) {
            return; /* solidly q=1 interior; prio stays 0 */
        }
    }
    int64_t err_est = div_ceil_128((i128)cell_w_hi * delta_rhs_w * 3, SCALE);
    int64_t pr = i64_min(out->ub, err_est);
    if (pr < 1 && out->ub > 0) pr = 1;
    out->prio = pr;
}

static void heap_push(PolarCell *heap, int *sz, PolarCell c) {
    int i = (*sz)++;
    heap[i] = c;
    while (i > 0) {
        int p = (i - 1) / 2;
        if (heap[p].prio >= heap[i].prio) break;
        PolarCell tmp = heap[p]; heap[p] = heap[i]; heap[i] = tmp;
        i = p;
    }
}

static PolarCell heap_pop(PolarCell *heap, int *sz) {
    PolarCell top = heap[0];
    int n = --(*sz);
    if (n > 0) {
        heap[0] = heap[n];
        int i = 0;
        for (;;) {
            int l = 2 * i + 1, r = 2 * i + 2, best = i;
            if (l < n && heap[l].prio > heap[best].prio) best = l;
            if (r < n && heap[r].prio > heap[best].prio) best = r;
            if (best == i) break;
            PolarCell tmp = heap[i]; heap[i] = heap[best]; heap[best] = tmp;
            i = best;
        }
    }
    return top;
}

/* Certified upper bound on 4*pi*p_4(V) (scaled by SCALE), using best-first adaptive 2D polar subdivision.
 * If heuristic_only == 1, uses delta_rhs_w = 0 on coarse grid (NEVER used for certification, ONLY for split guidance!).
 */
static int64_t four_pi_p4_ub(const Vert3 *V, int nv, int symmetric_x, int max_splits, int64_t target_limit, int heuristic_only) {
    /* 1. Find good circumcenter c0 on S^2 (heuristically, then CERTIFY R_hi!). */
    int64_t minx = V[0].x, maxx = V[0].x, miny = V[0].y, maxy = V[0].y, minz = V[0].z, maxz = V[0].z;
    for (int i = 1; i < nv; i++) {
        if (V[i].x < minx) minx = V[i].x;
        if (V[i].x > maxx) maxx = V[i].x;
        if (V[i].y < miny) miny = V[i].y;
        if (V[i].y > maxy) maxy = V[i].y;
        if (V[i].z < minz) minz = V[i].z;
        if (V[i].z > maxz) maxz = V[i].z;
    }
    i128 sx = (i128)minx + maxx, sy = (i128)miny + maxy, sz = (i128)minz + maxz;
    if (symmetric_x) sx = 0;
    u128 sn2 = (u128)(sx * sx + sy * sy + sz * sz);
    u128 sn = isqrt_floor_u128(sn2);
    if (sn == 0) die("degenerate centroid");
    int64_t cx = (int64_t)(sx * SCALE / (i128)sn);
    int64_t cy = (int64_t)(sy * SCALE / (i128)sn);
    int64_t cz = (int64_t)(sz * SCALE / (i128)sn);

    int64_t step = 150000000LL;
    for (int it = 0; it < 36; it++) {
        int64_t min_d = SCALE * 2;
        int worst_i = 0;
        for (int i = 0; i < nv; i++) {
            int64_t d = (int64_t)(((i128)cx * V[i].x + (i128)cy * V[i].y + (i128)cz * V[i].z) / SCALE);
            if (d < min_d) { min_d = d; worst_i = i; }
        }
        int64_t nx = cx + (int64_t)((i128)step * (V[worst_i].x - cx) / SCALE);
        int64_t ny = cy + (int64_t)((i128)step * (V[worst_i].y - cy) / SCALE);
        int64_t nz = cz + (int64_t)((i128)step * (V[worst_i].z - cz) / SCALE);
        if (symmetric_x) nx = 0;
        u128 nn = isqrt_floor_u128((u128)((i128)nx * nx + (i128)ny * ny + (i128)nz * nz));
        nx = (int64_t)((i128)nx * SCALE / (i128)nn);
        ny = (int64_t)((i128)ny * SCALE / (i128)nn);
        nz = (int64_t)((i128)nz * SCALE / (i128)nn);
        int64_t min_d2 = SCALE * 2;
        for (int i = 0; i < nv; i++) {
            int64_t d = (int64_t)(((i128)nx * V[i].x + (i128)ny * V[i].y + (i128)nz * V[i].z) / SCALE);
            if (d < min_d2) min_d2 = d;
        }
        if (min_d2 > min_d) { cx = nx; cy = ny; cz = nz; }
        else step = (step * 3) / 4;
    }

    Iv c_norm = iv_sqrt(iv_add(iv_add(iv_sq(iv_const(cx)), iv_sq(iv_const(cy))), iv_sq(iv_const(cz))));
    Iv c_iv_x = iv_div(iv_const(cx), c_norm);
    Iv c_iv_y = iv_div(iv_const(cy), c_norm);
    Iv c_iv_z = iv_div(iv_const(cz), c_norm);

    int64_t min_dot_lo = SCALE;
    for (int i = 0; i < nv; i++) {
        Iv d = iv_add(iv_add(iv_mul(c_iv_x, iv_const(V[i].x)),
                             iv_mul(c_iv_y, iv_const(V[i].y))),
                      iv_mul(c_iv_z, iv_const(V[i].z)));
        int64_t d_true_lo = d.lo - V[i].err;
        if (d_true_lo < min_dot_lo) min_dot_lo = d_true_lo;
    }
    if (min_dot_lo >= SCALE) return 0;
    Iv R_iv = iv_acos(iv_const(min_dot_lo));
    int64_t R_hi = R_iv.hi;
    if (R_hi <= ASIN_THIRD_IV.lo) return 0;

    Iv sinR = iv_sin_0_pi2(iv_const(R_hi));
    Iv sq3_sinR = iv_mul(SQRT3_IV, sinR);
    if (sq3_sinR.hi >= SCALE - 1000) return SCALE * 100;
    Iv gamma_iv = iv_sub(ACOS_INV_SQRT3_IV, iv_acos(iv_const(sq3_sinR.hi)));
    if (gamma_iv.hi <= 0) return 0;
    int64_t gamma_hi = gamma_iv.hi;

    Iv e1x, e1y, e1z;
    if (symmetric_x) {
        e1x = iv_const(SCALE); e1y = iv_const(0); e1z = iv_const(0);
    } else {
        Iv rx = iv_sub(iv_const(SCALE), iv_sq(c_iv_x));
        Iv ry = iv_neg(iv_mul(c_iv_x, c_iv_y));
        Iv rz = iv_neg(iv_mul(c_iv_x, c_iv_z));
        Iv rn = iv_sqrt(iv_add(iv_add(iv_sq(rx), iv_sq(ry)), iv_sq(rz)));
        e1x = iv_div(rx, rn); e1y = iv_div(ry, rn); e1z = iv_div(rz, rn);
    }
    Iv e2x = iv_sub(iv_mul(c_iv_y, e1z), iv_mul(c_iv_z, e1y));
    Iv e2y = iv_sub(iv_mul(c_iv_z, e1x), iv_mul(c_iv_x, e1z));
    Iv e2z = iv_sub(iv_mul(c_iv_x, e1y), iv_mul(c_iv_y, e1x));

    int64_t psi_start = symmetric_x ? -HALF_PI_IV.hi : -PI_IV.hi;
    int64_t psi_end   = symmetric_x ?  HALF_PI_IV.hi :  PI_IV.hi;
    int64_t sym_mult  = symmetric_x ? 8 : 4;

    if (heuristic_only) {
        /* Fast coarse 8x8 midpoint estimate (zero perturbation) ONLY to decide whether to split box! */
        int ng = 8, np = symmetric_x ? 8 : 16;
        i128 acc = 0;
        for (int i = 0; i < ng; i++) {
            int64_t g0 = (int64_t)((i128)gamma_hi * i / ng);
            int64_t g1 = (int64_t)((i128)gamma_hi * (i + 1) / ng);
            int64_t gm = (g0 + g1) / 2;
            Iv cg0 = cos_0_pi2_pt(g0), cg1 = cos_0_pi2_pt(g1);
            Iv cgm = cos_0_pi2_pt(gm), sgm = sin_0_pi2_pt(gm);
            int64_t cw = div_ceil_128((i128)sym_mult * (cg0.hi - cg1.lo) * ((psi_end - psi_start) / np), SCALE);
            for (int j = 0; j < np; j++) {
                int64_t pm = psi_start + (int64_t)((i128)(psi_end - psi_start) * (2*j + 1) / (2*np));
                if (pm < -PI_IV.lo) pm = -PI_IV.lo;
                if (pm >  PI_IV.lo) pm =  PI_IV.lo;
                Iv cpm = cos_pt(pm), spm = sin_pt(pm);
                Iv dx = iv_add(iv_mul(cpm, e1x), iv_mul(spm, e2x));
                Iv dy = iv_add(iv_mul(cpm, e1y), iv_mul(spm, e2y));
                Iv dz = iv_add(iv_mul(cpm, e1z), iv_mul(spm, e2z));
                Iv wx = iv_add(iv_mul(cgm, c_iv_x), iv_mul(sgm, dx));
                Iv wy = iv_add(iv_mul(cgm, c_iv_y), iv_mul(sgm, dy));
                Iv wz = iv_add(iv_mul(cgm, c_iv_z), iv_mul(sgm, dz));
                int64_t q = qw_ub_iv(V, nv, wx, wy, wz, 0);
                acc += div_ceil_128((i128)cw * q, SCALE);
            }
        }
        return (int64_t)acc;
    }

    PolarCtx ctx;
    ctx.V = V; ctx.nv = nv;
    ctx.c_iv_x = c_iv_x; ctx.c_iv_y = c_iv_y; ctx.c_iv_z = c_iv_z;
    ctx.e1x = e1x; ctx.e1y = e1y; ctx.e1z = e1z;
    ctx.e2x = e2x; ctx.e2y = e2y; ctx.e2z = e2z;
    ctx.sym_mult = sym_mult;

    PolarCell *heap = (PolarCell *)malloc((size_t)MAX_POLAR_CELLS * sizeof(PolarCell));
    if (!heap) die("malloc polar heap");
    int hsz = 0;
    i128 total_ub = 0;

    /* Exact disjoint initial partition of [0, gamma_hi] x [psi_start, psi_end] */
    int ng0 = 4, np0 = symmetric_x ? 4 : 8;
    for (int i = 0; i < ng0; i++) {
        int64_t g0 = (int64_t)((i128)gamma_hi * i / ng0);
        int64_t g1 = (i == ng0 - 1) ? gamma_hi : (int64_t)((i128)gamma_hi * (i + 1) / ng0);
        for (int j = 0; j < np0; j++) {
            int64_t p0 = psi_start + (int64_t)((i128)(psi_end - psi_start) * j / np0);
            int64_t p1 = (j == np0 - 1) ? psi_end : psi_start + (int64_t)((i128)(psi_end - psi_start) * (j + 1) / np0);
            PolarCell c;
            eval_polar_cell_one(&ctx, g0, g1, p0, p1, 0, &c);
            total_ub += c.ub;
            if (c.prio > 0) heap_push(heap, &hsz, c);
        }
    }

    for (int sp = 0; sp < max_splits; sp++) {
        if (target_limit > 0 && total_ub < target_limit) break;
        if (hsz == 0 || hsz + 2 >= MAX_POLAR_CELLS) break;
        PolarCell c = heap_pop(heap, &hsz);
        PolarCell c1, c2;
        if (c.wg >= c.wp) {
            int64_t gm = c.g0 + (c.g1 - c.g0) / 2;
            eval_polar_cell_one(&ctx, c.g0, gm, c.p0, c.p1, c.depth + 1, &c1);
            eval_polar_cell_one(&ctx, gm, c.g1, c.p0, c.p1, c.depth + 1, &c2);
        } else {
            int64_t pm = c.p0 + (c.p1 - c.p0) / 2;
            eval_polar_cell_one(&ctx, c.g0, c.g1, c.p0, pm, c.depth + 1, &c1);
            eval_polar_cell_one(&ctx, c.g0, c.g1, pm, c.p1, c.depth + 1, &c2);
        }
        total_ub = total_ub - c.ub + c1.ub + c2.ub;
        if (c1.prio > 0) heap_push(heap, &hsz, c1);
        if (c2.prio > 0) heap_push(heap, &hsz, c2);
    }

    free(heap);
    return (int64_t)total_ub;
}

/* ============================================================================
 * Branch A 4D Box Evaluator & Multi-Threaded Branch-and-Bound
 * ============================================================================ */

typedef struct {
    int64_t D0, D1;       /* diam in [D_min_Jung, delta_0] */
    int64_t yT0, yT1;     /* y_T in [0, 1.13] */
    int64_t uB0, uB1;     /* u_B = -y_B / y_T in [0, 1] */
    int64_t xT0, xT1;     /* x_T in [0, 0.52] */
    int depth;
} Box4;

/* Build exact outer polygon Vert3[0..nv-1] for:
 *   use_pT == 0: Lambda(D1, yB0, yT1) = B(uL(D1), D1) cap B(uR(D1), D1) cap {yB0 <= y <= yT1}
 *   use_pT == 1: Lambda_1 = Lambda cap B(pT_mid, D1 + r_pT)
 * Returns nv >= 3 on success, 0 if certified INFEASIBLE, -1 if construction failed.
 */
static int build_outer_verts(const Box4 *b, int use_pT, Vert3 *V_out, int *out_clipped_pT) {
    if (out_clipped_pT) *out_clipped_pT = 0;
    Iv D1 = iv_const(b->D1);
    Iv halfD1 = iv_make(div_floor_128(b->D1, 2), div_ceil_128(b->D1, 2));
    Iv sD1 = iv_sin_0_pi2(halfD1);
    Iv cD1 = iv_cos_0_pi2(halfD1);
    Iv cosD1 = iv_cos_0_pi2(D1);
    Iv sinD1 = iv_sin_0_pi2(D1);

    /* yB_lo = -uB1 * yT1, yB_hi = -uB0 * yT0 */
    int64_t yB0 = -div_ceil_128((i128)b->uB1 * b->yT1, SCALE);
    int64_t yT1 = b->yT1;

    /* Initial bounding rectangle [-tan(D1/2), +tan(D1/2)] x [yB0, yT1] */
    Iv x0_iv = iv_div(sD1, cD1);
    int64_t Xmax = x0_iv.hi + 1000;
    Pt2Iv poly[MAX_POLY];
    poly[0].x = iv_const(-Xmax); poly[0].y = iv_const(yB0);
    poly[1].x = iv_const( Xmax); poly[1].y = iv_const(yB0);
    poly[2].x = iv_const( Xmax); poly[2].y = iv_const(yT1);
    poly[3].x = iv_const(-Xmax); poly[3].y = iv_const(yT1);
    int np = 4;

    /* Clip against 7 certified supporting half-planes to B(uL, D1) [right curve] and 7 to B(uR, D1) [left curve] */
    Iv uLx = iv_neg(sD1), uLy = iv_const(0), uLz = cD1;
    Iv uRx = sD1,         uRy = iv_const(0), uRz = cD1;

    /* Tangent angles around uL pointing toward +x */
    int n_tan = 7;
    for (int k = 0; k < n_tan; k++) {
        /* Sample y_k in [yB0, yT1] and find exact lens boundary point (x_k, y_k) to get tangent dir */
        int64_t yk = yB0 + (int64_t)((i128)(yT1 - yB0) * (2 * k + 1) / (2 * n_tan));
        Iv xk_iv;
        if (!lens_xmax_iv(D1, iv_const(yk), &xk_iv)) continue;
        int64_t xk = (xk_iv.lo + xk_iv.hi) / 2;
        /* Point v = (xk, yk, 1) / r on boundary of B(uL, D1).
         * Tangent unit vector t perp to uL pointing toward v: t = (v - <v, uL> uL) / sin(D1) */
        Iv vx_raw = iv_const(xk), vy_raw = iv_const(yk), vz_raw = iv_const(SCALE);
        Iv vr = iv_sqrt(iv_add(iv_add(iv_sq(vx_raw), iv_sq(vy_raw)), iv_const(SCALE)));
        Iv vx = iv_div(vx_raw, vr), vy = iv_div(vy_raw, vr), vz = iv_div(vz_raw, vr);
        Iv dot = iv_add(iv_mul(vx, uLx), iv_mul(vz, uLz));
        Iv tx = iv_sub(vx, iv_mul(dot, uLx));
        Iv ty = vy;
        Iv tz = iv_sub(vz, iv_mul(dot, uLz));
        Iv tn = iv_sqrt(iv_add(iv_add(iv_sq(tx), iv_sq(ty)), iv_sq(tz)));
        if (tn.lo < 10000) continue;
        tx = iv_div(tx, tn); ty = iv_div(ty, tn); tz = iv_div(tz, tn);
        HalfPlane hpR;
        if (make_certified_hp_for_cap(uLx, uLy, uLz, cosD1, sinD1,
                                      (tx.lo + tx.hi)/2, (ty.lo + ty.hi)/2, (tz.lo + tz.hi)/2, &hpR)) {
            np = clip_poly_iv(poly, np, hpR);
            if (np == 0) return 0;
            /* Mirror across x -> -x for B(uR, D1)! Verify independently! */
            HalfPlane hpL = {-hpR.a, hpR.b, hpR.c};
            if (verify_hp_supports_cap(hpL, uRx, uRy, uRz, sinD1)) {
                np = clip_poly_iv(poly, np, hpL);
                if (np == 0) return 0;
            }
        }
    }

    /* Optionally clip against B(pT, D1) for ALL pT in [xT0, xT1] x [yT0, yT1] via
     * the Exact Concave 4-Corner Support Lemma (ZERO r_pT radius inflation!):
     *   f(xT, yT) = <n, (xT, yT, 1)> - ||n||_2 * sin(D1) * sqrt(1 + xT^2 + yT^2)
     * is concave in (xT, yT), so f >= 0 on the entire rectangle iff verify_hp_supports_cap
     * holds at all 4 unit-sphere corners!
     */
    if (use_pT) {
        int64_t xs[2] = {b->xT0, b->xT1}, ys[2] = {b->yT0, b->yT1};
        Iv cx4[4], cy4[4], cz4[4];
        int ci = 0;
        for (int ix = 0; ix < 2; ix++) {
            for (int iy = 0; iy < 2; iy++) {
                Iv rc = iv_sqrt(iv_add(iv_add(iv_sq(iv_const(xs[ix])), iv_sq(iv_const(ys[iy]))), iv_const(SCALE)));
                cx4[ci] = iv_div(iv_const(xs[ix]), rc);
                cy4[ci] = iv_div(iv_const(ys[iy]), rc);
                cz4[ci] = iv_div(iv_const(SCALE), rc);
                ci++;
            }
        }
        /* Use lowest-y corner (xTm, yT0) to generate tight downward tangent directions! */
        int64_t xTm = (b->xT0 + b->xT1) / 2;
        int64_t yTbase = b->yT0;
        Iv rTb = iv_sqrt(iv_add(iv_add(iv_sq(iv_const(xTm)), iv_sq(iv_const(yTbase))), iv_const(SCALE)));
        Iv pTx = iv_div(iv_const(xTm), rTb);
        Iv pTy = iv_div(iv_const(yTbase), rTb);
        Iv pTz = iv_div(iv_const(SCALE), rTb);

        Iv b1n = iv_sqrt(iv_add(iv_sq(pTx), iv_sq(pTz)));
        Iv b1x = iv_div(pTz, b1n), b1y = iv_const(0), b1z = iv_div(iv_neg(pTx), b1n);
        Iv b2x = iv_sub(iv_mul(pTy, b1z), iv_mul(pTz, b1y));
        Iv b2y = iv_sub(iv_mul(pTz, b1x), iv_mul(pTx, b1z));
        Iv b2z = iv_sub(iv_mul(pTx, b1y), iv_mul(pTy, b1x));

        /* 9 tangents across the lower half pointing toward -y and +-x (sec(10 deg)-1 = 1.5%!) */
        int n_pt_tan = 9;
        for (int k = 0; k < n_pt_tan; k++) {
            int64_t ang = -PI_IV.lo + (int64_t)((i128)PI_IV.lo * (2 * k + 1) / (2 * n_pt_tan));
            Iv ca = cos_pt(ang), sa = sin_pt(ang);
            Iv tx = iv_add(iv_mul(ca, b1x), iv_mul(sa, b2x));
            Iv ty = iv_add(iv_mul(ca, b1y), iv_mul(sa, b2y));
            Iv tz = iv_add(iv_mul(ca, b1z), iv_mul(sa, b2z));
            HalfPlane hpT;
            if (make_certified_hp_for_cap(pTx, pTy, pTz, cosD1, sinD1,
                                          (tx.lo + tx.hi)/2, (ty.lo + ty.hi)/2, (tz.lo + tz.hi)/2, &hpT)) {
                /* Exact exponential + binary search for minimal c passing ALL 4 corners! */
                int ok4 = 0;
                int all_ok = 1;
                for (int q = 0; q < 4; q++) {
                    if (!verify_hp_supports_cap(hpT, cx4[q], cy4[q], cz4[q], sinD1)) { all_ok = 0; break; }
                }
                if (all_ok) {
                    ok4 = 1;
                } else {
                    int64_t c_base = hpT.c;
                    int64_t lo_dc = 0, hi_dc = 1000000LL;
                    while (hi_dc <= 2000000000LL) {
                        HalfPlane htest = {hpT.a, hpT.b, c_base + hi_dc};
                        int ok = 1;
                        for (int q = 0; q < 4; q++) {
                            if (!verify_hp_supports_cap(htest, cx4[q], cy4[q], cz4[q], sinD1)) { ok = 0; break; }
                        }
                        if (ok) { ok4 = 1; break; }
                        lo_dc = hi_dc;
                        hi_dc *= 2;
                    }
                    if (ok4) {
                        for (int it = 0; it < 14; it++) {
                            int64_t mid_dc = lo_dc + (hi_dc - lo_dc) / 2;
                            HalfPlane htest = {hpT.a, hpT.b, c_base + mid_dc};
                            int ok = 1;
                            for (int q = 0; q < 4; q++) {
                                if (!verify_hp_supports_cap(htest, cx4[q], cy4[q], cz4[q], sinD1)) { ok = 0; break; }
                            }
                            if (ok) hi_dc = mid_dc;
                            else    lo_dc = mid_dc;
                        }
                        hpT.c = c_base + hi_dc;
                    }
                }
                if (ok4) {
                    int np_before = np;
                    Pt2Iv saved[MAX_POLY];
                    memcpy(saved, poly, (size_t)np * sizeof(Pt2Iv));
                    np = clip_poly_iv(poly, np, hpT);
                    if (np == 0) return 0; /* Certified INFEASIBLE: B(pT, D1) misses strip! */
                    if (out_clipped_pT && (np != np_before || memcmp(saved, poly, (size_t)np * sizeof(Pt2Iv)) != 0)) {
                        *out_clipped_pT = 1;
                    }
                }
            }
        }
    }

    /* Convert 2D interval vertices to certified 3D unit vectors with exact error radius */
    for (int i = 0; i < np; i++) {
        Iv r = iv_sqrt(iv_add(iv_add(iv_sq(poly[i].x), iv_sq(poly[i].y)), iv_const(SCALE)));
        Iv vx = iv_div(poly[i].x, r);
        Iv vy = iv_div(poly[i].y, r);
        Iv vz = iv_div(iv_const(SCALE), r);
        int64_t mx = (vx.lo + vx.hi) / 2;
        int64_t my = (vy.lo + vy.hi) / 2;
        int64_t mz = (vz.lo + vz.hi) / 2;
        int64_t dx = vx.hi - mx + 1;
        int64_t dy = vy.hi - my + 1;
        int64_t dz = vz.hi - mz + 1;
        /* Euclidean error <= sqrt(dx^2 + dy^2 + dz^2) */
        int64_t err = (int64_t)isqrt_ceil_u128((u128)((i128)dx*dx + (i128)dy*dy + (i128)dz*dz));
        V_out[i].x = mx; V_out[i].y = my; V_out[i].z = mz; V_out[i].err = err;
    }
    return np;
}

/* Exact lower bound on 2 * sigma_lb(D, y_B, y_T, x_T) over box b!
 * Recall: sigma_tri(uL, uR, (x, y)) = 2 * atan( |y|*sin(D/2) / (cos(D/2)*sqrt(1 + x^2 + y^2) + 1) )
 *   - Strictly increasing in D and |y|, strictly decreasing in |x|.
 *   - For top triangle: use D0, yT0, and x_upper = min(xT1, x_max_hi(yT0; D1))!
 *   - For bottom triangle: use D0, |yB_hi| = uB0 * yT0, and x_upper = x_max_hi(|yB_hi|; D1)!
 * Returns certified LOWER bound on 2 * sigma_lb (scaled by SCALE).
 */
static int64_t two_sigma_lb(const Box4 *b, int use_xT) {
    Iv halfD0 = iv_make(div_floor_128(b->D0, 2), div_ceil_128(b->D0, 2));
    Iv s0 = iv_sin_0_pi2(halfD0);
    Iv c0 = iv_cos_0_pi2(halfD0);
    Iv D1 = iv_const(b->D1);

    /* Top triangle lower bound */
    Iv xT_lens;
    int64_t xT_hi = SCALE * 2;
    if (lens_xmax_iv(D1, iv_const(b->yT0), &xT_lens)) xT_hi = xT_lens.hi;
    if (use_xT && b->xT1 < xT_hi) xT_hi = b->xT1;
    Iv rT = iv_sqrt(iv_add(iv_add(iv_sq(iv_const(xT_hi)), iv_sq(iv_const(b->yT1))), iv_const(SCALE)));
    Iv denT = iv_add(iv_mul(c0, rT), iv_const(SCALE));
    Iv numT = iv_mul(iv_const(b->yT0), s0);
    Iv aT = atan_nonneg_iv(iv_div(numT, denT));
    int64_t areaT_lo = aT.lo * 2;

    /* Bottom triangle lower bound: |yB| >= uB0 * yT0 */
    int64_t abs_yB_lo = div_floor_128((i128)b->uB0 * b->yT0, SCALE);
    int64_t abs_yB_hi = div_ceil_128((i128)b->uB1 * b->yT1, SCALE);
    int64_t areaB_lo = 0;
    if (abs_yB_lo > 0) {
        Iv xB_lens;
        int64_t xB_hi = SCALE * 2;
        if (lens_xmax_iv(D1, iv_const(abs_yB_lo), &xB_lens)) xB_hi = xB_lens.hi;
        Iv rB = iv_sqrt(iv_add(iv_add(iv_sq(iv_const(xB_hi)), iv_sq(iv_const(abs_yB_hi))), iv_const(SCALE)));
        Iv denB = iv_add(iv_mul(c0, rB), iv_const(SCALE));
        Iv numB = iv_mul(iv_const(abs_yB_lo), s0);
        Iv aB = atan_nonneg_iv(iv_div(numB, denB));
        areaB_lo = aB.lo * 2;
    }
    return 2 * (areaT_lo + areaB_lo);
}

/* Check exact analytic thin-strip kill:
 * If eta = arcsin(yT1) satisfies eta + arcsin(sqrt(3)*sin(eta)) < arccos(1/sqrt(3)) - D1,
 * then EVERY rotation Q(P4) illuminates C, so p_4(C) = 0 identically!
 */
static int is_thin_strip_killed(int64_t D1, int64_t yT1) {
    if (yT1 >= 500000000LL) return 0;
    if (D1 >= ACOS_INV_SQRT3_IV.lo) return 0;
    Iv eta = iv_asin(iv_const(yT1));
    Iv sq3_y = iv_mul(SQRT3_IV, iv_const(yT1));
    if (sq3_y.hi >= SCALE) return 0;
    Iv term2 = iv_asin(sq3_y);
    Iv lhs = iv_add(eta, term2);
    int64_t gap_lo = ACOS_INV_SQRT3_IV.lo - D1;
    return (lhs.hi < gap_lo);
}

/* Exact feasibility check for box b:
 * 1. yT0 > y_max(D1) => infeasible
 * 2. xT0 > x_max(yT0; D1) => infeasible
 * 3. All pairs (pT, pB) in box have <pT, pB> < cos(D1) => infeasible!
 */
static int box_is_infeasible(const Box4 *b) {
    Iv D1 = iv_const(b->D1);
    Iv x_lens_yT0;
    if (!lens_xmax_iv(D1, iv_const(b->yT0), &x_lens_yT0)) return 1;
    if (b->xT0 > x_lens_yT0.hi) return 1;

    /* Check if bottom line yB <= -uB0 * yT0 is reachable from pT in [xT0, xT1] x [yT0, yT1] within angle D1!
     * Maximum dot product <v(xT, yT), v(xB, yB)> over xT in [xT0, xT1], yT in [yT0, yT1], yB in [yB0, yB1], xB in [-aB, aB]:
     * Since yT >= yT0 >= 0 and yB <= yB1 <= 0:
     *   1 + yT*yB <= 1 - yT0*|yB1|!
     *   xT*xB <= xT1 * aB!
     *   sqrt(1 + xT^2 + yT^2) >= sqrt(1 + xT0^2 + yT0^2)
     *   sqrt(1 + xB^2 + yB^2) >= sqrt(1 + yB1^2) (WAIT: xB could be positive, so evaluate exact interval upper bound!)
     * Better: notice the outer polygon check with use_pT=1 ALREADY certifies infeasibility when B(pT, D1+r_pT) misses y=yB1!
     * Here we do a super-fast 1-line check using yB1 = -uB0*yT0 and xB in [0, x_max(yB1; D1)]:
     *   For ANY xT >= 0, xB >= 0, (1 + xT*xB + yT*yB) / (rT * rB) <= (1 + xT1*xB_hi - yT0*|yB1|) / (rT_lo * rB_lo)
     *   Only tight when box is small, so use the exact 1-line Cauchy-Schwarz bound in (x, 1):
     *   <vT, vB> = (xT*xB + 1)/(rT*rB) + (yT*yB)/(rT*rB)
     *   Wait: (xT*xB + 1) <= sqrt(1 + xT^2)*sqrt(1 + xB^2) (Cauchy-Schwarz!),
     *   so <vT, vB> <= cos(atan(yT / sqrt(1 + xT^2)) + atan(|yB| / sqrt(1 + xB^2))).
     *   AND since yT >= yT0, xT <= xT1, |yB| >= |yB1|, xB <= aB:
     *   <vT, vB> <= cos(atan(yT0 / sqrt(1 + xT1^2)) + atan(|yB1| / sqrt(1 + aB^2))).
     *   (This Cauchy-Schwarz bound is used as the exact infeasibility test below.)
     */
    int64_t abs_yB_lo = div_floor_128((i128)b->uB0 * b->yT0, SCALE);
    if (abs_yB_lo > 0) {
        Iv aB_iv;
        if (!lens_xmax_iv(D1, iv_const(abs_yB_lo), &aB_iv)) return 1;
        int64_t xT_cap = i64_min(b->xT1, x_lens_yT0.hi);
        Iv sT = iv_sqrt(iv_add(iv_const(SCALE), iv_sq(iv_const(xT_cap))));
        Iv sB = iv_sqrt(iv_add(iv_const(SCALE), iv_sq(iv_const(aB_iv.hi))));
        Iv angT = atan_nonneg_iv(iv_div(iv_const(b->yT0), sT));
        Iv angB = atan_nonneg_iv(iv_div(iv_const(abs_yB_lo), sB));
        if (angT.lo + angB.lo > b->D1) return 1;
    }
    return 0;
}

/* Global thread-shared work queue and statistics */
#define MAX_INIT_BOXES 65536
static Box4 g_init_boxes[MAX_INIT_BOXES];
static int g_n_init = 0;
static int g_next_idx = 0;
static pthread_mutex_t g_lock = PTHREAD_MUTEX_INITIALIZER;

typedef struct {
    int64_t n_infeas;
    int64_t n_jung;
    int64_t n_thin;
    int64_t n_pass_3p;
    int64_t n_pass_4p;
    int64_t n_fail;
    int64_t max_ratio_num; /* scaled by 10000 */
    int max_depth_seen;
    u128 vol_certified;    /* exact 4D integer volume sum! */
} ThreadStats;

static inline u128 box_vol(const Box4 *b) {
    u128 dD = (u128)(b->D1 - b->D0);
    u128 dy = (u128)(b->yT1 - b->yT0);
    u128 du = (u128)(b->uB1 - b->uB0);
    u128 dx = (u128)(b->xT1 - b->xT0);
    /* Avoid u128 overflow: divide each by 10^3 (wait: exact grid coords are multiples of 1,
     * max side ~ 10^9, product ~ 10^36 < 2^128 = 3.4e38! so the product fits in u128 without scaling.) */
    return dD * dy * du * dx;
}

static void process_box_recursive(const Box4 *b, ThreadStats *st, int max_depth) {
    if (b->depth > st->max_depth_seen) st->max_depth_seen = b->depth;

    /* 1. Jung kill */
    if (b->D1 <= DMIN_JUNG_IV.lo) {
        st->n_jung++;
        st->vol_certified += box_vol(b);
        return;
    }
    /* 2. Feasibility kill */
    if (box_is_infeasible(b)) {
        st->n_infeas++;
        st->vol_certified += box_vol(b);
        return;
    }
    /* 3. Thin-strip analytic kill */
    if (is_thin_strip_killed(b->D1, b->yT1)) {
        st->n_thin++;
        st->vol_certified += box_vol(b);
        return;
    }

    /* 4. Try 3-parameter (x_T-free) outer polygon FIRST (V3 uses x-symmetry -> 2x faster polar integration)! */
    int64_t two_sig_3p = two_sigma_lb(b, 0);
    if (two_sig_3p > 10000) {
        Vert3 V3[MAX_POLY];
        int nv3 = build_outer_verts(b, 0, V3, NULL);
        if (nv3 == 0) {
            st->n_infeas++;
            st->vol_certified += box_vol(b);
            return;
        }
        if (nv3 >= 3) {
            /* Fast heuristic gate (NEVER trusted for certification, ONLY avoids wasting splits!) */
            int64_t h_est = four_pi_p4_ub(V3, nv3, 1, 0, 0, 1);
            if (h_est < (int64_t)((i128)two_sig_3p * 95 / 100)) {
                int max_sp = (b->depth <= 5) ? 200 : ((b->depth <= 10) ? 700 : ((b->depth <= 14) ? 2200 : 5000));
                int64_t ub = four_pi_p4_ub(V3, nv3, 1, max_sp, two_sig_3p, 0);
                if (ub < two_sig_3p) {
                    st->n_pass_3p++;
                    st->vol_certified += box_vol(b);
                    int64_t rat = (int64_t)((i128)ub * 20000 / two_sig_3p);
                    if (rat > st->max_ratio_num) st->max_ratio_num = rat;
                    return;
                }
            }
        }
    }

    /* 5. Try 4-parameter Lambda_1 outer polygon in upper-D / large-(yT+|yB|) region where V3 is tight! */
    int need_4p = (b->D1 > 895000000LL && b->yT1 > 280000000LL &&
                   (b->uB1 > 450000000LL || (i128)b->yT1 * (SCALE + b->uB1) > (i128)700000000LL * SCALE));
    if ((need_4p && (b->D1 - b->D0) <= 15000000LL) || b->depth >= 6) {
        int64_t two_sig_4p = two_sigma_lb(b, 1);
        if (two_sig_4p > 10000) {
            Vert3 V4[MAX_POLY];
            int clipped_pT = 0;
            int nv4 = build_outer_verts(b, 1, V4, &clipped_pT);
            if (nv4 == 0) {
                st->n_infeas++;
                st->vol_certified += box_vol(b);
                return;
            }
            if (nv4 >= 3) {
                int sym4 = !clipped_pT;
                int64_t h_est = four_pi_p4_ub(V4, nv4, sym4, 0, 0, 1);
                if (h_est < (int64_t)((i128)two_sig_4p * 95 / 100)) {
                    int max_sp = (b->depth <= 5) ? 280 : ((b->depth <= 10) ? 900 : ((b->depth <= 14) ? 3000 : 7500));
                    int64_t ub = four_pi_p4_ub(V4, nv4, sym4, max_sp, two_sig_4p, 0);
                    if (ub < two_sig_4p) {
                        st->n_pass_4p++;
                        st->vol_certified += box_vol(b);
                        int64_t rat = (int64_t)((i128)ub * 20000 / two_sig_4p);
                        if (rat > st->max_ratio_num) st->max_ratio_num = rat;
                        return;
                    }
                }
            }
        }
    }

    if (b->depth >= max_depth) {
        st->n_fail++;
        if (st->n_fail <= 5) {
            fprintf(stderr, "  FAIL leaf depth=%d: D=[%lld,%lld] yT=[%lld,%lld] uB=[%lld,%lld] xT=[%lld,%lld]\n",
                    b->depth, (long long)b->D0, (long long)b->D1,
                    (long long)b->yT0, (long long)b->yT1,
                    (long long)b->uB0, (long long)b->uB1,
                    (long long)b->xT0, (long long)b->xT1);
        }
        return;
    }

    /* CRITICAL: If yT0 == 0 (so two_sigma_lb == 0), ALWAYS split yT immediately!
     * Never waste splits on D, uB, or xT while yT touches 0 (reaches thin-strip kill in 5 splits!).
     */
    Box4 c1 = *b, c2 = *b;
    c1.depth = b->depth + 1;
    c2.depth = b->depth + 1;
    if (b->yT0 == 0) {
        int64_t mid = b->yT1 / 2;
        if (mid <= 0) die("yT1 too small");
        c1.yT1 = mid; c2.yT0 = mid;
        process_box_recursive(&c1, st, max_depth);
        process_box_recursive(&c2, st, max_depth);
        return;
    }

    /* Subdivide along weighted widest axis (balanced across D, yT, uB, xT in 4p corner!) */
    int64_t wD = (b->D1 - b->D0) * 18;
    int64_t wy = (b->yT1 - b->yT0) * 10;
    int64_t wu = (b->uB1 - b->uB0) * 7;
    int64_t wx = need_4p ? (b->xT1 - b->xT0) * 5 : 0;

    if (wD >= wy && wD >= wu && wD >= wx) {
        int64_t mid = b->D0 + (b->D1 - b->D0) / 2;
        c1.D1 = mid; c2.D0 = mid;
    } else if (wy >= wu && wy >= wx) {
        int64_t mid = b->yT0 + (b->yT1 - b->yT0) / 2;
        c1.yT1 = mid; c2.yT0 = mid;
    } else if (wu >= wx) {
        int64_t mid = b->uB0 + (b->uB1 - b->uB0) / 2;
        c1.uB1 = mid; c2.uB0 = mid;
    } else {
        int64_t mid = b->xT0 + (b->xT1 - b->xT0) / 2;
        c1.xT1 = mid; c2.xT0 = mid;
    }
    process_box_recursive(&c1, st, max_depth);
    process_box_recursive(&c2, st, max_depth);
}

static int g_done_cnt = 0;

static void *worker_fn(void *arg) {
    ThreadStats *st = (ThreadStats *)arg;
    memset(st, 0, sizeof(*st));
    for (;;) {
        int idx;
        pthread_mutex_lock(&g_lock);
        if (g_next_idx >= g_n_init) {
            pthread_mutex_unlock(&g_lock);
            break;
        }
        idx = g_next_idx++;
        pthread_mutex_unlock(&g_lock);
        process_box_recursive(&g_init_boxes[idx], st, 20);
        pthread_mutex_lock(&g_lock);
        g_done_cnt++;
        if (g_done_cnt % 512 == 0 || g_done_cnt == g_n_init) {
            printf("  progress: %d / %d init boxes done\n", g_done_cnt, g_n_init);
            fflush(stdout);
        }
        pthread_mutex_unlock(&g_lock);
    }
    return NULL;
}

static void print_u128(u128 v) {
    char buf[64];
    int pos = 0;
    if (v == 0) { putchar('0'); return; }
    while (v > 0) { buf[pos++] = (char)('0' + (v % 10)); v /= 10; }
    while (pos > 0) putchar(buf[--pos]);
}

int main(int argc, char **argv) {
    int n_threads = 16;
    if (argc >= 2) n_threads = atoi(argv[1]);
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 64) n_threads = 64;

    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    init_constants();
    init_trig_tables();

    /* Exact root 4D box enclosing ALL valid (D, y_T, u_B, x_T) for D in [D_min_Jung, delta_0]:
     *   D  in [585000000, DELTA0_IV.hi]   (D_min_Jung ~ 585685543, delta_0 ~ 934972613)
     *   yT in [0, 1130000000]             (y_max(delta_0) ~ 1.12202 < 1.13)
     *   uB in [0, 1000000000]             ([0, 1])
     *   xT in [0,  510000000]             (tan(delta_0/2) = 105/208 = 0.504808 < 0.51)
     */
    Box4 root = {
        585000000LL, DELTA0_IV.hi,
        0LL,         1130000000LL,
        0LL,         SCALE,
        0LL,         510000000LL,
        0
    };
    /* Verify root bounds strictly contain valid domain */
    if (root.D0 > DMIN_JUNG_IV.lo) die("root.D0 > DMIN_JUNG_IV.lo");
    if (root.D1 < DELTA0_IV.hi)    die("root.D1 < DELTA0_IV.hi");
    Iv x0_chk;
    if (!lens_xmax_iv(iv_const(DELTA0_IV.hi), iv_const(0), &x0_chk)) die("lens_xmax(0) failed");
    if (root.xT1 < x0_chk.hi)      die("root.xT1 < tan(delta_0/2)");
    Iv y_over_chk;
    if (lens_xmax_iv(iv_const(DELTA0_IV.hi), iv_const(root.yT1), &y_over_chk)) die("root.yT1 not > y_max(delta_0)");

    u128 total_vol = box_vol(&root);

    /* Split root into 32 x 16 x 4 x 4 = 8192 initial work items (largest D first for tight 16-core LPT load balance!) */
    int nD = 32, ny = 16, nu = 4, nx = 4;
    g_n_init = 0;
    for (int iD = nD - 1; iD >= 0; iD--) {
        int64_t d0 = root.D0 + (int64_t)((i128)(root.D1 - root.D0) * iD / nD);
        int64_t d1 = root.D0 + (int64_t)((i128)(root.D1 - root.D0) * (iD + 1) / nD);
        for (int iy = 0; iy < ny; iy++) {
            int64_t y0 = root.yT0 + (int64_t)((i128)(root.yT1 - root.yT0) * iy / ny);
            int64_t y1 = root.yT0 + (int64_t)((i128)(root.yT1 - root.yT0) * (iy + 1) / ny);
            for (int iu = 0; iu < nu; iu++) {
                int64_t u0 = root.uB0 + (int64_t)((i128)(root.uB1 - root.uB0) * iu / nu);
                int64_t u1 = root.uB0 + (int64_t)((i128)(root.uB1 - root.uB0) * (iu + 1) / nu);
                for (int ix = 0; ix < nx; ix++) {
                    int64_t x0 = root.xT0 + (int64_t)((i128)(root.xT1 - root.xT0) * ix / nx);
                    int64_t x1 = root.xT0 + (int64_t)((i128)(root.xT1 - root.xT0) * (ix + 1) / nx);
                    Box4 b = {d0, d1, y0, y1, u0, u1, x0, x1, 0};
                    g_init_boxes[g_n_init++] = b;
                }
            }
        }
    }

    printf("Launching Branch A exact integer-interval certifier (%d init boxes, %d threads)...\n",
           g_n_init, n_threads);
    fflush(stdout);

    pthread_t th[64];
    ThreadStats stats[64];
    for (int t = 0; t < n_threads; t++) {
        pthread_create(&th[t], NULL, worker_fn, &stats[t]);
    }
    ThreadStats tot;
    memset(&tot, 0, sizeof(tot));
    for (int t = 0; t < n_threads; t++) {
        pthread_join(th[t], NULL);
        tot.n_infeas += stats[t].n_infeas;
        tot.n_jung   += stats[t].n_jung;
        tot.n_thin   += stats[t].n_thin;
        tot.n_pass_3p += stats[t].n_pass_3p;
        tot.n_pass_4p += stats[t].n_pass_4p;
        tot.n_fail   += stats[t].n_fail;
        tot.vol_certified += stats[t].vol_certified;
        if (stats[t].max_ratio_num > tot.max_ratio_num) tot.max_ratio_num = stats[t].max_ratio_num;
        if (stats[t].max_depth_seen > tot.max_depth_seen) tot.max_depth_seen = stats[t].max_depth_seen;
    }

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    int64_t elapsed_ms = (int64_t)(ts1.tv_sec - ts0.tv_sec) * 1000LL + (int64_t)(ts1.tv_nsec - ts0.tv_nsec) / 1000000LL;

    printf("\n=== BRANCH A CERTIFICATION SUMMARY ===\n");
    printf("  Jung killed:       %lld\n", (long long)tot.n_jung);
    printf("  Infeasible killed: %lld\n", (long long)tot.n_infeas);
    printf("  Thin-strip killed: %lld\n", (long long)tot.n_thin);
    printf("  Pass (3-param):    %lld\n", (long long)tot.n_pass_3p);
    printf("  Pass (4-param):    %lld\n", (long long)tot.n_pass_4p);
    printf("  FAILURES:          %lld\n", (long long)tot.n_fail);
    printf("  Max depth:         %d\n", tot.max_depth_seen);
    printf("  Max certified ratio 4pi*p4/sigma_lb <= %lld.%04lld (< 2.0000)\n",
           (long long)(tot.max_ratio_num / 10000), (long long)(tot.max_ratio_num % 10000));
    printf("  Total 4D vol:      "); print_u128(total_vol); putchar('\n');
    printf("  Certified 4D vol:  "); print_u128(tot.vol_certified); putchar('\n');
    printf("  Volume conserved:  %s\n", (tot.vol_certified == total_vol) ? "EXACT TRUE" : "MISMATCH");
    printf("  Elapsed:           %lld.%03lld s\n", (long long)(elapsed_ms / 1000), (long long)(elapsed_ms % 1000));

    if (tot.n_fail != 0 || tot.vol_certified != total_vol) {
        printf("BRANCH A STATUS: FAILED\n");
        return 1;
    }
    printf("BRANCH A STATUS: VERIFIED PASS (ZERO FLOAT TRUST)\n");
    return 0;
}
