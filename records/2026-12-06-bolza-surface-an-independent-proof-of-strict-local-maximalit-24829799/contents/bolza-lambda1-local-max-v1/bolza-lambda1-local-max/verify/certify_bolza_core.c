/*
 * Zero-Float Pure-Integer Fixed-Point Interval Certifier for the Bolza Surface
 * Strict Local Maximality Proof (Scale S = 2^56, 256-bit exact mul/div/isqrt).
 *
 * Pure-integer fixed-point arithmetic only (no floating-point types or -lm).
 * Every arithmetic operation is outward-rounded with exact integer floor/ceil
 * and explicit overflow guards.
 *
 * Compile:
 *   clang -O3 -std=c99 -Wall -Wextra -Werror certify_bolza_core.c -o certify_bolza_core
 *
 * Usage:
 *   ./certify_bolza_core <cert_txt_file> [N_pou] [N_ov_x] [N_ov_y] [N_quad]
 *
 * Outputs exact integer interval bounds [lo, hi] representing [lo / 2^56, hi / 2^56].
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

#define SHIFT 56
#define SCALE ((i128)1 << SHIFT)
#define MAX_SAFE_I128 ((i128)1 << 118)

typedef struct {
    i128 lo;
    i128 hi;
} Iv;

static void die(const char *msg) {
    fprintf(stderr, "FATAL ERROR: %s\n", msg);
    exit(99);
}

static void check_range(i128 x) {
    if (x > MAX_SAFE_I128 || x < -MAX_SAFE_I128) {
        die("i128 fixed-point overflow");
    }
}

static void check_iv(Iv a) {
    if (a.lo > a.hi) die("inverted interval lo > hi");
    check_range(a.lo);
    check_range(a.hi);
}

static Iv iv_make(i128 lo, i128 hi) {
    Iv r = {lo, hi};
    check_iv(r);
    return r;
}

static Iv iv_from_int(int64_t n) {
    i128 v = (i128)n << SHIFT;
    return iv_make(v, v);
}

static Iv iv_from_rat(int64_t p, int64_t q);

static Iv iv_add(Iv a, Iv b) {
    return iv_make(a.lo + b.lo, a.hi + b.hi);
}

static Iv iv_sub(Iv a, Iv b) {
    return iv_make(a.lo - b.hi, a.hi - b.lo);
}

static Iv iv_neg(Iv a) {
    return iv_make(-a.hi, -a.lo);
}

static Iv iv_hull(Iv a, Iv b) {
    i128 lo = a.lo < b.lo ? a.lo : b.lo;
    i128 hi = a.hi > b.hi ? a.hi : b.hi;
    return iv_make(lo, hi);
}

static i128 i128_abs(i128 x) {
    return x < 0 ? -x : x;
}

static i128 iv_abs_max_i128(Iv a) {
    i128 u = i128_abs(a.lo);
    i128 v = i128_abs(a.hi);
    return u > v ? u : v;
}

static Iv iv_abs_max(Iv a) {
    i128 m = iv_abs_max_i128(a);
    return iv_make(m, m);
}

/*
 * Exact 256-bit unsigned multiplication of u128 a and u128 b,
 * returning (hi128, lo128) such that a * b = hi128 * 2^128 + lo128.
 */
static void u128_mul_256(u128 a, u128 b, u128 *out_hi, u128 *out_lo) {
    uint64_t a0 = (uint64_t)a;
    uint64_t a1 = (uint64_t)(a >> 64);
    uint64_t b0 = (uint64_t)b;
    uint64_t b1 = (uint64_t)(b >> 64);

    u128 p00 = (u128)a0 * b0;
    u128 p01 = (u128)a0 * b1;
    u128 p10 = (u128)a1 * b0;
    u128 p11 = (u128)a1 * b1;

    u128 mid = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
    *out_lo = ((u128)(uint64_t)p00) | (mid << 64);
    *out_hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
}

/* Exact floor((a * b) / 2^SHIFT) and ceil((a * b) / 2^SHIFT) for signed i128 a, b. */
static void mul_scale_bounds(i128 a, i128 b, i128 *out_fl, i128 *out_cl) {
    if (a == 0 || b == 0) {
        *out_fl = 0;
        *out_cl = 0;
        return;
    }
    int neg = ((a < 0) ^ (b < 0));
    u128 ua = (u128)(a < 0 ? -a : a);
    u128 ub = (u128)(b < 0 ? -b : b);
    u128 hi, lo;
    u128_mul_256(ua, ub, &hi, &lo);
    /* Shift right by SHIFT = 56: result fits in u128 iff hi < 2^56. */
    if (hi >= ((u128)1 << (SHIFT - 4))) {
        die("256-bit multiplication overflow after shift");
    }
    u128 q = (hi << (128 - SHIFT)) | (lo >> SHIFT);
    u128 rem = lo & (((u128)1 << SHIFT) - 1);
    if (!neg) {
        *out_fl = (i128)q;
        *out_cl = (i128)(q + (rem != 0 ? 1 : 0));
    } else {
        *out_cl = -(i128)q;
        *out_fl = -(i128)(q + (rem != 0 ? 1 : 0));
    }
}

static Iv iv_mul(Iv a, Iv b) {
    i128 fl[4], cl[4];
    mul_scale_bounds(a.lo, b.lo, &fl[0], &cl[0]);
    mul_scale_bounds(a.lo, b.hi, &fl[1], &cl[1]);
    mul_scale_bounds(a.hi, b.lo, &fl[2], &cl[2]);
    mul_scale_bounds(a.hi, b.hi, &fl[3], &cl[3]);
    i128 lo = fl[0], hi = cl[0];
    for (int k = 1; k < 4; k++) {
        if (fl[k] < lo) lo = fl[k];
        if (cl[k] > hi) hi = cl[k];
    }
    return iv_make(lo, hi);
}

static Iv iv_mul_int(Iv a, int64_t n) {
    if (n >= 0) return iv_make(a.lo * n, a.hi * n);
    return iv_make(a.hi * n, a.lo * n);
}

static Iv iv_div_int(Iv a, int64_t n) {
    if (n == 0) die("division by zero int");
    if (n < 0) {
        a = iv_neg(a);
        n = -n;
    }
    /* Floor(a.lo / n), Ceil(a.hi / n) */
    i128 lo = a.lo >= 0 ? (a.lo / n) : -(((-a.lo) + n - 1) / n);
    i128 hi = a.hi >= 0 ? ((a.hi + n - 1) / n) : -((-a.hi) / n);
    return iv_make(lo, hi);
}

static Iv iv_sqr(Iv a) {
    if (a.lo <= 0 && a.hi >= 0) {
        i128 m = iv_abs_max_i128(a);
        i128 fl, cl;
        mul_scale_bounds(m, m, &fl, &cl);
        return iv_make(0, cl);
    }
    return iv_mul(a, a);
}

/*
 * Exact unsigned 256-bit / 128-bit division:
 * computes q = floor((num_hi * 2^128 + num_lo) / den), rem = remainder.
 * Requires num_hi < den (guaranteed when quotient < 2^128).
 */
static void u256_div_u128(u128 num_hi, u128 num_lo, u128 den, u128 *out_q, u128 *out_rem) {
    if (den == 0) die("division by zero");
    if (num_hi >= den) die("u256_div_u128 quotient overflow");
    u128 rem = num_hi;
    u128 q = 0;
    for (int bit = 127; bit >= 0; bit--) {
        int carry = (int)(rem >> 127);
        rem = (rem << 1) | ((num_lo >> bit) & 1);
        q <<= 1;
        if (carry || rem >= den) {
            rem -= den;
            q |= 1;
        }
    }
    *out_q = q;
    *out_rem = rem;
}

/* Exact floor((a * 2^SHIFT) / b) and ceil((a * 2^SHIFT) / b). */
static void div_scale_bounds(i128 a, i128 b, i128 *out_fl, i128 *out_cl) {
    if (b == 0) die("division by zero in div_scale_bounds");
    if (a == 0) {
        *out_fl = 0;
        *out_cl = 0;
        return;
    }
    int neg = ((a < 0) ^ (b < 0));
    u128 ua = (u128)(a < 0 ? -a : a);
    u128 ub = (u128)(b < 0 ? -b : b);
    /* Numerator = ua << SHIFT */
    u128 num_hi = ua >> (128 - SHIFT);
    u128 num_lo = ua << SHIFT;
    u128 q, rem;
    u256_div_u128(num_hi, num_lo, ub, &q, &rem);
    if (q > (u128)MAX_SAFE_I128) die("division overflow");
    if (!neg) {
        *out_fl = (i128)q;
        *out_cl = (i128)(q + (rem != 0 ? 1 : 0));
    } else {
        *out_cl = -(i128)q;
        *out_fl = -(i128)(q + (rem != 0 ? 1 : 0));
    }
}

static Iv iv_from_rat(int64_t p, int64_t q) {
    i128 fl, cl;
    div_scale_bounds((i128)p, (i128)q, &fl, &cl);
    return iv_make(fl, cl);
}

static Iv iv_div(Iv a, Iv b) {
    if (b.lo <= 0 && b.hi >= 0) die("interval division straddles zero");
    i128 fl[4], cl[4];
    div_scale_bounds(a.lo, b.lo, &fl[0], &cl[0]);
    div_scale_bounds(a.lo, b.hi, &fl[1], &cl[1]);
    div_scale_bounds(a.hi, b.lo, &fl[2], &cl[2]);
    div_scale_bounds(a.hi, b.hi, &fl[3], &cl[3]);
    i128 lo = fl[0], hi = cl[0];
    for (int k = 1; k < 4; k++) {
        if (fl[k] < lo) lo = fl[k];
        if (cl[k] > hi) hi = cl[k];
    }
    return iv_make(lo, hi);
}

static Iv iv_inv(Iv b) {
    return iv_div(iv_from_int(1), b);
}

/*
 * Exact integer sqrt of a 256-bit number N = (hi * 2^128 + lo) where N = ux << SHIFT.
 * Returns floor(sqrt(N)) and exact boolean indicating whether N was a perfect square.
 * Verified by exact 256-bit inequality r^2 <= N < (r+1)^2!
 */
static i128 isqrt_scaled(i128 x, int ceil_mode) {
    if (x < 0) die("sqrt of negative interval endpoint");
    if (x == 0) return 0;
    u128 ux = (u128)x;
    u128 n_hi = ux >> (128 - SHIFT);
    u128 n_lo = ux << SHIFT;
    /* Binary search in [0, 2^95] (since ux < 2^118 => ux * 2^56 < 2^174 => sqrt < 2^87). */
    u128 lo = 0;
    u128 hi = ((u128)1 << 92);
    while (lo < hi) {
        u128 mid = lo + ((hi - lo + 1) >> 1);
        u128 sq_hi, sq_lo;
        u128_mul_256(mid, mid, &sq_hi, &sq_lo);
        if (sq_hi < n_hi || (sq_hi == n_hi && sq_lo <= n_lo)) {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    u128 sq_hi, sq_lo;
    u128_mul_256(lo, lo, &sq_hi, &sq_lo);
    int exact = (sq_hi == n_hi && sq_lo == n_lo);
    /* Self-check r^2 <= N < (r+1)^2: */
    u128 sq2_hi, sq2_lo;
    u128_mul_256(lo + 1, lo + 1, &sq2_hi, &sq2_lo);
    if (sq_hi > n_hi || (sq_hi == n_hi && sq_lo > n_lo)) die("isqrt lower check failed");
    if (sq2_hi < n_hi || (sq2_hi == n_hi && sq2_lo <= n_lo)) die("isqrt upper check failed");
    if (ceil_mode && !exact) return (i128)(lo + 1);
    return (i128)lo;
}

static Iv iv_sqrt(Iv a) {
    if (a.lo < 0) die("iv_sqrt of negative interval");
    return iv_make(isqrt_scaled(a.lo, 0), isqrt_scaled(a.hi, 1));
}

/* Parse exact decimal string (possibly with e-XX) into outward-rounded Iv at scale 2^SHIFT! */
static Iv iv_from_dec_str(const char *s) {
    /* Strip leading whitespace */
    while (*s == ' ' || *s == '\t' || *s == '\n' || *s == '\r') s++;
    int neg = 0;
    if (*s == '-') { neg = 1; s++; }
    else if (*s == '+') { s++; }
    /* Check rational p/q */
    const char *slash = strchr(s, '/');
    if (slash) {
        int64_t p = strtoll(s, NULL, 10);
        int64_t q = strtoll(slash + 1, NULL, 10);
        if (neg) p = -p;
        return iv_from_rat(p, q);
    }
    /* Read up to 24 significant decimal digits into u128 mantissa + base-10 exponent */
    u128 mant = 0;
    int exp10 = 0;
    int seen_dot = 0;
    int sig = 0;
    int truncated = 0;
    while (*s && *s != 'e' && *s != 'E' && *s != ' ' && *s != '\n' && *s != '\r') {
        if (*s == '.') {
            seen_dot = 1;
        } else if (*s >= '0' && *s <= '9') {
            int d = *s - '0';
            if (sig < 26) {
                mant = mant * 10 + (u128)d;
                if (mant != 0) sig++;
                if (seen_dot) exp10--;
            } else {
                if (d != 0) truncated = 1;
                if (!seen_dot) exp10++;
            }
        } else {
            die("invalid character in decimal string");
        }
        s++;
    }
    if (*s == 'e' || *s == 'E') {
        exp10 += (int)strtol(s + 1, NULL, 10);
    }
    if (mant == 0 && !truncated) return iv_from_int(0);
    /* Exact interval [mant_lo, mant_hi] * 10^exp10: */
    u128 m_lo = mant;
    u128 m_hi = mant + (truncated ? 1 : 0);
    /* Multiply/divide by 10^|exp10| into scale 2^SHIFT: */
    /* Represent value = m * 2^SHIFT * 10^exp10. */
    if (exp10 >= 0) {
        u128 p10 = 1;
        for (int k = 0; k < exp10; k++) p10 *= 10;
        i128 lo = (i128)((m_lo * p10) << SHIFT);
        i128 hi = (i128)((m_hi * p10) << SHIFT);
        return neg ? iv_make(-hi, -lo) : iv_make(lo, hi);
    } else {
        int e = -exp10;
        /* If e > 36, divide iteratively by 10^18 keeping outward rounding! */
        u128 cur_lo_hi = m_lo >> (128 - SHIFT), cur_lo_lo = m_lo << SHIFT;
        u128 cur_hi_hi = m_hi >> (128 - SHIFT), cur_hi_lo = m_hi << SHIFT;
        /* Actually simpler: divide by 10^min(e, 18) repeatedly using u256_div_u128! */
        while (e > 0) {
            int step = e > 18 ? 18 : e;
            u128 d10 = 1;
            for (int k = 0; k < step; k++) d10 *= 10;
            u128 q1, r1, q2, r2;
            u256_div_u128(cur_lo_hi, cur_lo_lo, d10, &q1, &r1);
            u256_div_u128(cur_hi_hi, cur_hi_lo, d10, &q2, &r2);
            if (r2 != 0) q2++;
            cur_lo_hi = 0; cur_lo_lo = q1;
            cur_hi_hi = 0; cur_hi_lo = q2;
            e -= step;
        }
        i128 lo = (i128)cur_lo_lo;
        i128 hi = (i128)cur_hi_lo;
        return neg ? iv_make(-hi, -lo) : iv_make(lo, hi);
    }
}

static void print_i128(i128 x) {
    if (x < 0) {
        putchar('-');
        x = -x;
    }
    char buf[48];
    int len = 0;
    if (x == 0) {
        putchar('0');
        return;
    }
    u128 u = (u128)x;
    while (u > 0) {
        buf[len++] = (char)('0' + (int)(u % 10));
        u /= 10;
    }
    for (int i = len - 1; i >= 0; i--) putchar(buf[i]);
}

static void print_iv_json(const char *key, Iv a, int comma) {
    printf("  \"%s\": [\"", key);
    print_i128(a.lo);
    printf("\", \"");
    print_i128(a.hi);
    printf("\"]%s\n", comma ? "," : "");
}

/* ========================================================================= */
/* Jet2 & Jet3 Arithmetic                                                    */
/* ========================================================================= */

typedef struct { Iv c00, c10, c01, c20, c11, c02; } Jet2;
typedef struct { Iv c00, c10, c01, c20, c11, c02, c30, c21, c12, c03; } Jet3;

static Jet2 j2_const(Iv c) {
    Iv z = iv_from_int(0);
    Jet2 r = {c, z, z, z, z, z};
    return r;
}
static Jet2 j2_var_x(Iv x) {
    Iv z = iv_from_int(0), one = iv_from_int(1);
    Jet2 r = {x, one, z, z, z, z};
    return r;
}
static Jet2 j2_var_y(Iv y) {
    Iv z = iv_from_int(0), one = iv_from_int(1);
    Jet2 r = {y, z, one, z, z, z};
    return r;
}
static Jet2 j2_add(Jet2 a, Jet2 b) {
    Jet2 r = {iv_add(a.c00, b.c00), iv_add(a.c10, b.c10), iv_add(a.c01, b.c01),
              iv_add(a.c20, b.c20), iv_add(a.c11, b.c11), iv_add(a.c02, b.c02)};
    return r;
}
static Jet2 j2_sub(Jet2 a, Jet2 b) {
    Jet2 r = {iv_sub(a.c00, b.c00), iv_sub(a.c10, b.c10), iv_sub(a.c01, b.c01),
              iv_sub(a.c20, b.c20), iv_sub(a.c11, b.c11), iv_sub(a.c02, b.c02)};
    return r;
}
static Jet2 j2_neg(Jet2 a) {
    Jet2 r = {iv_neg(a.c00), iv_neg(a.c10), iv_neg(a.c01),
              iv_neg(a.c20), iv_neg(a.c11), iv_neg(a.c02)};
    return r;
}
static Jet2 j2_add_c(Jet2 a, Iv c) {
    a.c00 = iv_add(a.c00, c);
    return a;
}
static Jet2 j2_scale(Jet2 a, Iv s) {
    Jet2 r = {iv_mul(a.c00, s), iv_mul(a.c10, s), iv_mul(a.c01, s),
              iv_mul(a.c20, s), iv_mul(a.c11, s), iv_mul(a.c02, s)};
    return r;
}
static Jet2 j2_scale_int(Jet2 a, int64_t n) {
    Jet2 r = {iv_mul_int(a.c00, n), iv_mul_int(a.c10, n), iv_mul_int(a.c01, n),
              iv_mul_int(a.c20, n), iv_mul_int(a.c11, n), iv_mul_int(a.c02, n)};
    return r;
}
static Jet2 j2_div_int(Jet2 a, int64_t n) {
    Jet2 r = {iv_div_int(a.c00, n), iv_div_int(a.c10, n), iv_div_int(a.c01, n),
              iv_div_int(a.c20, n), iv_div_int(a.c11, n), iv_div_int(a.c02, n)};
    return r;
}
static Jet2 j2_mul(Jet2 a, Jet2 b) {
    Jet2 r;
    r.c00 = iv_mul(a.c00, b.c00);
    r.c10 = iv_add(iv_mul(a.c00, b.c10), iv_mul(a.c10, b.c00));
    r.c01 = iv_add(iv_mul(a.c00, b.c01), iv_mul(a.c01, b.c00));
    r.c20 = iv_add(iv_add(iv_mul(a.c00, b.c20), iv_mul(a.c10, b.c10)), iv_mul(a.c20, b.c00));
    r.c11 = iv_add(iv_add(iv_mul(a.c00, b.c11), iv_mul(a.c10, b.c01)),
                   iv_add(iv_mul(a.c01, b.c10), iv_mul(a.c11, b.c00)));
    r.c02 = iv_add(iv_add(iv_mul(a.c00, b.c02), iv_mul(a.c01, b.c01)), iv_mul(a.c02, b.c00));
    return r;
}
static Jet2 j2_inv(Jet2 a) {
    Iv inv0 = iv_inv(a.c00);
    Iv z = iv_from_int(0);
    Jet2 d = {z, iv_mul(a.c10, inv0), iv_mul(a.c01, inv0),
              iv_mul(a.c20, inv0), iv_mul(a.c11, inv0), iv_mul(a.c02, inv0)};
    Jet2 d2 = j2_mul(d, d);
    Jet2 r = {inv0, iv_neg(iv_mul(d.c10, inv0)), iv_neg(iv_mul(d.c01, inv0)),
              iv_mul(iv_sub(d2.c20, d.c20), inv0),
              iv_mul(iv_sub(d2.c11, d.c11), inv0),
              iv_mul(iv_sub(d2.c02, d.c02), inv0)};
    return r;
}
static Jet2 j2_div(Jet2 a, Jet2 b) { return j2_mul(a, j2_inv(b)); }
static Jet2 j2_sqrt(Jet2 a) {
    Iv s0 = iv_sqrt(a.c00);
    Iv inv0 = iv_inv(a.c00);
    Iv z = iv_from_int(0);
    Jet2 d = {z, iv_mul(a.c10, inv0), iv_mul(a.c01, inv0),
              iv_mul(a.c20, inv0), iv_mul(a.c11, inv0), iv_mul(a.c02, inv0)};
    Jet2 d2 = j2_mul(d, d);
    Jet2 r = {
        s0,
        iv_mul(s0, iv_div_int(d.c10, 2)),
        iv_mul(s0, iv_div_int(d.c01, 2)),
        iv_mul(s0, iv_sub(iv_div_int(d.c20, 2), iv_div_int(d2.c20, 8))),
        iv_mul(s0, iv_sub(iv_div_int(d.c11, 2), iv_div_int(d2.c11, 8))),
        iv_mul(s0, iv_sub(iv_div_int(d.c02, 2), iv_div_int(d2.c02, 8))),
    };
    return r;
}

static Jet3 j3_const(Iv c) {
    Iv z = iv_from_int(0);
    Jet3 r = {c, z, z, z, z, z, z, z, z, z};
    return r;
}
static Jet3 j3_var_x(Iv x) {
    Iv z = iv_from_int(0), one = iv_from_int(1);
    Jet3 r = {x, one, z, z, z, z, z, z, z, z};
    return r;
}
static Jet3 j3_var_y(Iv y) {
    Iv z = iv_from_int(0), one = iv_from_int(1);
    Jet3 r = {y, z, one, z, z, z, z, z, z, z};
    return r;
}
static Jet3 j3_add(Jet3 a, Jet3 b) {
    Jet3 r = {iv_add(a.c00, b.c00), iv_add(a.c10, b.c10), iv_add(a.c01, b.c01),
              iv_add(a.c20, b.c20), iv_add(a.c11, b.c11), iv_add(a.c02, b.c02),
              iv_add(a.c30, b.c30), iv_add(a.c21, b.c21), iv_add(a.c12, b.c12), iv_add(a.c03, b.c03)};
    return r;
}
static Jet3 j3_sub(Jet3 a, Jet3 b) {
    Jet3 r = {iv_sub(a.c00, b.c00), iv_sub(a.c10, b.c10), iv_sub(a.c01, b.c01),
              iv_sub(a.c20, b.c20), iv_sub(a.c11, b.c11), iv_sub(a.c02, b.c02),
              iv_sub(a.c30, b.c30), iv_sub(a.c21, b.c21), iv_sub(a.c12, b.c12), iv_sub(a.c03, b.c03)};
    return r;
}
static Jet3 j3_neg(Jet3 a) {
    Jet3 r = {iv_neg(a.c00), iv_neg(a.c10), iv_neg(a.c01), iv_neg(a.c20), iv_neg(a.c11),
              iv_neg(a.c02), iv_neg(a.c30), iv_neg(a.c21), iv_neg(a.c12), iv_neg(a.c03)};
    return r;
}
static Jet3 j3_add_c(Jet3 a, Iv c) { a.c00 = iv_add(a.c00, c); return a; }
static Jet3 j3_scale(Jet3 a, Iv s) {
    Jet3 r = {iv_mul(a.c00, s), iv_mul(a.c10, s), iv_mul(a.c01, s),
              iv_mul(a.c20, s), iv_mul(a.c11, s), iv_mul(a.c02, s),
              iv_mul(a.c30, s), iv_mul(a.c21, s), iv_mul(a.c12, s), iv_mul(a.c03, s)};
    return r;
}
static Jet3 j3_mul(Jet3 a, Jet3 b) {
    Jet3 r;
    r.c00 = iv_mul(a.c00, b.c00);
    r.c10 = iv_add(iv_mul(a.c00, b.c10), iv_mul(a.c10, b.c00));
    r.c01 = iv_add(iv_mul(a.c00, b.c01), iv_mul(a.c01, b.c00));
    r.c20 = iv_add(iv_add(iv_mul(a.c00, b.c20), iv_mul(a.c10, b.c10)), iv_mul(a.c20, b.c00));
    r.c11 = iv_add(iv_add(iv_mul(a.c00, b.c11), iv_mul(a.c10, b.c01)),
                   iv_add(iv_mul(a.c01, b.c10), iv_mul(a.c11, b.c00)));
    r.c02 = iv_add(iv_add(iv_mul(a.c00, b.c02), iv_mul(a.c01, b.c01)), iv_mul(a.c02, b.c00));
    r.c30 = iv_add(iv_add(iv_mul(a.c00, b.c30), iv_mul(a.c10, b.c20)),
                   iv_add(iv_mul(a.c20, b.c10), iv_mul(a.c30, b.c00)));
    r.c21 = iv_add(iv_add(iv_add(iv_mul(a.c00, b.c21), iv_mul(a.c10, b.c11)),
                          iv_add(iv_mul(a.c01, b.c20), iv_mul(a.c20, b.c01))),
                   iv_add(iv_mul(a.c11, b.c10), iv_mul(a.c21, b.c00)));
    r.c12 = iv_add(iv_add(iv_add(iv_mul(a.c00, b.c12), iv_mul(a.c10, b.c02)),
                          iv_add(iv_mul(a.c01, b.c11), iv_mul(a.c11, b.c01))),
                   iv_add(iv_mul(a.c02, b.c10), iv_mul(a.c12, b.c00)));
    r.c03 = iv_add(iv_add(iv_mul(a.c00, b.c03), iv_mul(a.c01, b.c02)),
                   iv_add(iv_mul(a.c02, b.c01), iv_mul(a.c03, b.c00)));
    return r;
}
static Jet3 j3_inv(Jet3 a) {
    Iv inv0 = iv_inv(a.c00);
    Iv z = iv_from_int(0);
    Jet3 d = {z, iv_mul(a.c10, inv0), iv_mul(a.c01, inv0),
              iv_mul(a.c20, inv0), iv_mul(a.c11, inv0), iv_mul(a.c02, inv0),
              iv_mul(a.c30, inv0), iv_mul(a.c21, inv0), iv_mul(a.c12, inv0), iv_mul(a.c03, inv0)};
    Jet3 d2 = j3_mul(d, d);
    Jet3 d3 = j3_mul(d2, d);
    Jet3 one = j3_const(iv_from_int(1));
    Jet3 res = j3_sub(j3_add(j3_sub(one, d), d2), d3);
    return j3_scale(res, inv0);
}

/* ========================================================================= */
/* Certificate Structure & Fast Univariate / Holomorphic-Binomial Evaluators */
/* ========================================================================= */

#define MAX_MODES 64
#define MAX_NRAD  40
#define MAX_M     64

typedef struct {
    int M_ang, N_rad, N_Q;
    Iv tau_in, tau_out;
    /* T1u */
    Iv lam1;
    int n3_T, n1_T;
    int m3_T[MAX_MODES], m1_T[MAX_MODES];
    Iv c_T1u[MAX_MODES];
    Iv a_T1u_3[MAX_MODES][MAX_NRAD + 2];
    Iv a_T1u_1[MAX_MODES][MAX_NRAD + 2];
    /* rho4D */
    Iv lam2;
    int n01_4, n23_4;
    int m01_4[MAX_MODES], m23_4[MAX_MODES];
    Iv c_4D[MAX_MODES];
    Iv a_4D_01[MAX_MODES][MAX_NRAD + 2];
    Iv a_4D_23[MAX_MODES][MAX_NRAD + 2];
    /* Eg */
    Iv lam3;
    int n1_E, n2_E;
    int m1_E[MAX_MODES], m2_E[MAX_MODES];
    Iv c_Eg[MAX_MODES];
    Iv a_Eg_1[MAX_MODES][MAX_NRAD + 2];
    Iv a_Eg_2[MAX_MODES][MAX_NRAD + 2];
    /* Q_minus */
    int n3_Q, n1_Q;
    int m3_Q[MAX_MODES], m1_Q[MAX_MODES];
    Iv c_Q[MAX_MODES];
} Cert;

static void compute_radial_poly(Iv lam, int m, int N_rad, Iv *a) {
    a[0] = iv_from_int(1);
    for (int n = 0; n <= N_rad; n++) {
        Iv term1 = iv_mul(iv_sub(iv_from_int(2 * n * (m + n)), lam), a[n]);
        Iv num = term1;
        if (n >= 1) {
            Iv term2 = iv_mul_int(a[n - 1], (int64_t)(n - 1) * (m + n - 1));
            num = iv_sub(num, term2);
        }
        a[n + 1] = iv_div_int(num, (int64_t)(n + 1) * (m + n + 1));
    }
}

static void load_cert_txt(const char *path, Cert *C) {
    FILE *fp = fopen(path, "r");
    if (!fp) die("cannot open cert_txt file");
    char tok[128];
    if (fscanf(fp, "%d %d %d", &C->M_ang, &C->N_rad, &C->N_Q) != 3) die("parse header");
    if (fscanf(fp, "%127s", tok) != 1) die("parse tau_in"); C->tau_in = iv_from_dec_str(tok);
    if (fscanf(fp, "%127s", tok) != 1) die("parse tau_out"); C->tau_out = iv_from_dec_str(tok);

    /* T1u */
    if (fscanf(fp, "%127s %d %d", tok, &C->n3_T, &C->n1_T) != 3) die("parse T1u hdr");
    if (C->n3_T < 0 || C->n1_T < 0 || C->n3_T + C->n1_T > MAX_MODES) die("T1u mode count");
    C->lam1 = iv_from_dec_str(tok);
    for (int i = 0; i < C->n3_T; i++) {
        if (fscanf(fp, "%d", &C->m3_T[i]) != 1) die("m3_T");
        if (C->m3_T[i] < 0 || C->m3_T[i] > C->M_ang || (C->m3_T[i] % 8) != 0) die("D8 congruence failed: T1u.m3");
    }
    for (int i = 0; i < C->n1_T; i++) {
        if (fscanf(fp, "%d", &C->m1_T[i]) != 1) die("m1_T");
        if (C->m1_T[i] < 0 || C->m1_T[i] > C->M_ang || (C->m1_T[i] % 4) != 2) die("D8 congruence failed: T1u.m1");
    }
    for (int i = 0; i < C->n3_T + C->n1_T; i++) {
        if (fscanf(fp, "%127s", tok) != 1) die("c_T1u");
        C->c_T1u[i] = iv_from_dec_str(tok);
    }
    for (int i = 0; i < C->n3_T; i++) compute_radial_poly(C->lam1, C->m3_T[i], C->N_rad, C->a_T1u_3[i]);
    for (int i = 0; i < C->n1_T; i++) compute_radial_poly(C->lam1, C->m1_T[i], C->N_rad, C->a_T1u_1[i]);

    /* rho4D */
    if (fscanf(fp, "%127s %d %d", tok, &C->n01_4, &C->n23_4) != 3) die("parse 4D hdr");
    if (C->n01_4 < 0 || C->n23_4 < 0 || C->n01_4 + C->n23_4 > MAX_MODES) die("4D mode count");
    C->lam2 = iv_from_dec_str(tok);
    for (int i = 0; i < C->n01_4; i++) {
        if (fscanf(fp, "%d", &C->m01_4[i]) != 1) die("m01_4");
        int r = C->m01_4[i] % 8;
        if (C->m01_4[i] < 0 || C->m01_4[i] > C->M_ang || (r != 1 && r != 7)) die("D8 congruence failed: rho4D.m01");
    }
    for (int i = 0; i < C->n23_4; i++) {
        if (fscanf(fp, "%d", &C->m23_4[i]) != 1) die("m23_4");
        int r = C->m23_4[i] % 8;
        if (C->m23_4[i] < 0 || C->m23_4[i] > C->M_ang || (r != 3 && r != 5)) die("D8 congruence failed: rho4D.m23");
    }
    for (int i = 0; i < C->n01_4 + C->n23_4; i++) {
        if (fscanf(fp, "%127s", tok) != 1) die("c_4D");
        C->c_4D[i] = iv_from_dec_str(tok);
    }
    for (int i = 0; i < C->n01_4; i++) compute_radial_poly(C->lam2, C->m01_4[i], C->N_rad, C->a_4D_01[i]);
    for (int i = 0; i < C->n23_4; i++) compute_radial_poly(C->lam2, C->m23_4[i], C->N_rad, C->a_4D_23[i]);

    /* Eg */
    if (fscanf(fp, "%127s %d %d", tok, &C->n1_E, &C->n2_E) != 3) die("parse Eg hdr");
    if (C->n1_E < 0 || C->n2_E < 0 || C->n1_E + C->n2_E > MAX_MODES) die("Eg mode count");
    C->lam3 = iv_from_dec_str(tok);
    for (int i = 0; i < C->n1_E; i++) {
        if (fscanf(fp, "%d", &C->m1_E[i]) != 1) die("m1_E");
        if (C->m1_E[i] < 0 || C->m1_E[i] > C->M_ang || (C->m1_E[i] % 8) != 0) die("D8 congruence failed: Eg.m1");
    }
    for (int i = 0; i < C->n2_E; i++) {
        if (fscanf(fp, "%d", &C->m2_E[i]) != 1) die("m2_E");
        if (C->m2_E[i] < 0 || C->m2_E[i] > C->M_ang || (C->m2_E[i] % 8) != 4) die("D8 congruence failed: Eg.m2");
    }
    for (int i = 0; i < C->n1_E + C->n2_E; i++) {
        if (fscanf(fp, "%127s", tok) != 1) die("c_Eg");
        C->c_Eg[i] = iv_from_dec_str(tok);
    }
    for (int i = 0; i < C->n1_E; i++) compute_radial_poly(C->lam3, C->m1_E[i], C->N_rad, C->a_Eg_1[i]);
    for (int i = 0; i < C->n2_E; i++) compute_radial_poly(C->lam3, C->m2_E[i], C->N_rad, C->a_Eg_2[i]);

    /* Q_minus */
    if (fscanf(fp, "%d %d", &C->n3_Q, &C->n1_Q) != 2) die("parse Q hdr");
    if (C->n3_Q < 0 || C->n1_Q < 0 || C->n3_Q + C->n1_Q > MAX_MODES) die("Q mode count");
    for (int i = 0; i < C->n3_Q; i++) {
        if (fscanf(fp, "%d", &C->m3_Q[i]) != 1) die("m3_Q");
        if (C->m3_Q[i] < 0 || C->m3_Q[i] > C->N_Q || (C->m3_Q[i] % 8) != 2) die("D8 congruence failed: Q_minus.n3");
    }
    for (int i = 0; i < C->n1_Q; i++) {
        if (fscanf(fp, "%d", &C->m1_Q[i]) != 1) die("m1_Q");
        if (C->m1_Q[i] < 0 || C->m1_Q[i] > C->N_Q || (C->m1_Q[i] % 4) != 0) die("D8 congruence failed: Q_minus.n1");
    }
    for (int i = 0; i < C->n3_Q + C->n1_Q; i++) {
        if (fscanf(fp, "%127s", tok) != 1) die("c_Q");
        C->c_Q[i] = iv_from_dec_str(tok);
    }
    fclose(fp);
}

/* Precomputed scalar/jet powers for Jet3 */
typedef struct {
    Iv u0;
    Jet3 du, du2, du3;
} UPre3;

typedef struct {
    Iv zr[MAX_M + 2], zi[MAX_M + 2];
    Jet3 dx, dy, dz2_r, dz2_i, dz3_r, dz3_i;
} ZPre3;

static UPre3 pre_u3(Jet3 u) {
    UPre3 p;
    p.u0 = u.c00;
    p.du = u; p.du.c00 = iv_from_int(0);
    p.du2 = j3_mul(p.du, p.du);
    p.du3 = j3_mul(p.du2, p.du);
    return p;
}

static Jet3 eval_rad3(const Iv *a, const UPre3 *up, int N_rad) {
    Iv z0 = iv_from_int(0);
    Iv r0 = a[N_rad], r1 = z0, r2 = z0, r3 = z0;
    Iv u0 = up->u0;
    for (int n = N_rad - 1; n >= 0; n--) {
        r3 = iv_add(iv_mul(r3, u0), r2);
        r2 = iv_add(iv_mul(r2, u0), r1);
        r1 = iv_add(iv_mul(r1, u0), r0);
        r0 = iv_add(iv_mul(r0, u0), a[n]);
    }
    Jet3 res = j3_add(j3_add(j3_scale(up->du, r1), j3_scale(up->du2, r2)), j3_scale(up->du3, r3));
    return j3_add_c(res, r0);
}

static ZPre3 pre_z3(Jet3 jx, Jet3 jy, int max_m) {
    ZPre3 z;
    Iv x0 = jx.c00, y0 = jy.c00;
    z.zr[0] = iv_from_int(1);
    z.zi[0] = iv_from_int(0);
    for (int m = 0; m < max_m; m++) {
        z.zr[m + 1] = iv_sub(iv_mul(z.zr[m], x0), iv_mul(z.zi[m], y0));
        z.zi[m + 1] = iv_add(iv_mul(z.zr[m], y0), iv_mul(z.zi[m], x0));
    }
    z.dx = jx; z.dx.c00 = iv_from_int(0);
    z.dy = jy; z.dy.c00 = iv_from_int(0);
    z.dz2_r = j3_sub(j3_mul(z.dx, z.dx), j3_mul(z.dy, z.dy));
    z.dz2_i = j3_scale(j3_mul(z.dx, z.dy), iv_from_int(2));
    z.dz3_r = j3_sub(j3_mul(z.dz2_r, z.dx), j3_mul(z.dz2_i, z.dy));
    z.dz3_i = j3_add(j3_mul(z.dz2_r, z.dy), j3_mul(z.dz2_i, z.dx));
    return z;
}

static void eval_zpow3(const ZPre3 *zp, int m, Jet3 *out_re, Jet3 *out_im) {
    if (m == 0) {
        *out_re = j3_const(iv_from_int(1));
        *out_im = j3_const(iv_from_int(0));
        return;
    }
    Jet3 re = j3_const(zp->zr[m]);
    Jet3 im = j3_const(zp->zi[m]);
    Iv c1r = iv_mul_int(zp->zr[m - 1], m), c1i = iv_mul_int(zp->zi[m - 1], m);
    re = j3_sub(j3_add(re, j3_scale(zp->dx, c1r)), j3_scale(zp->dy, c1i));
    im = j3_add(j3_add(im, j3_scale(zp->dx, c1i)), j3_scale(zp->dy, c1r));
    if (m >= 2) {
        int64_t b2 = (int64_t)m * (m - 1) / 2;
        Iv c2r = iv_mul_int(zp->zr[m - 2], b2), c2i = iv_mul_int(zp->zi[m - 2], b2);
        re = j3_sub(j3_add(re, j3_scale(zp->dz2_r, c2r)), j3_scale(zp->dz2_i, c2i));
        im = j3_add(j3_add(im, j3_scale(zp->dz2_r, c2i)), j3_scale(zp->dz2_i, c2r));
    }
    if (m >= 3) {
        int64_t b3 = (int64_t)m * (m - 1) * (m - 2) / 6;
        Iv c3r = iv_mul_int(zp->zr[m - 3], b3), c3i = iv_mul_int(zp->zi[m - 3], b3);
        re = j3_sub(j3_add(re, j3_scale(zp->dz3_r, c3r)), j3_scale(zp->dz3_i, c3i));
        im = j3_add(j3_add(im, j3_scale(zp->dz3_r, c3i)), j3_scale(zp->dz3_i, c3r));
    }
    *out_re = re;
    *out_im = im;
}

static void eval_r3_j3(Jet3 jx, Jet3 jy, Iv rm, Jet3 *rx, Jet3 *ry) {
    Iv one = iv_from_int(1);
    Jet3 omrx = j3_add_c(j3_neg(j3_scale(jx, rm)), one);
    Jet3 ry_s = j3_scale(jy, rm);
    Jet3 den2 = j3_add(j3_mul(omrx, omrx), j3_mul(ry_s, ry_s));
    Jet3 invd = j3_inv(den2);
    Jet3 rmx = j3_add_c(j3_neg(jx), rm);
    *rx = j3_mul(j3_add(j3_mul(rmx, omrx), j3_mul(ry_s, jy)), invd);
    *ry = j3_mul(j3_scale(jy, iv_sub(one, iv_mul(rm, rm))), invd);
}

static void eval_T1u_j3(Jet3 jx, Jet3 jy, const Cert *C, Iv w_c, Jet3 out[3]) {
    Jet3 t2 = j3_add(j3_mul(jx, jx), j3_mul(jy, jy));
    UPre3 up = pre_u3(t2);
    ZPre3 zp = pre_z3(jx, jy, C->M_ang);
    Jet3 x2 = j3_scale(j3_add(jx, jy), w_c);
    Jet3 y2 = j3_scale(j3_sub(jx, jy), w_c);
    ZPre3 zp2 = pre_z3(x2, y2, C->M_ang);
    Iv z0 = iv_from_int(0);
    out[0] = j3_const(z0); out[1] = j3_const(z0); out[2] = j3_const(z0);
    for (int j = 0; j < C->n3_T; j++) {
        Jet3 R = eval_rad3(C->a_T1u_3[j], &up, C->N_rad);
        Jet3 re, im; eval_zpow3(&zp, C->m3_T[j], &re, &im);
        out[2] = j3_add(out[2], j3_scale(j3_mul(R, re), C->c_T1u[j]));
    }
    for (int j = 0; j < C->n1_T; j++) {
        Jet3 R = eval_rad3(C->a_T1u_1[j], &up, C->N_rad);
        Iv cj = C->c_T1u[C->n3_T + j];
        Jet3 re1, im1, re2, im2;
        eval_zpow3(&zp, C->m1_T[j], &re1, &im1);
        eval_zpow3(&zp2, C->m1_T[j], &re2, &im2);
        out[0] = j3_add(out[0], j3_scale(j3_mul(R, re1), cj));
        out[1] = j3_add(out[1], j3_scale(j3_mul(R, re2), cj));
    }
}

static void eval_4D_j3(Jet3 jx, Jet3 jy, const Cert *C, Jet3 out[4]) {
    Jet3 t2 = j3_add(j3_mul(jx, jx), j3_mul(jy, jy));
    UPre3 up = pre_u3(t2);
    ZPre3 zp = pre_z3(jx, jy, C->M_ang);
    Iv z0 = iv_from_int(0);
    for (int k = 0; k < 4; k++) out[k] = j3_const(z0);
    for (int j = 0; j < C->n01_4; j++) {
        int m = C->m01_4[j];
        Jet3 R = eval_rad3(C->a_4D_01[j], &up, C->N_rad);
        Iv cj = C->c_4D[j];
        Iv sgn_cj = (m % 8 == 1) ? cj : iv_neg(cj);
        Jet3 re, im; eval_zpow3(&zp, m, &re, &im);
        out[0] = j3_add(out[0], j3_scale(j3_mul(R, re), cj));
        out[1] = j3_add(out[1], j3_scale(j3_mul(R, im), sgn_cj));
    }
    for (int j = 0; j < C->n23_4; j++) {
        int m = C->m23_4[j];
        Jet3 R = eval_rad3(C->a_4D_23[j], &up, C->N_rad);
        Iv cj = C->c_4D[C->n01_4 + j];
        Iv sgn_cj = (m % 8 == 3) ? cj : iv_neg(cj);
        Jet3 re, im; eval_zpow3(&zp, m, &re, &im);
        out[2] = j3_add(out[2], j3_scale(j3_mul(R, re), cj));
        out[3] = j3_add(out[3], j3_scale(j3_mul(R, im), sgn_cj));
    }
}

static void eval_Eg_j3(Jet3 jx, Jet3 jy, const Cert *C, Jet3 out[2]) {
    Jet3 t2 = j3_add(j3_mul(jx, jx), j3_mul(jy, jy));
    UPre3 up = pre_u3(t2);
    ZPre3 zp = pre_z3(jx, jy, C->M_ang);
    Iv z0 = iv_from_int(0);
    out[0] = j3_const(z0); out[1] = j3_const(z0);
    for (int j = 0; j < C->n1_E; j++) {
        Jet3 R = eval_rad3(C->a_Eg_1[j], &up, C->N_rad);
        Jet3 re, im; eval_zpow3(&zp, C->m1_E[j], &re, &im);
        out[0] = j3_add(out[0], j3_scale(j3_mul(R, re), C->c_Eg[j]));
    }
    for (int j = 0; j < C->n2_E; j++) {
        Jet3 R = eval_rad3(C->a_Eg_2[j], &up, C->N_rad);
        Jet3 re, im; eval_zpow3(&zp, C->m2_E[j], &re, &im);
        out[1] = j3_add(out[1], j3_scale(j3_mul(R, re), C->c_Eg[C->n1_E + j]));
    }
}

static void eval_Qm_j3(Jet3 jx, Jet3 jy, const Cert *C, Jet3 qr[3], Jet3 qi[3]) {
    ZPre3 zp = pre_z3(jx, jy, C->N_Q);
    Iv z0 = iv_from_int(0);
    for (int a = 0; a < 3; a++) { qr[a] = j3_const(z0); qi[a] = j3_const(z0); }
    for (int j = 0; j < C->n3_Q; j++) {
        Jet3 re, im; eval_zpow3(&zp, C->m3_Q[j], &re, &im);
        qr[2] = j3_add(qr[2], j3_scale(re, C->c_Q[j]));
        qi[2] = j3_add(qi[2], j3_scale(im, C->c_Q[j]));
    }
    for (int j = 0; j < C->n1_Q; j++) {
        int m = C->m1_Q[j];
        int k = m / 4;
        Iv cj = C->c_Q[C->n3_Q + j];
        Iv sk = (k % 2 == 0) ? cj : iv_neg(cj);
        Jet3 re, im; eval_zpow3(&zp, m, &re, &im);
        qr[0] = j3_add(qr[0], j3_scale(re, cj));
        qi[0] = j3_add(qi[0], j3_scale(im, cj));
        qr[1] = j3_add(qr[1], j3_scale(im, sk));
        qi[1] = j3_sub(qi[1], j3_scale(re, sk));
    }
}

static void j3_enclose_val_grad(Jet3 jm, Jet3 jb, Iv hx, Iv hy, Iv *v_out, Iv *fx_out, Iv *fy_out) {
    Iv U = iv_make(-hx.hi, hx.hi);
    Iv V = iv_make(-hy.hi, hy.hi);
    Iv hx2 = iv_sqr(hx), hy2 = iv_sqr(hy), hxy = iv_mul(hx, hy);
    Iv U2 = iv_make(0, hx2.hi);
    Iv V2 = iv_make(0, hy2.hi);
    Iv UV = iv_make(-hxy.hi, hxy.hi);
    Iv hx3 = iv_mul(hx2, hx), hy3 = iv_mul(hy2, hy);
    Iv hx2y = iv_mul(hx2, hy), hxy2 = iv_mul(hx, hy2);
    Iv U3 = iv_make(-hx3.hi, hx3.hi);
    Iv U2V = iv_make(-hx2y.hi, hx2y.hi);
    Iv UV2 = iv_make(-hxy2.hi, hxy2.hi);
    Iv V3 = iv_make(-hy3.hi, hy3.hi);

    Iv val = jm.c00;
    val = iv_add(val, iv_mul(jm.c10, U));
    val = iv_add(val, iv_mul(jm.c01, V));
    val = iv_add(val, iv_mul(jm.c20, U2));
    val = iv_add(val, iv_mul(jm.c11, UV));
    val = iv_add(val, iv_mul(jm.c02, V2));
    val = iv_add(val, iv_mul(jb.c30, U3));
    val = iv_add(val, iv_mul(jb.c21, U2V));
    val = iv_add(val, iv_mul(jb.c12, UV2));
    val = iv_add(val, iv_mul(jb.c03, V3));

    Iv fx = jm.c10;
    fx = iv_add(fx, iv_mul(iv_mul_int(jm.c20, 2), U));
    fx = iv_add(fx, iv_mul(jm.c11, V));
    fx = iv_add(fx, iv_mul(iv_mul_int(jb.c30, 3), U2));
    fx = iv_add(fx, iv_mul(iv_mul_int(jb.c21, 2), UV));
    fx = iv_add(fx, iv_mul(jb.c12, V2));

    Iv fy = jm.c01;
    fy = iv_add(fy, iv_mul(jm.c11, U));
    fy = iv_add(fy, iv_mul(iv_mul_int(jm.c02, 2), V));
    fy = iv_add(fy, iv_mul(jb.c21, U2));
    fy = iv_add(fy, iv_mul(iv_mul_int(jb.c12, 2), UV));
    fy = iv_add(fy, iv_mul(iv_mul_int(jb.c03, 3), V2));

    *v_out = val; *fx_out = fx; *fy_out = fy;
}

/* ========================================================================= */
/* Phase A: Tight Partition of Unity & 3-Chart Covering on T                 */
/* ========================================================================= */

static Iv p_quintic_val(Iv s) {
    /* p(s) = 1 - s^3 (10 - 15 s + 6 s^2), strictly decreasing on [0, 1] */
    Iv s2 = iv_mul(s, s);
    Iv s3 = iv_mul(s2, s);
    Iv inner = iv_add(iv_sub(iv_from_int(10), iv_mul_int(s, 15)), iv_mul_int(s2, 6));
    return iv_sub(iv_from_int(1), iv_mul(s3, inner));
}

static Iv p_quintic_d1(Iv s) {
    /* p'(s) = -30 s^2 (1-s)^2; strictly decreasing on [0, 1/2], increasing on [1/2, 1]! */
    Iv half = iv_from_rat(1, 2);
    /* Evaluate endpoints + 1/2 if contained! */
    Iv e_lo = iv_mul_int(iv_mul(iv_sqr(iv_make(s.lo, s.lo)), iv_sqr(iv_sub(iv_from_int(1), iv_make(s.lo, s.lo)))), -30);
    Iv e_hi = iv_mul_int(iv_mul(iv_sqr(iv_make(s.hi, s.hi)), iv_sqr(iv_sub(iv_from_int(1), iv_make(s.hi, s.hi)))), -30);
    Iv r = iv_hull(e_lo, e_hi);
    if (s.lo <= half.hi && s.hi >= half.lo) {
        r = iv_hull(r, iv_from_rat(-15, 8));
    }
    return r;
}

static Iv p_quintic_d2(Iv s) {
    /* p''(s) = -60 s (1-s) (1 - 2 s); extrema at s = 1/2 +- 1/(2 sqrt(3)) with values +- 10/sqrt(3)! */
    Iv s3 = iv_sqrt(iv_from_int(3));
    Iv crit1 = iv_sub(iv_from_rat(1, 2), iv_div(iv_from_int(1), iv_mul_int(s3, 2)));
    Iv crit2 = iv_add(iv_from_rat(1, 2), iv_div(iv_from_int(1), iv_mul_int(s3, 2)));
    Iv ext = iv_div(iv_from_int(10), s3);
    /* Helper for point evaluation */
    Iv sl = iv_make(s.lo, s.lo), sh = iv_make(s.hi, s.hi);
    Iv vl = iv_mul_int(iv_mul(iv_mul(sl, iv_sub(iv_from_int(1), sl)), iv_sub(iv_from_int(1), iv_mul_int(sl, 2))), -60);
    Iv vh = iv_mul_int(iv_mul(iv_mul(sh, iv_sub(iv_from_int(1), sh)), iv_sub(iv_from_int(1), iv_mul_int(sh, 2))), -60);
    Iv r = iv_hull(vl, vh);
    if (s.lo <= crit1.hi && s.hi >= crit1.lo) r = iv_hull(r, iv_neg(ext));
    if (s.lo <= crit2.hi && s.hi >= crit2.lo) r = iv_hull(r, ext);
    return r;
}

static Jet2 psi_quintic_j2(Jet2 tau_j, Iv tau_in, Iv tau_out) {
    Iv t0 = tau_j.c00;
    if (t0.hi <= tau_in.lo) return j2_const(iv_from_int(1));
    if (t0.lo >= tau_out.hi) return j2_const(iv_from_int(0));
    Iv inv_w = iv_inv(iv_sub(tau_out, tau_in));
    Iv s_raw = iv_mul(iv_sub(t0, tau_in), inv_w);
    i128 s_lo = s_raw.lo > 0 ? s_raw.lo : 0;
    i128 s_hi = s_raw.hi < SCALE ? s_raw.hi : SCALE;
    if (s_lo > s_hi) s_lo = s_hi;
    Iv s_cl = iv_make(s_lo, s_hi);
    Iv pv_lo = p_quintic_val(iv_make(s_hi, s_hi));
    Iv pv_hi = p_quintic_val(iv_make(s_lo, s_lo));
    Iv pv = iv_make(pv_lo.lo, pv_hi.hi);
    Iv dp = p_quintic_d1(s_cl);
    Iv d2p = p_quintic_d2(s_cl);
    Iv psi1 = iv_mul(dp, inv_w);
    Iv psi2 = iv_mul(d2p, iv_mul(inv_w, inv_w));
    Jet2 res;
    res.c00 = pv;
    res.c10 = iv_mul(psi1, tau_j.c10);
    res.c01 = iv_mul(psi1, tau_j.c01);
    res.c20 = iv_add(iv_mul(psi1, tau_j.c20), iv_mul(iv_div_int(psi2, 2), iv_sqr(tau_j.c10)));
    res.c11 = iv_add(iv_mul(psi1, tau_j.c11), iv_mul(psi2, iv_mul(tau_j.c10, tau_j.c01)));
    res.c02 = iv_add(iv_mul(psi1, tau_j.c02), iv_mul(iv_div_int(psi2, 2), iv_sqr(tau_j.c01)));
    return res;
}

static Jet2 tau_j2(Jet2 jx, Jet2 jy, Iv wx, Iv wy) {
    Jet2 dx = j2_add_c(jx, iv_neg(wx));
    Jet2 dy = j2_add_c(jy, iv_neg(wy));
    Jet2 num = j2_add(j2_mul(dx, dx), j2_mul(dy, dy));
    Jet2 dr = j2_add_c(j2_sub(j2_neg(j2_scale(jx, wx)), j2_scale(jy, wy)), iv_from_int(1));
    Jet2 di = j2_sub(j2_scale(jx, wy), j2_scale(jy, wx));
    Jet2 den = j2_add(j2_mul(dr, dr), j2_mul(di, di));
    return j2_div(num, den);
}

/* ========================================================================= */
/* Phase C: Fast Jet2 Evaluators for 2D Midpoint Quadrature on T             */
/* ========================================================================= */

typedef struct {
    Iv u0;
    Jet2 du, du2;
} UPre2;

typedef struct {
    Iv zr[MAX_M + 3], zi[MAX_M + 3];
    Jet2 dx, dy, dz2_r, dz2_i;
} ZPre2;

static UPre2 pre_u2(Jet2 u) {
    UPre2 p;
    p.u0 = u.c00;
    p.du = u; p.du.c00 = iv_from_int(0);
    p.du2 = j2_mul(p.du, p.du);
    return p;
}

static void eval_rad2_with_deriv(const Iv *a, const UPre2 *up, int N_rad, Jet2 *R_out, Jet2 *Rp_out) {
    Iv z0 = iv_from_int(0);
    Iv r0 = a[N_rad], r1 = z0, r2 = z0, r3 = z0;
    Iv u0 = up->u0;
    for (int n = N_rad - 1; n >= 0; n--) {
        r3 = iv_add(iv_mul(r3, u0), r2);
        r2 = iv_add(iv_mul(r2, u0), r1);
        r1 = iv_add(iv_mul(r1, u0), r0);
        r0 = iv_add(iv_mul(r0, u0), a[n]);
    }
    *R_out = j2_add_c(j2_add(j2_scale(up->du, r1), j2_scale(up->du2, r2)), r0);
    if (Rp_out) {
        *Rp_out = j2_add_c(j2_add(j2_scale(up->du, iv_mul_int(r2, 2)), j2_scale(up->du2, iv_mul_int(r3, 3))), r1);
    }
}

static ZPre2 pre_z2(Jet2 jx, Jet2 jy, int max_m) {
    ZPre2 z;
    Iv x0 = jx.c00, y0 = jy.c00;
    z.zr[0] = iv_from_int(1);
    z.zi[0] = iv_from_int(0);
    for (int m = 0; m < max_m; m++) {
        z.zr[m + 1] = iv_sub(iv_mul(z.zr[m], x0), iv_mul(z.zi[m], y0));
        z.zi[m + 1] = iv_add(iv_mul(z.zr[m], y0), iv_mul(z.zi[m], x0));
    }
    z.dx = jx; z.dx.c00 = iv_from_int(0);
    z.dy = jy; z.dy.c00 = iv_from_int(0);
    z.dz2_r = j2_sub(j2_mul(z.dx, z.dx), j2_mul(z.dy, z.dy));
    z.dz2_i = j2_scale_int(j2_mul(z.dx, z.dy), 2);
    return z;
}

static void eval_zpow2(const ZPre2 *zp, int m, Jet2 *out_re, Jet2 *out_im) {
    if (m == 0) {
        *out_re = j2_const(iv_from_int(1));
        *out_im = j2_const(iv_from_int(0));
        return;
    }
    Jet2 re = j2_const(zp->zr[m]);
    Jet2 im = j2_const(zp->zi[m]);
    Iv c1r = iv_mul_int(zp->zr[m - 1], m), c1i = iv_mul_int(zp->zi[m - 1], m);
    re = j2_sub(j2_add(re, j2_scale(zp->dx, c1r)), j2_scale(zp->dy, c1i));
    im = j2_add(j2_add(im, j2_scale(zp->dx, c1i)), j2_scale(zp->dy, c1r));
    if (m >= 2) {
        int64_t b2 = (int64_t)m * (m - 1) / 2;
        Iv c2r = iv_mul_int(zp->zr[m - 2], b2), c2i = iv_mul_int(zp->zi[m - 2], b2);
        re = j2_sub(j2_add(re, j2_scale(zp->dz2_r, c2r)), j2_scale(zp->dz2_i, c2i));
        im = j2_add(j2_add(im, j2_scale(zp->dz2_r, c2i)), j2_scale(zp->dz2_i, c2r));
    }
    *out_re = re;
    *out_im = im;
}

static void mode_val_dz_j2(int m, const Iv *a, const UPre2 *up, int N_rad,
                           Jet2 xj, Jet2 yj, const ZPre2 *zp,
                           Jet2 *u_out, Jet2 *dzr_out, Jet2 *dzi_out) {
    Jet2 R, Rp;
    eval_rad2_with_deriv(a, up, N_rad, &R, &Rp);
    Jet2 zmr, zmi, zzr, zzi;
    eval_zpow2(zp, m, &zmr, &zmi);
    eval_zpow2(zp, m + 1, &zzr, &zzi);
    *u_out = j2_mul(R, zmr);
    Jet2 czr = j2_add(j2_mul(xj, zmr), j2_mul(yj, zmi));
    Jet2 czi = j2_sub(j2_mul(xj, zmi), j2_mul(yj, zmr));
    Jet2 dzfr = j2_mul(Rp, czr);
    Jet2 dzfi = j2_mul(Rp, czi);
    if (m >= 1) {
        Jet2 zm1r, zm1i;
        eval_zpow2(zp, m - 1, &zm1r, &zm1i);
        dzfr = j2_add(dzfr, j2_scale_int(j2_mul(R, zm1r), m));
        dzfi = j2_add(dzfi, j2_scale_int(j2_mul(R, zm1i), m));
    }
    Jet2 dzbfr = j2_mul(Rp, zzr);
    Jet2 dzbfi = j2_mul(Rp, zzi);
    *dzr_out = j2_div_int(j2_add(dzfr, dzbfr), 2);
    *dzi_out = j2_div_int(j2_sub(dzfi, dzbfi), 2);
}

static Jet2 re_prod3_j2(Jet2 ar, Jet2 ai, Jet2 br, Jet2 bi, Jet2 cr, Jet2 ci) {
    Jet2 p12r = j2_sub(j2_mul(ar, br), j2_mul(ai, bi));
    Jet2 p12i = j2_add(j2_mul(ar, bi), j2_mul(ai, br));
    return j2_sub(j2_mul(p12r, cr), j2_mul(p12i, ci));
}

static void eval_integrands_sv_j2(Jet2 sj, Jet2 vj, const Cert *C,
                                  Iv s2, Iv rm, Iv w_c, Iv s3h,
                                  Jet2 ints[10], Jet2 *Fm_raw_out) {
    Iv one = iv_from_int(1);
    Iv s2m1 = iv_sub(s2, one);
    Jet2 msj = j2_scale(sj, s2m1);
    Jet2 q2j = j2_add_c(j2_mul(msj, msj), one);
    Jet2 rm2_q2 = j2_scale(q2j, iv_mul(rm, rm));
    Jet2 disc = j2_add_c(j2_neg(rm2_q2), one);
    Jet2 xmaxj = j2_div(j2_add_c(j2_neg(j2_sqrt(disc)), one), j2_scale(q2j, rm));
    Jet2 xj = j2_mul(vj, xmaxj);
    Jet2 yj = j2_mul(msj, xj);
    Jet2 jac_dxdy = j2_scale(j2_mul(vj, j2_mul(xmaxj, xmaxj)), iv_mul_int(s2m1, 96));

    Jet2 t2j = j2_add(j2_mul(xj, xj), j2_mul(yj, yj));
    Jet2 omr2j = j2_add_c(j2_neg(t2j), one);
    Jet2 omr2_sq = j2_mul(omr2j, omr2j);
    Jet2 rhoj = j2_scale_int(j2_inv(omr2_sq), 4);
    Jet2 inv_rho = j2_div_int(omr2_sq, 4);
    Jet2 jac_dA = j2_mul(jac_dxdy, rhoj);

    UPre2 up = pre_u2(t2j);
    int max_m = (C->M_ang > C->N_Q ? C->M_ang : C->N_Q) + 1;
    ZPre2 zp = pre_z2(xj, yj, max_m);
    Jet2 x2j = j2_scale(j2_add(xj, yj), w_c);
    Jet2 y2j = j2_scale(j2_sub(xj, yj), w_c);
    ZPre2 zp2 = pre_z2(x2j, y2j, C->M_ang + 1);

    Iv z0 = iv_from_int(0);
    Jet2 p[3], dzpr[3], dzpi[3];
    for (int k = 0; k < 3; k++) { p[k] = j2_const(z0); dzpr[k] = j2_const(z0); dzpi[k] = j2_const(z0); }

    for (int j = 0; j < C->n3_T; j++) {
        Jet2 u, dr, di;
        mode_val_dz_j2(C->m3_T[j], C->a_T1u_3[j], &up, C->N_rad, xj, yj, &zp, &u, &dr, &di);
        Iv cj = C->c_T1u[j];
        p[2] = j2_add(p[2], j2_scale(u, cj));
        dzpr[2] = j2_add(dzpr[2], j2_scale(dr, cj));
        dzpi[2] = j2_add(dzpi[2], j2_scale(di, cj));
    }
    for (int j = 0; j < C->n1_T; j++) {
        Iv cj = C->c_T1u[C->n3_T + j];
        Iv wcj = iv_mul(w_c, cj);
        Jet2 u1, dr1, di1, u2, dr2, di2;
        mode_val_dz_j2(C->m1_T[j], C->a_T1u_1[j], &up, C->N_rad, xj, yj, &zp, &u1, &dr1, &di1);
        mode_val_dz_j2(C->m1_T[j], C->a_T1u_1[j], &up, C->N_rad, x2j, y2j, &zp2, &u2, &dr2, &di2);
        p[0] = j2_add(p[0], j2_scale(u1, cj));
        dzpr[0] = j2_add(dzpr[0], j2_scale(dr1, cj));
        dzpi[0] = j2_add(dzpi[0], j2_scale(di1, cj));
        p[1] = j2_add(p[1], j2_scale(u2, cj));
        dzpr[1] = j2_add(dzpr[1], j2_scale(j2_sub(dr2, di2), wcj));
        dzpi[1] = j2_add(dzpi[1], j2_scale(j2_neg(j2_add(dr2, di2)), wcj));
    }

    /* rho4D L^2 norm squared */
    Jet2 u4[4];
    for (int k = 0; k < 4; k++) u4[k] = j2_const(z0);
    for (int j = 0; j < C->n01_4; j++) {
        int m = C->m01_4[j];
        Jet2 R, re, im;
        eval_rad2_with_deriv(C->a_4D_01[j], &up, C->N_rad, &R, NULL);
        eval_zpow2(&zp, m, &re, &im);
        Iv cj = C->c_4D[j];
        Iv sgn_cj = (m % 8 == 1) ? cj : iv_neg(cj);
        u4[0] = j2_add(u4[0], j2_scale(j2_mul(R, re), cj));
        u4[1] = j2_add(u4[1], j2_scale(j2_mul(R, im), sgn_cj));
    }
    for (int j = 0; j < C->n23_4; j++) {
        int m = C->m23_4[j];
        Jet2 R, re, im;
        eval_rad2_with_deriv(C->a_4D_23[j], &up, C->N_rad, &R, NULL);
        eval_zpow2(&zp, m, &re, &im);
        Iv cj = C->c_4D[C->n01_4 + j];
        Iv sgn_cj = (m % 8 == 3) ? cj : iv_neg(cj);
        u4[2] = j2_add(u4[2], j2_scale(j2_mul(R, re), cj));
        u4[3] = j2_add(u4[3], j2_scale(j2_mul(R, im), sgn_cj));
    }
    Jet2 u4_sq = j2_add(j2_add(j2_mul(u4[0], u4[0]), j2_mul(u4[1], u4[1])),
                        j2_add(j2_mul(u4[2], u4[2]), j2_mul(u4[3], u4[3])));

    /* Eg */
    Jet2 psi[2], dzer[2], dzei[2];
    for (int k = 0; k < 2; k++) { psi[k] = j2_const(z0); dzer[k] = j2_const(z0); dzei[k] = j2_const(z0); }
    for (int j = 0; j < C->n1_E; j++) {
        Jet2 u, dr, di;
        mode_val_dz_j2(C->m1_E[j], C->a_Eg_1[j], &up, C->N_rad, xj, yj, &zp, &u, &dr, &di);
        Iv cj = C->c_Eg[j];
        psi[0] = j2_add(psi[0], j2_scale(u, cj));
        dzer[0] = j2_add(dzer[0], j2_scale(dr, cj));
        dzei[0] = j2_add(dzei[0], j2_scale(di, cj));
    }
    for (int j = 0; j < C->n2_E; j++) {
        Jet2 u, dr, di;
        mode_val_dz_j2(C->m2_E[j], C->a_Eg_2[j], &up, C->N_rad, xj, yj, &zp, &u, &dr, &di);
        Iv cj = C->c_Eg[C->n1_E + j];
        psi[1] = j2_add(psi[1], j2_scale(u, cj));
        dzer[1] = j2_add(dzer[1], j2_scale(dr, cj));
        dzei[1] = j2_add(dzei[1], j2_scale(di, cj));
    }

    /* Q_- */
    Jet2 qr[3], qi[3];
    for (int a = 0; a < 3; a++) { qr[a] = j2_const(z0); qi[a] = j2_const(z0); }
    for (int j = 0; j < C->n3_Q; j++) {
        Jet2 re, im; eval_zpow2(&zp, C->m3_Q[j], &re, &im);
        qr[2] = j2_add(qr[2], j2_scale(re, C->c_Q[j]));
        qi[2] = j2_add(qi[2], j2_scale(im, C->c_Q[j]));
    }
    for (int j = 0; j < C->n1_Q; j++) {
        int m = C->m1_Q[j];
        int k = m / 4;
        Iv cj = C->c_Q[C->n3_Q + j];
        Iv sk = (k % 2 == 0) ? cj : iv_neg(cj);
        Jet2 re, im; eval_zpow2(&zp, m, &re, &im);
        qr[0] = j2_add(qr[0], j2_scale(re, cj));
        qi[0] = j2_add(qi[0], j2_scale(im, cj));
        qr[1] = j2_add(qr[1], j2_scale(im, sk));
        qi[1] = j2_sub(qi[1], j2_scale(re, sk));
    }
    Jet2 mumr[3], mumi[3], mupr[3], mupi[3];
    for (int a = 0; a < 3; a++) {
        mumr[a] = j2_mul(qr[a], inv_rho);
        mumi[a] = j2_neg(j2_mul(qi[a], inv_rho));
        mupr[a] = mumi[a];
        mupi[a] = j2_neg(mumr[a]);
    }

    Jet2 phi2_sum = j2_add(j2_add(j2_mul(p[0], p[0]), j2_mul(p[1], p[1])), j2_mul(p[2], p[2]));
    Jet2 dzp2_sum = j2_add(j2_add(j2_add(j2_mul(dzpr[0], dzpr[0]), j2_mul(dzpi[0], dzpi[0])),
                                  j2_add(j2_mul(dzpr[1], dzpr[1]), j2_mul(dzpi[1], dzpi[1]))),
                           j2_add(j2_mul(dzpr[2], dzpr[2]), j2_mul(dzpi[2], dzpi[2])));
    Jet2 psi2_sum = j2_add(j2_mul(psi[0], psi[0]), j2_mul(psi[1], psi[1]));
    Jet2 dze2_sum = j2_add(j2_add(j2_mul(dzer[0], dzer[0]), j2_mul(dzei[0], dzei[0])),
                           j2_add(j2_mul(dzer[1], dzer[1]), j2_mul(dzei[1], dzei[1])));
    Jet2 q2_sum = j2_add(j2_add(j2_add(j2_mul(qr[0], qr[0]), j2_mul(qi[0], qi[0])),
                                j2_add(j2_mul(qr[1], qr[1]), j2_mul(qi[1], qi[1]))),
                         j2_add(j2_mul(qr[2], qr[2]), j2_mul(qi[2], qi[2])));
    Jet2 Fm_raw = j2_div_int(j2_mul(j2_mul(q2_sum, inv_rho), inv_rho), 3);

    Jet2 c1_raw = j2_scale_int(
        j2_sub(j2_add(re_prod3_j2(mupr[2], mupi[2], dzpr[0], dzpi[0], dzpr[1], dzpi[1]),
                      re_prod3_j2(mupr[0], mupi[0], dzpr[1], dzpi[1], dzpr[2], dzpi[2])),
               re_prod3_j2(mupr[1], mupi[1], dzpr[2], dzpi[2], dzpr[0], dzpi[0])),
        -8);

    Iv ns3h = iv_neg(s3h);
    Jet2 t0r = j2_sub(j2_scale(dzer[0], ns3h), j2_div_int(dzer[1], 2));
    Jet2 t0i = j2_sub(j2_scale(dzei[0], ns3h), j2_div_int(dzei[1], 2));
    Jet2 t1r = j2_add(j2_scale(dzer[0], ns3h), j2_div_int(dzer[1], 2));
    Jet2 t1i = j2_add(j2_scale(dzei[0], ns3h), j2_div_int(dzei[1], 2));
    Jet2 beta0_raw = j2_scale_int(
        j2_add(j2_add(re_prod3_j2(mumr[0], mumi[0], dzpr[0], dzpi[0], t0r, t0i),
                      re_prod3_j2(mumr[1], mumi[1], dzpr[1], dzpi[1], t1r, t1i)),
               re_prod3_j2(mumr[2], mumi[2], dzpr[2], dzpi[2], dzer[1], dzei[1])),
        -8);

    ints[0] = j2_mul(phi2_sum, jac_dA);
    ints[1] = j2_mul(j2_scale_int(dzp2_sum, 4), jac_dxdy);
    ints[2] = j2_mul(u4_sq, jac_dA);
    ints[3] = j2_mul(psi2_sum, jac_dA);
    ints[4] = j2_mul(j2_scale_int(dze2_sum, 4), jac_dxdy);
    ints[5] = j2_mul(j2_mul(q2_sum, inv_rho), jac_dxdy);
    ints[6] = j2_mul(c1_raw, jac_dxdy);
    ints[7] = j2_div_int(j2_scale_int(j2_mul(j2_mul(Fm_raw, dzp2_sum), jac_dxdy), 8), 3);
    ints[8] = j2_mul(j2_div_int(j2_mul(Fm_raw, phi2_sum), 3), jac_dA);
    ints[9] = j2_mul(beta0_raw, jac_dxdy);
    *Fm_raw_out = Fm_raw;
}

static void self_test_arithmetic(void) {
    /* Verify sqrt(2)^2 contains 2, (1/3)*3 contains 1, and Jet3 on (x^2+y)/(1+x+y^2) at (3/10, 1/5)! */
    Iv s2 = iv_sqrt(iv_from_int(2));
    Iv s2sq = iv_mul(s2, s2);
    if (s2sq.lo > (2 * SCALE) || s2sq.hi < (2 * SCALE)) die("sqrt(2) check failed");
    Iv t3 = iv_mul_int(iv_from_rat(1, 3), 3);
    if (t3.lo > SCALE || t3.hi < SCALE) die("1/3 check failed");
    Jet3 jx = j3_var_x(iv_from_rat(3, 10));
    Jet3 jy = j3_var_y(iv_from_rat(1, 5));
    /* f(x,y) = (x^2 + y) / (1 + x + y^2) at (3/10, 1/5): num = 29/100, den = 134/100 => f = 29/134 */
    Jet3 num = j3_add(j3_mul(jx, jx), jy);
    Jet3 den = j3_add_c(j3_add(jx, j3_mul(jy, jy)), iv_from_int(1));
    Jet3 jf = j3_mul(num, j3_inv(den));
    Iv ref0 = iv_from_rat(29, 134);
    if (jf.c00.lo > ref0.hi || ref0.lo > jf.c00.hi) die("Jet3 c00 self-test failed");
    /* df/dx = (2x(1+x+y^2) - (x^2+y)) / (1+x+y^2)^2 = (6/10 * 134/100 - 29/100) / (134/100)^2 = 5140 / 17956 = 1285 / 4489 */
    Iv ref_x = iv_from_rat(1285, 4489);
    if (jf.c10.lo > ref_x.hi || ref_x.lo > jf.c10.hi) die("Jet3 c10 self-test failed");
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <cert_txt> [N_pou=80] [N_ov_x=160] [N_ov_y=200] [N_quad=48]\n", argv[0]);
        return 2;
    }
    self_test_arithmetic();

    Cert C;
    load_cert_txt(argv[1], &C);
    int N_pou  = argc > 2 ? atoi(argv[2]) : 80;
    int N_ov_x = argc > 3 ? atoi(argv[3]) : 160;
    int N_ov_y = argc > 4 ? atoi(argv[4]) : 200;
    int N_quad = argc > 5 ? atoi(argv[5]) : 48;

    Iv one = iv_from_int(1);
    Iv s2 = iv_sqrt(iv_from_int(2));
    Iv s3 = iv_sqrt(iv_from_int(3));
    Iv s6 = iv_sqrt(iv_from_int(6));
    Iv rm = iv_sqrt(iv_sub(s2, one));
    Iv w_c = iv_inv(s2);
    Iv s3h = iv_div_int(s3, 2);
    Iv s2m1 = iv_sub(s2, one);

    /* ===================================================================== */
    /* PHASE A: 3-Chart Covering & Partition of Unity Bounds on T            */
    /* ===================================================================== */
    Iv m_x[8] = { rm, iv_mul(rm, w_c), iv_from_int(0), iv_neg(iv_mul(rm, w_c)),
                  iv_neg(rm), iv_neg(iv_mul(rm, w_c)), iv_from_int(0), iv_mul(rm, w_c) };
    Iv m_y[8] = { iv_from_int(0), iv_mul(rm, w_c), rm, iv_mul(rm, w_c),
                  iv_from_int(0), iv_neg(iv_mul(rm, w_c)), iv_neg(rm), iv_neg(iv_mul(rm, w_c)) };

    i128 max_tau0_hi = 0;
    i128 min_tau_other_lo = 10 * SCALE;
    i128 max_g1_hi = 0, max_g2_hi = 0, max_l1_hi = 0, max_l2_hi = 0;

    for (int i = 0; i < N_pou; i++) {
        Iv sb = iv_make(iv_from_rat(i, N_pou).lo, iv_from_rat(i + 1, N_pou).hi);
        Iv ms = iv_mul(s2m1, sb);
        Iv q2 = iv_add(one, iv_sqr(ms));
        Iv xmax = iv_div(iv_sub(one, iv_sqrt(iv_sub(one, iv_mul(iv_sqr(rm), q2)))), iv_mul(rm, q2));
        for (int j = 0; j < N_pou; j++) {
            Iv vb = iv_make(iv_from_rat(j, N_pou).lo, iv_from_rat(j + 1, N_pou).hi);
            Iv xb = iv_mul(vb, xmax);
            Iv yb = iv_mul(ms, xb);
            Iv t2b = iv_add(iv_sqr(xb), iv_sqr(yb));
            if (t2b.hi > max_tau0_hi) max_tau0_hi = t2b.hi;
            for (int k = 2; k < 8; k++) {
                Iv dx = iv_sub(xb, m_x[k]), dy = iv_sub(yb, m_y[k]);
                Iv dr = iv_sub(iv_sub(one, iv_mul(m_x[k], xb)), iv_mul(m_y[k], yb));
                Iv di = iv_sub(iv_mul(m_y[k], xb), iv_mul(m_x[k], yb));
                Iv tk = iv_div(iv_add(iv_sqr(dx), iv_sqr(dy)), iv_add(iv_sqr(dr), iv_sqr(di)));
                if (tk.lo < min_tau_other_lo) min_tau_other_lo = tk.lo;
            }
            Jet2 jx = j2_var_x(xb), jy = j2_var_y(yb);
            Jet2 t1j = tau_j2(jx, jy, m_x[0], m_y[0]);
            Jet2 t2j = tau_j2(jx, jy, m_x[1], m_y[1]);
            if (t1j.c00.lo >= C.tau_out.hi && t2j.c00.lo >= C.tau_out.hi) continue;
            Jet2 p1 = psi_quintic_j2(t1j, C.tau_in, C.tau_out);
            Jet2 p2 = psi_quintic_j2(t2j, C.tau_in, C.tau_out);
            Jet2 denom = j2_add_c(j2_add(p1, p2), one);
            Jet2 inv_den = j2_inv(denom);
            Jet2 chi1 = j2_mul(p1, inv_den);
            Jet2 chi2 = j2_mul(p2, inv_den);
            Iv omr2 = iv_sub(one, t2b);
            Iv sc1 = iv_div_int(omr2, 2);
            Iv sc2 = iv_div_int(iv_sqr(omr2), 4);
            Iv g1 = iv_mul(sc1, iv_sqrt(iv_add(iv_sqr(iv_abs_max(chi1.c10)), iv_sqr(iv_abs_max(chi1.c01)))));
            Iv g2 = iv_mul(sc1, iv_sqrt(iv_add(iv_sqr(iv_abs_max(chi2.c10)), iv_sqr(iv_abs_max(chi2.c01)))));
            Iv l1 = iv_mul(sc2, iv_abs_max(iv_add(iv_mul_int(chi1.c20, 2), iv_mul_int(chi1.c02, 2))));
            Iv l2 = iv_mul(sc2, iv_abs_max(iv_add(iv_mul_int(chi2.c20, 2), iv_mul_int(chi2.c02, 2))));
            if (g1.hi > max_g1_hi) max_g1_hi = g1.hi;
            if (g2.hi > max_g2_hi) max_g2_hi = g2.hi;
            if (l1.hi > max_l1_hi) max_l1_hi = l1.hi;
            if (l2.hi > max_l2_hi) max_l2_hi = l2.hi;
        }
    }
    if (max_tau0_hi >= C.tau_in.lo) die("Phase A failed: max_tau0 >= tau_in");
    if (min_tau_other_lo <= C.tau_out.hi) die("Phase A failed: min_tau_other <= tau_out");

    /* ===================================================================== */
    /* PHASE B: Jet3 Overlap Mismatches on Half-Lens L_+                     */
    /* ===================================================================== */
    Iv rt = iv_sqrt(C.tau_out);
    Iv x_lo_ex = iv_div(iv_sub(rm, rt), iv_sub(one, iv_mul(rm, rt)));
    Iv x_min = iv_make(x_lo_ex.lo, x_lo_ex.lo);
    Iv x_max = iv_make(rt.hi, rt.hi);
    Iv y_max = iv_sqrt(iv_sub(C.tau_out, iv_sqr(x_min)));
    y_max = iv_make(y_max.hi, y_max.hi);
    Iv dx_s = iv_div_int(iv_sub(x_max, x_min), N_ov_x);
    Iv dy_s = iv_div_int(y_max, N_ov_y);
    Iv hx = iv_div_int(dx_s, 2);
    Iv hy = iv_div_int(dy_s, 2);

    Iv c12 = iv_div_int(iv_add(s6, s2), 4);
    Iv s12 = iv_div_int(iv_sub(s6, s2), 4);
    Iv half = iv_from_rat(1, 2);
    Iv nhalf = iv_neg(half);
    Iv omr2_sq = iv_sqr(iv_sub(one, iv_sqr(rm)));

    i128 dD1_sq = 0, dgD1_sq = 0;
    i128 dD2_sq = 0, dgD2_sq = 0;
    i128 dD3_sq = 0, dgD3_sq = 0;
    i128 dmu_sq = 0;
    int ov_box_count = 0;

    for (int i = 0; i < N_ov_x; i++) {
        Iv x_l = iv_add(x_min, iv_mul_int(dx_s, i));
        Iv x_r = iv_add(x_min, iv_mul_int(dx_s, i + 1));
        Iv xb = iv_make(x_l.lo, x_r.hi);
        Iv x0 = iv_div_int(iv_add(iv_make(xb.lo, xb.lo), iv_make(xb.hi, xb.hi)), 2);
        Iv hx_b = iv_sub(iv_make(xb.hi, xb.hi), x0);
        if (iv_sub(x0, iv_make(xb.lo, xb.lo)).hi > hx_b.hi) hx_b = iv_sub(x0, iv_make(xb.lo, xb.lo));
        for (int j = 0; j < N_ov_y; j++) {
            Iv y_l = iv_mul_int(dy_s, j);
            Iv y_r = iv_mul_int(dy_s, j + 1);
            Iv yb = iv_make(y_l.lo, y_r.hi);
            /* Fast filter: skip boxes provably outside L_+ */
            Iv t0_b = iv_add(iv_sqr(xb), iv_sqr(yb));
            if (t0_b.lo > C.tau_out.hi) continue;
            Iv d1x = iv_sub(xb, rm);
            Iv d1r = iv_sub(one, iv_mul(rm, xb));
            Iv d1i = iv_neg(iv_mul(rm, yb));
            Iv t1_b = iv_div(iv_add(iv_sqr(d1x), iv_sqr(yb)), iv_add(iv_sqr(d1r), iv_sqr(d1i)));
            if (t1_b.lo > C.tau_out.hi) continue;
            ov_box_count++;

            Iv y0 = iv_div_int(iv_add(iv_make(yb.lo, yb.lo), iv_make(yb.hi, yb.hi)), 2);
            Iv hy_b = iv_sub(iv_make(yb.hi, yb.hi), y0);
            if (iv_sub(y0, iv_make(yb.lo, yb.lo)).hi > hy_b.hi) hy_b = iv_sub(y0, iv_make(yb.lo, yb.lo));
            (void)hx; (void)hy;

            Jet3 jx0 = j3_var_x(x0), jy0 = j3_var_y(y0);
            Jet3 jxb = j3_var_x(xb), jyb = j3_var_y(yb);
            Jet3 rx0, ry0, rxb, ryb;
            eval_r3_j3(jx0, jy0, rm, &rx0, &ry0);
            eval_r3_j3(jxb, jyb, rm, &rxb, &ryb);

            Iv omr2_hi = iv_make(iv_sub(one, t0_b).hi, iv_sub(one, t0_b).hi);
            Iv gfac_sq = iv_sqr(iv_div_int(omr2_hi, 2));

            /* --- T1u --- */
            Jet3 p0[3], pr0[3], pb[3], prb[3];
            eval_T1u_j3(jx0, jy0, &C, w_c, p0);
            eval_T1u_j3(rx0, ry0, &C, w_c, pr0);
            eval_T1u_j3(jxb, jyb, &C, w_c, pb);
            eval_T1u_j3(rxb, ryb, &C, w_c, prb);
            Jet3 dm[3] = { j3_neg(j3_add(pr0[2], p0[0])), j3_sub(pr0[1], p0[1]), j3_neg(j3_add(pr0[0], p0[2])) };
            Jet3 db[3] = { j3_neg(j3_add(prb[2], pb[0])), j3_sub(prb[1], pb[1]), j3_neg(j3_add(prb[0], pb[2])) };
            Iv vsq = iv_from_int(0), gsq = iv_from_int(0);
            for (int r = 0; r < 3; r++) {
                Iv v, fx, fy;
                j3_enclose_val_grad(dm[r], db[r], hx_b, hy_b, &v, &fx, &fy);
                vsq = iv_add(vsq, iv_sqr(iv_abs_max(v)));
                gsq = iv_add(gsq, iv_mul(gfac_sq, iv_add(iv_sqr(iv_abs_max(fx)), iv_sqr(iv_abs_max(fy)))));
            }
            if (vsq.hi > dD1_sq) dD1_sq = vsq.hi;
            if (gsq.hi > dgD1_sq) dgD1_sq = gsq.hi;

            /* --- rho4D --- */
            Jet3 u0[4], ur0[4], ub[4], urb[4];
            eval_4D_j3(jx0, jy0, &C, u0);
            eval_4D_j3(rx0, ry0, &C, ur0);
            eval_4D_j3(jxb, jyb, &C, ub);
            eval_4D_j3(rxb, ryb, &C, urb);
            Jet3 d4m[4] = {
                j3_sub(j3_add(j3_scale(ur0[0], c12), j3_scale(ur0[2], s12)), u0[0]),
                j3_sub(j3_add(j3_scale(ur0[1], s12), j3_scale(ur0[3], c12)), u0[1]),
                j3_sub(j3_sub(j3_scale(ur0[0], s12), j3_scale(ur0[2], c12)), u0[2]),
                j3_sub(j3_sub(j3_scale(ur0[1], c12), j3_scale(ur0[3], s12)), u0[3]),
            };
            Jet3 d4b[4] = {
                j3_sub(j3_add(j3_scale(urb[0], c12), j3_scale(urb[2], s12)), ub[0]),
                j3_sub(j3_add(j3_scale(urb[1], s12), j3_scale(urb[3], c12)), ub[1]),
                j3_sub(j3_sub(j3_scale(urb[0], s12), j3_scale(urb[2], c12)), ub[2]),
                j3_sub(j3_sub(j3_scale(urb[1], c12), j3_scale(urb[3], s12)), ub[3]),
            };
            vsq = iv_from_int(0); gsq = iv_from_int(0);
            for (int r = 0; r < 4; r++) {
                Iv v, fx, fy;
                j3_enclose_val_grad(d4m[r], d4b[r], hx_b, hy_b, &v, &fx, &fy);
                vsq = iv_add(vsq, iv_sqr(iv_abs_max(v)));
                gsq = iv_add(gsq, iv_mul(gfac_sq, iv_add(iv_sqr(iv_abs_max(fx)), iv_sqr(iv_abs_max(fy)))));
            }
            if (vsq.hi > dD2_sq) dD2_sq = vsq.hi;
            if (gsq.hi > dgD2_sq) dgD2_sq = gsq.hi;

            /* --- Eg --- */
            Jet3 e0[2], er0[2], eb[2], erb[2];
            eval_Eg_j3(jx0, jy0, &C, e0);
            eval_Eg_j3(rx0, ry0, &C, er0);
            eval_Eg_j3(jxb, jyb, &C, eb);
            eval_Eg_j3(rxb, ryb, &C, erb);
            Jet3 dem[2] = {
                j3_sub(j3_add(j3_scale(er0[0], nhalf), j3_scale(er0[1], s3h)), e0[0]),
                j3_sub(j3_add(j3_scale(er0[0], s3h), j3_scale(er0[1], half)), e0[1]),
            };
            Jet3 deb[2] = {
                j3_sub(j3_add(j3_scale(erb[0], nhalf), j3_scale(erb[1], s3h)), eb[0]),
                j3_sub(j3_add(j3_scale(erb[0], s3h), j3_scale(erb[1], half)), eb[1]),
            };
            vsq = iv_from_int(0); gsq = iv_from_int(0);
            for (int r = 0; r < 2; r++) {
                Iv v, fx, fy;
                j3_enclose_val_grad(dem[r], deb[r], hx_b, hy_b, &v, &fx, &fy);
                vsq = iv_add(vsq, iv_sqr(iv_abs_max(v)));
                gsq = iv_add(gsq, iv_mul(gfac_sq, iv_add(iv_sqr(iv_abs_max(fx)), iv_sqr(iv_abs_max(fy)))));
            }
            if (vsq.hi > dD3_sq) dD3_sq = vsq.hi;
            if (gsq.hi > dgD3_sq) dgD3_sq = gsq.hi;

            /* --- Q_- --- */
            Jet3 q0r[3], q0i[3], qrr0[3], qri0[3], qbr[3], qbi[3], qrrb[3], qrib[3];
            eval_Qm_j3(jx0, jy0, &C, q0r, q0i);
            eval_Qm_j3(rx0, ry0, &C, qrr0, qri0);
            eval_Qm_j3(jxb, jyb, &C, qbr, qbi);
            eval_Qm_j3(rxb, ryb, &C, qrrb, qrib);
            /* jac = (1-rm^2)^2 / (1 - rm*z)^4 for midpoint and box */
            Jet3 jr0, ji0, jrb, jib;
            for (int pass = 0; pass < 2; pass++) {
                Jet3 x_ = (pass == 0) ? jx0 : jxb;
                Jet3 y_ = (pass == 0) ? jy0 : jyb;
                Jet3 ar = j3_add_c(j3_neg(j3_scale(x_, rm)), one);
                Jet3 ai = j3_neg(j3_scale(y_, rm));
                Jet3 b2r = j3_sub(j3_mul(ar, ar), j3_mul(ai, ai));
                Jet3 b2i = j3_scale(j3_mul(ar, ai), iv_from_int(2));
                Jet3 b4r = j3_sub(j3_mul(b2r, b2r), j3_mul(b2i, b2i));
                Jet3 b4i = j3_scale(j3_mul(b2r, b2i), iv_from_int(2));
                Jet3 invb = j3_scale(j3_inv(j3_add(j3_mul(b4r, b4r), j3_mul(b4i, b4i))), omr2_sq);
                if (pass == 0) { jr0 = j3_mul(b4r, invb); ji0 = j3_neg(j3_mul(b4i, invb)); }
                else           { jrb = j3_mul(b4r, invb); jib = j3_neg(j3_mul(b4i, invb)); }
            }
            Jet3 dqm_r[3], dqm_i[3], dqb_r[3], dqb_i[3];
            for (int a = 0; a < 3; a++) {
                Jet3 pmr = j3_add(j3_mul(qrr0[a], jr0), j3_mul(qri0[a], ji0));
                Jet3 pmi = j3_sub(j3_mul(qrr0[a], ji0), j3_mul(qri0[a], jr0));
                Jet3 pbr = j3_add(j3_mul(qrrb[a], jrb), j3_mul(qrib[a], jib));
                Jet3 pbi = j3_sub(j3_mul(qrrb[a], jib), j3_mul(qrib[a], jrb));
                if (a == 0) {
                    dqm_r[0] = j3_sub(pmr, q0r[2]); dqm_i[0] = j3_sub(pmi, q0i[2]);
                    dqb_r[0] = j3_sub(pbr, qbr[2]); dqb_i[0] = j3_sub(pbi, qbi[2]);
                } else if (a == 1) {
                    dqm_r[1] = j3_add(pmr, q0r[1]); dqm_i[1] = j3_add(pmi, q0i[1]);
                    dqb_r[1] = j3_add(pbr, qbr[1]); dqb_i[1] = j3_add(pbi, qbi[1]);
                } else {
                    dqm_r[2] = j3_sub(pmr, q0r[0]); dqm_i[2] = j3_sub(pmi, q0i[0]);
                    dqb_r[2] = j3_sub(pbr, qbr[0]); dqb_i[2] = j3_sub(pbi, qbi[0]);
                }
            }
            Iv rho_lo = iv_div(iv_from_int(4), iv_sqr(iv_sub(one, iv_make(t0_b.lo, t0_b.lo))));
            Iv ssq = iv_from_int(0);
            for (int a = 0; a < 3; a++) {
                Iv vr, vi, d1, d2;
                j3_enclose_val_grad(dqm_r[a], dqb_r[a], hx_b, hy_b, &vr, &d1, &d2);
                j3_enclose_val_grad(dqm_i[a], dqb_i[a], hx_b, hy_b, &vi, &d1, &d2);
                ssq = iv_add(ssq, iv_add(iv_sqr(iv_abs_max(vr)), iv_sqr(iv_abs_max(vi))));
            }
            Iv musq = iv_div(ssq, iv_sqr(rho_lo));
            if (musq.hi > dmu_sq) dmu_sq = musq.hi;
        }
    }

    /* ===================================================================== */
    /* PHASE C: 2D Midpoint Quadrature over T (N_quad x N_quad Jet2 boxes)   */
    /* ===================================================================== */
    Iv totals[10];
    for (int k = 0; k < 10; k++) totals[k] = iv_from_int(0);
    i128 Fm_min_lo = 1000 * SCALE;
    i128 Fm_max_hi = 0;

    Iv hs = iv_from_rat(1, 2 * N_quad);
    Iv hv = iv_from_rat(1, 2 * N_quad);
    Iv area_box = iv_mul_int(iv_mul(hs, hv), 4);
    Iv err_s = iv_div_int(iv_sqr(hs), 3);
    Iv err_v = iv_div_int(iv_sqr(hv), 3);
    Iv Uq = iv_make(-hs.hi, hs.hi), Vq = iv_make(-hv.hi, hv.hi);
    Iv Uq2 = iv_make(0, iv_sqr(hs).hi), Vq2 = iv_make(0, iv_sqr(hv).hi);
    Iv UVq = iv_make(-iv_mul(hs, hv).hi, iv_mul(hs, hv).hi);

    for (int i = 0; i < N_quad; i++) {
        Iv s0 = iv_from_rat(2 * i + 1, 2 * N_quad);
        Iv sb = iv_make(iv_from_rat(i, N_quad).lo, iv_from_rat(i + 1, N_quad).hi);
        for (int j = 0; j < N_quad; j++) {
            Iv v0 = iv_from_rat(2 * j + 1, 2 * N_quad);
            Iv vb = iv_make(iv_from_rat(j, N_quad).lo, iv_from_rat(j + 1, N_quad).hi);
            Jet2 im[10], ib[10], fmm, fmb;
            eval_integrands_sv_j2(j2_var_x(s0), j2_var_y(v0), &C, s2, rm, w_c, s3h, im, &fmm);
            eval_integrands_sv_j2(j2_var_x(sb), j2_var_y(vb), &C, s2, rm, w_c, s3h, ib, &fmb);
            for (int k = 0; k < 10; k++) {
                Iv val = iv_add(im[k].c00, iv_add(iv_mul(err_s, ib[k].c20), iv_mul(err_v, ib[k].c02)));
                totals[k] = iv_add(totals[k], iv_mul(area_box, val));
            }
            Iv fm_encl = fmm.c00;
            fm_encl = iv_add(fm_encl, iv_mul(fmm.c10, Uq));
            fm_encl = iv_add(fm_encl, iv_mul(fmm.c01, Vq));
            fm_encl = iv_add(fm_encl, iv_mul(fmb.c20, Uq2));
            fm_encl = iv_add(fm_encl, iv_mul(fmb.c11, UVq));
            fm_encl = iv_add(fm_encl, iv_mul(fmb.c02, Vq2));
            if (fm_encl.lo < Fm_min_lo) Fm_min_lo = fm_encl.lo;
            if (fm_encl.hi > Fm_max_hi) Fm_max_hi = fm_encl.hi;
        }
    }

    /* Emit JSON of exact integer bounds (scale = 2^56) */
    printf("{\n");
    printf("  \"shift\": %d,\n", SHIFT);
    printf("  \"ov_box_count\": %d,\n", ov_box_count);
    print_iv_json("max_tau0", iv_make(max_tau0_hi, max_tau0_hi), 1);
    print_iv_json("min_tau_other", iv_make(min_tau_other_lo, min_tau_other_lo), 1);
    print_iv_json("grad_chi_sum", iv_add(iv_make(max_g1_hi, max_g1_hi), iv_make(max_g2_hi, max_g2_hi)), 1);
    print_iv_json("lap_chi_sum", iv_add(iv_make(max_l1_hi, max_l1_hi), iv_make(max_l2_hi, max_l2_hi)), 1);
    print_iv_json("dD1", iv_sqrt(iv_make(dD1_sq, dD1_sq)), 1);
    print_iv_json("dgD1", iv_sqrt(iv_make(dgD1_sq, dgD1_sq)), 1);
    print_iv_json("dD2", iv_sqrt(iv_make(dD2_sq, dD2_sq)), 1);
    print_iv_json("dgD2", iv_sqrt(iv_make(dgD2_sq, dgD2_sq)), 1);
    print_iv_json("dD3", iv_sqrt(iv_make(dD3_sq, dD3_sq)), 1);
    print_iv_json("dgD3", iv_sqrt(iv_make(dgD3_sq, dgD3_sq)), 1);
    print_iv_json("dmu_ov", iv_sqrt(iv_make(dmu_sq, dmu_sq)), 1);
    print_iv_json("Fm_raw_range", iv_make(Fm_min_lo, Fm_max_hi), 1);
    for (int k = 0; k < 10; k++) {
        char kname[32];
        snprintf(kname, sizeof(kname), "tot_%d", k);
        print_iv_json(kname, totals[k], k < 9);
    }
    printf("}\n");
    return 0;
}
