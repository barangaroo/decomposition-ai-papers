/*
 * Pure-Integer Fixed-Point Interval Certifier for the Klein Quartic X_3
 * Strict Local Maximality Proof in 12D Teichmuller Space T_3
 * (Scale S = 2^56, 256-bit exact mul/div/isqrt).
 *
 * Pure-integer fixed-point arithmetic only (no floating-point types or -lm).
 * Every arithmetic operation is outward-rounded with exact integer floor/ceil
 * and explicit overflow guards.
 *
 * Compile:
 *   clang -O3 -std=c99 -Wall -Wextra -Werror certify_klein_core.c -o certify_klein_core
 *
 * Usage:
 *   ./certify_klein_core <cert_txt_file> [N_pou] [N_ov_x] [N_ov_y] [N_quad]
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

static i128 isqrt_scaled(i128 x, int ceil_mode) {
    if (x < 0) die("sqrt of negative interval endpoint");
    if (x == 0) return 0;
    u128 ux = (u128)x;
    u128 n_hi = ux >> (128 - SHIFT);
    u128 n_lo = ux << SHIFT;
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
    u128 sq_hi, sq_lo, sq2_hi, sq2_lo;
    u128_mul_256(lo, lo, &sq_hi, &sq_lo);
    int exact = (sq_hi == n_hi && sq_lo == n_lo);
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

static i128 parse_i128(const char *s) {
    while (*s == ' ' || *s == '\t' || *s == '\n' || *s == '\r') s++;
    int neg = 0;
    if (*s == '-') { neg = 1; s++; }
    else if (*s == '+') { s++; }
    u128 acc = 0;
    if (*s < '0' || *s > '9') die("invalid i128 string");
    while (*s >= '0' && *s <= '9') {
        acc = acc * 10 + (u128)(*s - '0');
        s++;
    }
    i128 res = neg ? -(i128)acc : (i128)acc;
    check_range(res);
    return res;
}

static Iv iv_from_dec_str(const char *s) {
    while (*s == ' ' || *s == '\t' || *s == '\n' || *s == '\r') s++;
    int neg = 0;
    if (*s == '-') { neg = 1; s++; }
    else if (*s == '+') { s++; }
    const char *slash = strchr(s, '/');
    if (slash) {
        int64_t p = strtoll(s, NULL, 10);
        int64_t q = strtoll(slash + 1, NULL, 10);
        if (neg) p = -p;
        return iv_from_rat(p, q);
    }
    u128 mant = 0;
    int exp10 = 0, seen_dot = 0, sig = 0, truncated = 0;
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
    u128 m_lo = mant;
    u128 m_hi = mant + (truncated ? 1 : 0);
    if (exp10 >= 0) {
        u128 p10 = 1;
        for (int k = 0; k < exp10; k++) p10 *= 10;
        i128 lo = (i128)((m_lo * p10) << SHIFT);
        i128 hi = (i128)((m_hi * p10) << SHIFT);
        return neg ? iv_make(-hi, -lo) : iv_make(lo, hi);
    } else {
        int e = -exp10;
        u128 cur_lo_hi = m_lo >> (128 - SHIFT), cur_lo_lo = m_lo << SHIFT;
        u128 cur_hi_hi = m_hi >> (128 - SHIFT), cur_hi_lo = m_hi << SHIFT;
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
    if (x < 0) { putchar('-'); x = -x; }
    char buf[48];
    int len = 0;
    if (x == 0) { putchar('0'); return; }
    u128 u = (u128)x;
    while (u > 0) { buf[len++] = (char)('0' + (int)(u % 10)); u /= 10; }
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

static Jet2 j2_const(Iv c) { Iv z = iv_from_int(0); Jet2 r = {c, z, z, z, z, z}; return r; }
static Jet2 j2_var_x(Iv x) { Iv z = iv_from_int(0), o = iv_from_int(1); Jet2 r = {x, o, z, z, z, z}; return r; }
static Jet2 j2_var_y(Iv y) { Iv z = iv_from_int(0), o = iv_from_int(1); Jet2 r = {y, z, o, z, z, z}; return r; }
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
    Jet2 r = {iv_neg(a.c00), iv_neg(a.c10), iv_neg(a.c01), iv_neg(a.c20), iv_neg(a.c11), iv_neg(a.c02)};
    return r;
}
static Jet2 j2_add_c(Jet2 a, Iv c) { a.c00 = iv_add(a.c00, c); return a; }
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
    Iv s0 = iv_sqrt(a.c00), inv0 = iv_inv(a.c00), z = iv_from_int(0);
    Jet2 d = {z, iv_mul(a.c10, inv0), iv_mul(a.c01, inv0),
              iv_mul(a.c20, inv0), iv_mul(a.c11, inv0), iv_mul(a.c02, inv0)};
    Jet2 d2 = j2_mul(d, d);
    Jet2 r = {
        s0, iv_mul(s0, iv_div_int(d.c10, 2)), iv_mul(s0, iv_div_int(d.c01, 2)),
        iv_mul(s0, iv_sub(iv_div_int(d.c20, 2), iv_div_int(d2.c20, 8))),
        iv_mul(s0, iv_sub(iv_div_int(d.c11, 2), iv_div_int(d2.c11, 8))),
        iv_mul(s0, iv_sub(iv_div_int(d.c02, 2), iv_div_int(d2.c02, 8))),
    };
    return r;
}

static Jet3 j3_const(Iv c) { Iv z = iv_from_int(0); Jet3 r = {c, z, z, z, z, z, z, z, z, z}; return r; }
static Jet3 j3_var_x(Iv x) { Iv z = iv_from_int(0), o = iv_from_int(1); Jet3 r = {x, o, z, z, z, z, z, z, z, z}; return r; }
static Jet3 j3_var_y(Iv y) { Iv z = iv_from_int(0), o = iv_from_int(1); Jet3 r = {y, z, o, z, z, z, z, z, z, z}; return r; }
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
    Iv inv0 = iv_inv(a.c00), z = iv_from_int(0);
    Jet3 d = {z, iv_mul(a.c10, inv0), iv_mul(a.c01, inv0),
              iv_mul(a.c20, inv0), iv_mul(a.c11, inv0), iv_mul(a.c02, inv0),
              iv_mul(a.c30, inv0), iv_mul(a.c21, inv0), iv_mul(a.c12, inv0), iv_mul(a.c03, inv0)};
    Jet3 d2 = j3_mul(d, d);
    Jet3 d3 = j3_mul(d2, d);
    Jet3 one = j3_const(iv_from_int(1));
    return j3_scale(j3_sub(j3_add(j3_sub(one, d), d2), d3), inv0);
}

/* ========================================================================= */
/* Exact Algebraic Klein Quartic Constants & Closed-Form Irrep Matrices      */
/* ========================================================================= */

typedef struct {
    Iv eta;
    Iv cs[7], sn[7];
    Iv c_pi7, s_pi7, t_pi7, rm;
    Iv R3_8p[8][8];
    Iv R3_7p[7][7];
    Iv R3_6p[6][6];
} KleinGeom;

static Iv eval_eta_poly(Iv x) {
    /* x^3 + x^2 - 2x - 1 = ((x + 1)*x - 2)*x - 1 */
    Iv x2 = iv_mul(x, x);
    Iv x3 = iv_mul(x2, x);
    return iv_sub(iv_sub(iv_add(x3, x2), iv_mul_int(x, 2)), iv_from_int(1));
}

static void build_klein_geom(KleinGeom *G) {
    /* Exact bisection of eta^3 + eta^2 - 2*eta - 1 = 0 on [1, 2] (strictly increasing since f'(x)=3x^2+2x-2 > 0): */
    i128 lo = SCALE, hi = 2 * SCALE;
    for (int it = 0; it < 60 && hi - lo > 1; it++) {
        i128 mid = lo + ((hi - lo) >> 1);
        Iv fm = eval_eta_poly(iv_make(mid, mid));
        if (fm.hi < 0) lo = mid;
        else if (fm.lo > 0) hi = mid;
        else break;
    }
    /* Rigorous IVT check: f(lo) < 0 and f(hi) > 0! */
    if (!(eval_eta_poly(iv_make(lo, lo)).hi < 0 && eval_eta_poly(iv_make(hi, hi)).lo > 0)) {
        die("eta bisection IVT check failed");
    }
    G->eta = iv_make(lo, hi);
    Iv eta = G->eta;
    Iv eta2 = iv_sqr(eta);
    Iv one = iv_from_int(1);
    Iv c1 = iv_div_int(eta, 2);
    Iv c2 = iv_div_int(iv_sub(eta2, iv_from_int(2)), 2);
    Iv c3 = iv_div_int(iv_add(iv_sub(iv_neg(eta2), eta), one), 2);
    Iv s1 = iv_sqrt(iv_sub(one, iv_sqr(c1)));
    Iv s2 = iv_mul_int(iv_mul(s1, c1), 2);
    Iv s3 = iv_sqrt(iv_sub(one, iv_sqr(c3)));

    G->cs[0] = one; G->cs[1] = c1; G->cs[2] = c2; G->cs[3] = c3; G->cs[4] = c3; G->cs[5] = c2; G->cs[6] = c1;
    G->sn[0] = iv_from_int(0); G->sn[1] = s1; G->sn[2] = s2; G->sn[3] = s3;
    G->sn[4] = iv_neg(s3); G->sn[5] = iv_neg(s2); G->sn[6] = iv_neg(s1);

    G->c_pi7 = iv_div_int(iv_sub(iv_add(eta2, eta), one), 2);
    G->s_pi7 = iv_sqrt(iv_sub(one, iv_sqr(G->c_pi7)));
    G->t_pi7 = iv_div(G->s_pi7, G->c_pi7);
    G->rm = iv_sqrt(iv_sub(one, iv_mul_int(iv_sqr(G->s_pi7), 4)));

    Iv sq2 = iv_sqrt(iv_from_int(2));
    Iv sq3 = iv_sqrt(iv_from_int(3));
    Iv sq7 = iv_sqrt(iv_from_int(7));
    Iv sq27 = iv_sqrt(iv_from_rat(2, 7));
    Iv sq56 = iv_sqrt(iv_from_int(56));
    Iv z0 = iv_from_int(0);

    /* Real 7-point DFT F7[7][7]: */
    Iv F7[7][7];
    Iv inv_s7 = iv_inv(sq7);
    for (int j = 0; j < 7; j++) F7[0][j] = inv_s7;
    for (int k = 1; k <= 3; k++) {
        for (int j = 0; j < 7; j++) {
            F7[2 * k - 1][j] = iv_mul(sq27, G->cs[(k * j) % 7]);
            F7[2 * k][j]     = iv_mul(sq27, G->sn[(k * j) % 7]);
        }
    }

    /* Permutation P3 for r3 (x -> 1/x): 0<->7, 1->1, 2<->4, 3<->5, 6->6 */
    int p3[8] = {7, 1, 4, 5, 2, 3, 6, 0};

    /* 1. R3_7p = Q7 * P3 * Q7^T: */
    Iv Q7[7][8];
    Iv inv_s56 = iv_inv(sq56);
    for (int j = 0; j < 7; j++) Q7[0][j] = inv_s56;
    Q7[0][7] = iv_mul_int(inv_s56, -7);
    for (int r = 1; r < 7; r++) {
        for (int j = 0; j < 7; j++) Q7[r][j] = F7[r][j];
        Q7[r][7] = z0;
    }
    for (int r = 0; r < 7; r++) {
        for (int c = 0; c < 7; c++) {
            Iv acc = z0;
            for (int j = 0; j < 8; j++) {
                acc = iv_add(acc, iv_mul(Q7[r][p3[j]], Q7[c][j]));
            }
            G->R3_7p[r][c] = acc;
        }
    }

    /* 2. R3_8p = Re(W8^H * R3_m * W8) with verified zero imaginary part: */
    Iv W8r[8][8], W8i[8][8];
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++) { W8r[i][j] = z0; W8i[i][j] = z0; }
    Iv inv_s14 = iv_inv(iv_mul(sq7, sq2));
    Iv inv_s2 = iv_inv(sq2);
    for (int j = 0; j < 7; j++) {
        W8r[j][0] = inv_s14;
        W8i[j][1] = inv_s14;
    }
    W8r[7][0] = inv_s2;
    W8i[7][1] = iv_neg(inv_s2);
    for (int k = 1; k <= 3; k++) {
        Iv ak = iv_div(iv_add(iv_mul_int(G->cs[k], 6), one), iv_mul_int(sq7, 2));
        Iv bk = iv_div(iv_mul(sq3, iv_sub(G->cs[(3 * k) % 7], G->cs[(2 * k) % 7])), sq7);
        if (bk.lo <= 0 && bk.hi >= 0) die("bk straddles zero");
        Iv rk = iv_sqrt(iv_div_int(iv_add(one, ak), 2));
        Iv ik = iv_sqrt(iv_div_int(iv_sub(one, ak), 2));
        if (bk.hi < 0) ik = iv_neg(ik);
        for (int j = 0; j < 7; j++) {
            W8r[j][2 * k]     = iv_mul(rk, F7[2 * k - 1][j]);
            W8i[j][2 * k]     = iv_mul(ik, F7[2 * k - 1][j]);
            W8r[j][2 * k + 1] = iv_mul(rk, F7[2 * k][j]);
            W8i[j][2 * k + 1] = iv_mul(ik, F7[2 * k][j]);
        }
    }
    /* R3_m entries: */
    Iv R3mr[8][8], R3mi[8][8];
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++) { R3mr[i][j] = z0; R3mi[i][j] = z0; }
    for (int j = 0; j < 8; j++) R3mr[p3[j]][j] = one;
    Iv z3r = iv_from_rat(-1, 2);
    Iv z3i = iv_div_int(sq3, 2);
    R3mr[2][4] = z3r; R3mi[2][4] = iv_neg(z3i);
    R3mr[4][2] = z3r; R3mi[4][2] = z3i;
    R3mr[3][5] = z3r; R3mi[3][5] = z3i;
    R3mr[5][3] = z3r; R3mi[5][3] = iv_neg(z3i);

    /* T = R3_m * W8, then R3_8p = W8^H * T: */
    Iv Tr[8][8], Ti[8][8];
    for (int i = 0; i < 8; i++) {
        for (int j = 0; j < 8; j++) {
            Iv rr = z0, ii = z0;
            for (int l = 0; l < 8; l++) {
                if (R3mr[i][l].lo == 0 && R3mr[i][l].hi == 0 && R3mi[i][l].lo == 0 && R3mi[i][l].hi == 0) continue;
                rr = iv_add(rr, iv_sub(iv_mul(R3mr[i][l], W8r[l][j]), iv_mul(R3mi[i][l], W8i[l][j])));
                ii = iv_add(ii, iv_add(iv_mul(R3mr[i][l], W8i[l][j]), iv_mul(R3mi[i][l], W8r[l][j])));
            }
            Tr[i][j] = rr; Ti[i][j] = ii;
        }
    }
    for (int i = 0; i < 8; i++) {
        for (int j = 0; j < 8; j++) {
            Iv rr = z0, ii = z0;
            for (int l = 0; l < 8; l++) {
                /* conj(W8[l][i]) * T[l][j] = (W8r - i W8i)(Tr + i Ti) */
                rr = iv_add(rr, iv_add(iv_mul(W8r[l][i], Tr[l][j]), iv_mul(W8i[l][i], Ti[l][j])));
                ii = iv_add(ii, iv_sub(iv_mul(W8r[l][i], Ti[l][j]), iv_mul(W8i[l][i], Tr[l][j])));
            }
            if (ii.lo > 0 || ii.hi < 0 || iv_abs_max_i128(ii) > ((i128)1 << 16)) {
                die("R3_8p imaginary part nonzero!");
            }
            G->R3_8p[i][j] = rr;
        }
    }

    /* 3. R3_6p = R1_6p * Re(U6^H * S6 * U6): */
    Iv S3[3][3];
    Iv a3 = iv_div(iv_mul_int(G->sn[2], -2), sq7);
    Iv b3 = iv_div(iv_mul_int(G->sn[1], -2), sq7);
    Iv c3s = iv_div(iv_mul_int(G->sn[3], 2), sq7);
    S3[0][0] = a3;  S3[0][1] = b3;  S3[0][2] = c3s;
    S3[1][0] = b3;  S3[1][1] = c3s; S3[1][2] = a3;
    S3[2][0] = c3s; S3[2][1] = a3;  S3[2][2] = b3;
    int pr[6][2] = {{0,0},{1,1},{2,2},{1,2},{2,0},{0,1}};
    Iv S6[6][6];
    for (int r = 0; r < 6; r++) {
        int i = pr[r][0], j = pr[r][1];
        for (int c = 0; c < 6; c++) {
            int k = pr[c][0], l = pr[c][1];
            if (i == j && k == l) S6[r][c] = iv_mul(S3[i][k], S3[j][l]);
            else if (i == j || k == l) S6[r][c] = iv_mul(sq2, iv_mul(S3[i][k], S3[j][l]));
            else S6[r][c] = iv_add(iv_mul(S3[i][k], S3[j][l]), iv_mul(S3[i][l], S3[j][k]));
        }
    }
    Iv U6r[6][6], U6i[6][6];
    for (int i = 0; i < 6; i++)
        for (int j = 0; j < 6; j++) { U6r[i][j] = z0; U6i[i][j] = z0; }
    int ab[3][2] = {{2, 3}, {0, 4}, {5, 1}};
    for (int k = 0; k < 3; k++) {
        int a = ab[k][0], b = ab[k][1];
        U6r[a][2 * k]     = inv_s2; U6r[b][2 * k]     = inv_s2;
        U6i[a][2 * k + 1] = inv_s2; U6i[b][2 * k + 1] = iv_neg(inv_s2);
    }
    Iv S6r[6][6];
    for (int i = 0; i < 6; i++) {
        for (int j = 0; j < 6; j++) {
            Iv rr = z0, ii = z0;
            for (int p = 0; p < 6; p++) {
                for (int q = 0; q < 6; q++) {
                    /* conj(U6[p][i]) * S6[p][q] * U6[q][j] */
                    Iv ur = iv_add(iv_mul(U6r[p][i], U6r[q][j]), iv_mul(U6i[p][i], U6i[q][j]));
                    Iv ui = iv_sub(iv_mul(U6r[p][i], U6i[q][j]), iv_mul(U6i[p][i], U6r[q][j]));
                    rr = iv_add(rr, iv_mul(S6[p][q], ur));
                    ii = iv_add(ii, iv_mul(S6[p][q], ui));
                }
            }
            if (ii.lo > 0 || ii.hi < 0 || iv_abs_max_i128(ii) > ((i128)1 << 16)) {
                die("R3_6p imaginary part nonzero!");
            }
            S6r[i][j] = rr;
        }
    }
    for (int i = 0; i < 6; i++) {
        for (int j = 0; j < 6; j++) {
            G->R3_6p[i][j] = (i % 2 == 0) ? S6r[i][j] : iv_neg(S6r[i][j]);
        }
    }
}

/* ========================================================================= */
/* Certificate Structure & Strict Mod-7 D_7-Equivariance Validation          */
/* ========================================================================= */

#define MAX_MODES 64
#define MAX_NRAD  32
#define MAX_M     48
#define MAX_TERMS 256

typedef struct {
    int kind; /* 0 = cos0, 1 = pair */
    int pos;
    int m;
    int sgn;
} EigMode;

typedef struct {
    int pos;
    int n;
    int sgn;
} QMode;

typedef struct {
    int a; /* 0..5 */
    int i; /* 0..7 */
    int j; /* i..7 */
    Iv w;  /* symmetric weight (includes factor 2 when i != j) */
} TensorTerm;

typedef struct {
    int M_ang, N_rad, N_Q;
    Iv tau_in, tau_out;
    /* rep8p */
    Iv lam1;
    int n_8p;
    EigMode m_8p[MAX_MODES];
    Iv c_8p[MAX_MODES];
    Iv a_8p[MAX_MODES][MAX_NRAD + 2];
    /* rep7p */
    Iv lam2;
    int n_7p;
    EigMode m_7p[MAX_MODES];
    Iv c_7p[MAX_MODES];
    Iv a_7p[MAX_MODES][MAX_NRAD + 2];
    /* Q_plus */
    int n_Qp;
    QMode m_Qp[MAX_MODES];
    Iv c_Qp[MAX_MODES];
    /* Exact G-invariant trilinear tensors W_plus and W_minus (passed as exact i128 intervals) */
    int n_wp, n_wm;
    TensorTerm wp[MAX_TERMS];
    TensorTerm wm[MAX_TERMS];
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
    char tok[128], tok2[128];
    if (fscanf(fp, "%d %d %d", &C->M_ang, &C->N_rad, &C->N_Q) != 3) die("parse header");
    if (C->M_ang > MAX_M || C->N_rad > MAX_NRAD || C->N_Q > MAX_M) die("header bounds");
    if (fscanf(fp, "%127s", tok) != 1) die("parse tau_in"); C->tau_in = iv_from_dec_str(tok);
    if (fscanf(fp, "%127s", tok) != 1) die("parse tau_out"); C->tau_out = iv_from_dec_str(tok);

    /* rep8p */
    if (fscanf(fp, "%127s %d", tok, &C->n_8p) != 2) die("parse 8p hdr");
    if (C->n_8p <= 0 || C->n_8p > MAX_MODES) die("8p mode count");
    C->lam1 = iv_from_dec_str(tok);
    for (int i = 0; i < C->n_8p; i++) {
        int kind, pos, m, sgn;
        if (fscanf(fp, "%d %d %d %d %127s", &kind, &pos, &m, &sgn, tok) != 5) die("parse 8p mode");
        if (m < 0 || m > C->M_ang) die("8p m range");
        if (kind == 0) {
            if (!((pos == 0 || pos == 1) && (m % 7) == 0 && sgn == 1)) die("D7 congruence failed: rep8p.cos0");
        } else if (kind == 1) {
            if (!(pos == 2 || pos == 4 || pos == 6)) die("D7 pos failed: rep8p.pair");
            int k = pos / 2;
            if (!(m >= 1 && (((m % 7) == k && sgn == 1) || ((m % 7) == (7 - k) && sgn == -1)))) {
                die("D7 congruence failed: rep8p.pair");
            }
        } else die("invalid mode kind");
        C->m_8p[i].kind = kind; C->m_8p[i].pos = pos; C->m_8p[i].m = m; C->m_8p[i].sgn = sgn;
        C->c_8p[i] = iv_from_dec_str(tok);
        compute_radial_poly(C->lam1, m, C->N_rad, C->a_8p[i]);
    }

    /* rep7p */
    if (fscanf(fp, "%127s %d", tok, &C->n_7p) != 2) die("parse 7p hdr");
    if (C->n_7p <= 0 || C->n_7p > MAX_MODES) die("7p mode count");
    C->lam2 = iv_from_dec_str(tok);
    for (int i = 0; i < C->n_7p; i++) {
        int kind, pos, m, sgn;
        if (fscanf(fp, "%d %d %d %d %127s", &kind, &pos, &m, &sgn, tok) != 5) die("parse 7p mode");
        if (m < 0 || m > C->M_ang) die("7p m range");
        if (kind == 0) {
            if (!(pos == 0 && (m % 7) == 0 && sgn == 1)) die("D7 congruence failed: rep7p.cos0");
        } else if (kind == 1) {
            if (!(pos == 1 || pos == 3 || pos == 5)) die("D7 pos failed: rep7p.pair");
            int k = (pos + 1) / 2;
            if (!(m >= 1 && (((m % 7) == k && sgn == 1) || ((m % 7) == (7 - k) && sgn == -1)))) {
                die("D7 congruence failed: rep7p.pair");
            }
        } else die("invalid mode kind");
        C->m_7p[i].kind = kind; C->m_7p[i].pos = pos; C->m_7p[i].m = m; C->m_7p[i].sgn = sgn;
        C->c_7p[i] = iv_from_dec_str(tok);
        compute_radial_poly(C->lam2, m, C->N_rad, C->a_7p[i]);
    }

    /* Q_plus */
    if (fscanf(fp, "%d", &C->n_Qp) != 1) die("parse Q hdr");
    if (C->n_Qp <= 0 || C->n_Qp > MAX_MODES) die("Q mode count");
    for (int i = 0; i < C->n_Qp; i++) {
        int pos, n, sgn;
        if (fscanf(fp, "%d %d %d %127s", &pos, &n, &sgn, tok) != 4) die("parse Q mode");
        if (!(pos == 0 || pos == 2 || pos == 4)) die("D7 pos failed: Q_plus");
        if (n < 0 || n > C->N_Q) die("Q n range");
        int k = pos / 2 + 1;
        int r = (n + 2) % 7;
        if (!((r == k && sgn == -1) || (r == (7 - k) && sgn == 1))) die("D7 congruence failed: Q_plus");
        C->m_Qp[i].pos = pos; C->m_Qp[i].n = n; C->m_Qp[i].sgn = sgn;
        C->c_Qp[i] = iv_from_dec_str(tok);
    }

    /* Sparse exact i128 interval tensors W_plus and W_minus */
    if (fscanf(fp, "%d", &C->n_wp) != 1) die("parse n_wp");
    if (C->n_wp <= 0 || C->n_wp > MAX_TERMS) die("n_wp range");
    for (int t = 0; t < C->n_wp; t++) {
        int a, i, j;
        if (fscanf(fp, "%d %d %d %127s %127s", &a, &i, &j, tok, tok2) != 5) die("parse wp term");
        if (a < 0 || a >= 6 || i < 0 || i >= 8 || j < i || j >= 8) die("wp index range");
        C->wp[t].a = a; C->wp[t].i = i; C->wp[t].j = j;
        C->wp[t].w = iv_make(parse_i128(tok), parse_i128(tok2));
    }
    if (fscanf(fp, "%d", &C->n_wm) != 1) die("parse n_wm");
    if (C->n_wm <= 0 || C->n_wm > MAX_TERMS) die("n_wm range");
    for (int t = 0; t < C->n_wm; t++) {
        int a, i, j;
        if (fscanf(fp, "%d %d %d %127s %127s", &a, &i, &j, tok, tok2) != 5) die("parse wm term");
        if (a < 0 || a >= 6 || i < 0 || i >= 8 || j < i || j >= 8) die("wm index range");
        C->wm[t].a = a; C->wm[t].i = i; C->wm[t].j = j;
        C->wm[t].w = iv_make(parse_i128(tok), parse_i128(tok2));
    }
    fclose(fp);
}

/* ========================================================================= */
/* Fast Jet3 & Jet2 Polynomial Evaluators                                    */
/* ========================================================================= */

typedef struct { Iv u0; Jet3 du, du2, du3; } UPre3;
typedef struct { Iv zr[MAX_M + 2], zi[MAX_M + 2]; Jet3 dx, dy, dz2_r, dz2_i, dz3_r, dz3_i; } ZPre3;

static UPre3 pre_u3(Jet3 u) {
    UPre3 p; p.u0 = u.c00; p.du = u; p.du.c00 = iv_from_int(0);
    p.du2 = j3_mul(p.du, p.du); p.du3 = j3_mul(p.du2, p.du);
    return p;
}

static Jet3 eval_rad3(const Iv *a, const UPre3 *up, int N_rad) {
    Iv z0 = iv_from_int(0), r0 = a[N_rad], r1 = z0, r2 = z0, r3 = z0, u0 = up->u0;
    for (int n = N_rad - 1; n >= 0; n--) {
        r3 = iv_add(iv_mul(r3, u0), r2);
        r2 = iv_add(iv_mul(r2, u0), r1);
        r1 = iv_add(iv_mul(r1, u0), r0);
        r0 = iv_add(iv_mul(r0, u0), a[n]);
    }
    return j3_add_c(j3_add(j3_add(j3_scale(up->du, r1), j3_scale(up->du2, r2)), j3_scale(up->du3, r3)), r0);
}

static ZPre3 pre_z3(Jet3 jx, Jet3 jy, int max_m) {
    ZPre3 z; Iv x0 = jx.c00, y0 = jy.c00;
    z.zr[0] = iv_from_int(1); z.zi[0] = iv_from_int(0);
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
    if (m == 0) { *out_re = j3_const(iv_from_int(1)); *out_im = j3_const(iv_from_int(0)); return; }
    Jet3 re = j3_const(zp->zr[m]), im = j3_const(zp->zi[m]);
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
    *out_re = re; *out_im = im;
}

static void eval_r3_j3(Jet3 jx, Jet3 jy, Iv rm, Jet3 *rx, Jet3 *ry) {
    Iv one = iv_from_int(1);
    Jet3 omrx = j3_add_c(j3_neg(j3_scale(jx, rm)), one);
    Jet3 ry_s = j3_scale(jy, rm);
    Jet3 invd = j3_inv(j3_add(j3_mul(omrx, omrx), j3_mul(ry_s, ry_s)));
    Jet3 rmx = j3_add_c(j3_neg(jx), rm);
    *rx = j3_mul(j3_add(j3_mul(rmx, omrx), j3_mul(ry_s, jy)), invd);
    *ry = j3_mul(j3_scale(jy, iv_sub(one, iv_mul(rm, rm))), invd);
}

static void eval_eig_j3(Jet3 jx, Jet3 jy, int d, int n_m, const EigMode *ms,
                        const Iv *cs_c, const Iv a_arr[][MAX_NRAD + 2], int M_ang, int N_rad, Jet3 *out) {
    Jet3 t2 = j3_add(j3_mul(jx, jx), j3_mul(jy, jy));
    UPre3 up = pre_u3(t2);
    ZPre3 zp = pre_z3(jx, jy, M_ang);
    Iv z0 = iv_from_int(0);
    for (int k = 0; k < d; k++) out[k] = j3_const(z0);
    for (int j = 0; j < n_m; j++) {
        Jet3 R = eval_rad3(a_arr[j], &up, N_rad);
        Jet3 re, im; eval_zpow3(&zp, ms[j].m, &re, &im);
        Iv cj = cs_c[j];
        int p = ms[j].pos;
        if (ms[j].kind == 0) {
            out[p] = j3_add(out[p], j3_scale(j3_mul(R, re), cj));
        } else {
            Iv scj = (ms[j].sgn == 1) ? cj : iv_neg(cj);
            out[p]     = j3_add(out[p],     j3_scale(j3_mul(R, re), cj));
            out[p + 1] = j3_add(out[p + 1], j3_scale(j3_mul(R, im), scj));
        }
    }
}

static void eval_Qp_j3(Jet3 jx, Jet3 jy, const Cert *C, Jet3 qr[6], Jet3 qi[6]) {
    ZPre3 zp = pre_z3(jx, jy, C->N_Q);
    Iv z0 = iv_from_int(0);
    for (int a = 0; a < 6; a++) { qr[a] = j3_const(z0); qi[a] = j3_const(z0); }
    for (int j = 0; j < C->n_Qp; j++) {
        Jet3 re, im; eval_zpow3(&zp, C->m_Qp[j].n, &re, &im);
        Iv cj = C->c_Qp[j];
        int p = C->m_Qp[j].pos;
        Iv scj = (C->m_Qp[j].sgn == 1) ? cj : iv_neg(cj);
        /* v0[p] = zn, v0[p+1] = i*sgn*zn = (-sgn*im) + i*(sgn*re) */
        qr[p]     = j3_add(qr[p],     j3_scale(re, cj));
        qi[p]     = j3_add(qi[p],     j3_scale(im, cj));
        qr[p + 1] = j3_sub(qr[p + 1], j3_scale(im, scj));
        qi[p + 1] = j3_add(qi[p + 1], j3_scale(re, scj));
    }
}

static void j3_enclose_val_grad(Jet3 jm, Jet3 jb, Iv hx, Iv hy, Iv *v_out, Iv *fx_out, Iv *fy_out) {
    Iv U = iv_make(-hx.hi, hx.hi), V = iv_make(-hy.hi, hy.hi);
    Iv hx2 = iv_sqr(hx), hy2 = iv_sqr(hy), hxy = iv_mul(hx, hy);
    Iv U2 = iv_make(0, hx2.hi), V2 = iv_make(0, hy2.hi), UV = iv_make(-hxy.hi, hxy.hi);
    Iv hx3 = iv_mul(hx2, hx), hy3 = iv_mul(hy2, hy), hx2y = iv_mul(hx2, hy), hxy2 = iv_mul(hx, hy2);
    Iv U3 = iv_make(-hx3.hi, hx3.hi), U2V = iv_make(-hx2y.hi, hx2y.hi);
    Iv UV2 = iv_make(-hxy2.hi, hxy2.hi), V3 = iv_make(-hy3.hi, hy3.hi);

    Iv val = jm.c00;
    val = iv_add(val, iv_mul(jm.c10, U)); val = iv_add(val, iv_mul(jm.c01, V));
    val = iv_add(val, iv_mul(jm.c20, U2)); val = iv_add(val, iv_mul(jm.c11, UV)); val = iv_add(val, iv_mul(jm.c02, V2));
    val = iv_add(val, iv_mul(jb.c30, U3)); val = iv_add(val, iv_mul(jb.c21, U2V));
    val = iv_add(val, iv_mul(jb.c12, UV2)); val = iv_add(val, iv_mul(jb.c03, V3));

    Iv fx = jm.c10;
    fx = iv_add(fx, iv_mul(iv_mul_int(jm.c20, 2), U)); fx = iv_add(fx, iv_mul(jm.c11, V));
    fx = iv_add(fx, iv_mul(iv_mul_int(jb.c30, 3), U2)); fx = iv_add(fx, iv_mul(iv_mul_int(jb.c21, 2), UV));
    fx = iv_add(fx, iv_mul(jb.c12, V2));

    Iv fy = jm.c01;
    fy = iv_add(fy, iv_mul(jm.c11, U)); fy = iv_add(fy, iv_mul(iv_mul_int(jm.c02, 2), V));
    fy = iv_add(fy, iv_mul(jb.c21, U2)); fy = iv_add(fy, iv_mul(iv_mul_int(jb.c12, 2), UV));
    fy = iv_add(fy, iv_mul(iv_mul_int(jb.c03, 3), V2));

    *v_out = val; *fx_out = fx; *fy_out = fy;
}

/* ========================================================================= */
/* Phase A: Quintic Hermite PoU                                              */
/* ========================================================================= */

static Iv p_quintic_val(Iv s) {
    Iv s2 = iv_sqr(s), s3 = iv_mul(s2, s);
    Iv inner = iv_add(iv_sub(iv_from_int(10), iv_mul_int(s, 15)), iv_mul_int(s2, 6));
    return iv_sub(iv_from_int(1), iv_mul(s3, inner));
}

static Iv p_quintic_d1(Iv s) {
    Iv sl = iv_make(s.lo, s.lo), sh = iv_make(s.hi, s.hi);
    Iv vl = iv_mul_int(iv_mul(iv_sqr(sl), iv_sqr(iv_sub(iv_from_int(1), sl))), -30);
    Iv vh = iv_mul_int(iv_mul(iv_sqr(sh), iv_sqr(iv_sub(iv_from_int(1), sh))), -30);
    Iv r = iv_hull(vl, vh);
    i128 half = SCALE >> 1;
    if (s.lo <= half && s.hi >= half) r = iv_hull(r, iv_from_rat(-15, 8));
    return r;
}

static Iv p_quintic_d2(Iv s) {
    Iv sq3 = iv_sqrt(iv_from_int(3));
    Iv crit1 = iv_div_int(iv_sub(iv_from_int(3), sq3), 6);
    Iv crit2 = iv_div_int(iv_add(iv_from_int(3), sq3), 6);
    Iv ext = iv_div_int(iv_mul_int(sq3, 10), 3);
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
    Iv psi1 = iv_mul(p_quintic_d1(s_cl), inv_w);
    Iv psi2 = iv_mul(p_quintic_d2(s_cl), iv_mul(inv_w, inv_w));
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
    Jet2 dx = j2_add_c(jx, iv_neg(wx)), dy = j2_add_c(jy, iv_neg(wy));
    Jet2 num = j2_add(j2_mul(dx, dx), j2_mul(dy, dy));
    Jet2 dr = j2_add_c(j2_sub(j2_neg(j2_scale(jx, wx)), j2_scale(jy, wy)), iv_from_int(1));
    Jet2 di = j2_sub(j2_scale(jx, wy), j2_scale(jy, wx));
    return j2_div(num, j2_add(j2_mul(dr, dr), j2_mul(di, di)));
}

/* ========================================================================= */
/* Phase C: Jet2 Evaluators for 2D Midpoint Quadrature on T_{2,3,7}          */
/* ========================================================================= */

typedef struct { Iv u0; Jet2 du, du2; } UPre2;
typedef struct { Iv zr[MAX_M + 3], zi[MAX_M + 3]; Jet2 dx, dy, dz2_r, dz2_i; } ZPre2;

static UPre2 pre_u2(Jet2 u) {
    UPre2 p; p.u0 = u.c00; p.du = u; p.du.c00 = iv_from_int(0); p.du2 = j2_mul(p.du, p.du); return p;
}

static void eval_rad2_with_deriv(const Iv *a, const UPre2 *up, int N_rad, Jet2 *R_out, Jet2 *Rp_out) {
    Iv z0 = iv_from_int(0), r0 = a[N_rad], r1 = z0, r2 = z0, r3 = z0, u0 = up->u0;
    for (int n = N_rad - 1; n >= 0; n--) {
        r3 = iv_add(iv_mul(r3, u0), r2);
        r2 = iv_add(iv_mul(r2, u0), r1);
        r1 = iv_add(iv_mul(r1, u0), r0);
        r0 = iv_add(iv_mul(r0, u0), a[n]);
    }
    *R_out = j2_add_c(j2_add(j2_scale(up->du, r1), j2_scale(up->du2, r2)), r0);
    if (Rp_out) *Rp_out = j2_add_c(j2_add(j2_scale(up->du, iv_mul_int(r2, 2)), j2_scale(up->du2, iv_mul_int(r3, 3))), r1);
}

static ZPre2 pre_z2(Jet2 jx, Jet2 jy, int max_m) {
    ZPre2 z; Iv x0 = jx.c00, y0 = jy.c00;
    z.zr[0] = iv_from_int(1); z.zi[0] = iv_from_int(0);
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
    if (m == 0) { *out_re = j2_const(iv_from_int(1)); *out_im = j2_const(iv_from_int(0)); return; }
    Jet2 re = j2_const(zp->zr[m]), im = j2_const(zp->zi[m]);
    Iv c1r = iv_mul_int(zp->zr[m - 1], m), c1i = iv_mul_int(zp->zi[m - 1], m);
    re = j2_sub(j2_add(re, j2_scale(zp->dx, c1r)), j2_scale(zp->dy, c1i));
    im = j2_add(j2_add(im, j2_scale(zp->dx, c1i)), j2_scale(zp->dy, c1r));
    if (m >= 2) {
        int64_t b2 = (int64_t)m * (m - 1) / 2;
        Iv c2r = iv_mul_int(zp->zr[m - 2], b2), c2i = iv_mul_int(zp->zi[m - 2], b2);
        re = j2_sub(j2_add(re, j2_scale(zp->dz2_r, c2r)), j2_scale(zp->dz2_i, c2i));
        im = j2_add(j2_add(im, j2_scale(zp->dz2_r, c2i)), j2_scale(zp->dz2_i, c2r));
    }
    *out_re = re; *out_im = im;
}

static void mode_val_dz_j2(int m, const Iv *a, const UPre2 *up, int N_rad,
                           Jet2 xj, Jet2 yj, const ZPre2 *zp,
                           Jet2 *u_out, Jet2 *dur_out, Jet2 *dui_out,
                           Jet2 *v_out, Jet2 *dvr_out, Jet2 *dvi_out) {
    Jet2 R, Rp, zmr, zmi, zzr, zzi;
    eval_rad2_with_deriv(a, up, N_rad, &R, &Rp);
    eval_zpow2(zp, m, &zmr, &zmi);
    eval_zpow2(zp, m + 1, &zzr, &zzi);
    *u_out = j2_mul(R, zmr);
    if (v_out) *v_out = j2_mul(R, zmi);
    Jet2 czr = j2_add(j2_mul(xj, zmr), j2_mul(yj, zmi));
    Jet2 czi = j2_sub(j2_mul(xj, zmi), j2_mul(yj, zmr));
    Jet2 dzfr, dzfi;
    if (m >= 1) {
        Jet2 zm1r, zm1i; eval_zpow2(zp, m - 1, &zm1r, &zm1i);
        dzfr = j2_add(j2_mul(Rp, czr), j2_scale_int(j2_mul(R, zm1r), m));
        dzfi = j2_add(j2_mul(Rp, czi), j2_scale_int(j2_mul(R, zm1i), m));
    } else {
        dzfr = j2_mul(Rp, czr); dzfi = j2_mul(Rp, czi);
    }
    Jet2 dzbr = j2_mul(Rp, zzr), dzbi = j2_mul(Rp, zzi);
    *dur_out = j2_div_int(j2_add(dzfr, dzbr), 2);
    *dui_out = j2_div_int(j2_sub(dzfi, dzbi), 2);
    if (dvr_out && dvi_out) {
        *dvr_out = j2_div_int(j2_add(dzfi, dzbi), 2);
        *dvi_out = j2_div_int(j2_sub(dzbr, dzfr), 2);
    }
}

static Jet2 re_prod3_j2(Jet2 ar, Jet2 ai, Jet2 br, Jet2 bi, Jet2 cr, Jet2 ci) {
    Jet2 p12r = j2_sub(j2_mul(ar, br), j2_mul(ai, bi));
    Jet2 p12i = j2_add(j2_mul(ar, bi), j2_mul(ai, br));
    return j2_sub(j2_mul(p12r, cr), j2_mul(p12i, ci));
}

static void eval_integrands_sv_j2(Jet2 sj, Jet2 vj, const Cert *C, const KleinGeom *G,
                                  Jet2 ints[6], Jet2 *q2_rho2_out) {
    Iv one = iv_from_int(1), z0 = iv_from_int(0);
    Jet2 msj = j2_scale(sj, G->t_pi7);
    Jet2 q2j = j2_add_c(j2_mul(msj, msj), one);
    Iv rm2 = iv_sqr(G->rm);
    Jet2 rad = j2_sqrt(j2_add_c(j2_neg(j2_scale(q2j, rm2)), one));
    Jet2 xmax = j2_div(j2_add_c(j2_neg(rad), one), j2_scale(q2j, G->rm));
    Jet2 xj = j2_mul(vj, xmax);
    Jet2 yj = j2_mul(msj, xj);
    Jet2 jac_dxdy = j2_scale(j2_mul(vj, j2_mul(xmax, xmax)), iv_mul_int(G->t_pi7, 336));

    Jet2 t2j = j2_add(j2_mul(xj, xj), j2_mul(yj, yj));
    Jet2 omr2 = j2_add_c(j2_neg(t2j), one);
    Jet2 omr2_sq = j2_mul(omr2, omr2);
    Jet2 rhoj = j2_scale_int(j2_inv(omr2_sq), 4);
    Jet2 inv_rho = j2_div_int(omr2_sq, 4);
    Jet2 jac_dA = j2_mul(jac_dxdy, rhoj);

    UPre2 up = pre_u2(t2j);
    int max_m = (C->M_ang > C->N_Q ? C->M_ang : C->N_Q) + 1;
    ZPre2 zp = pre_z2(xj, yj, max_m);

    /* rep8p: phi[0..7] and dzp[0..7] */
    Jet2 p[8], dzpr[8], dzpi[8];
    for (int k = 0; k < 8; k++) { p[k] = j2_const(z0); dzpr[k] = j2_const(z0); dzpi[k] = j2_const(z0); }
    for (int j = 0; j < C->n_8p; j++) {
        Iv cj = C->c_8p[j];
        int pos = C->m_8p[j].pos;
        if (C->m_8p[j].kind == 0) {
            Jet2 u, dr, di;
            mode_val_dz_j2(C->m_8p[j].m, C->a_8p[j], &up, C->N_rad, xj, yj, &zp, &u, &dr, &di, NULL, NULL, NULL);
            p[pos]    = j2_add(p[pos],    j2_scale(u, cj));
            dzpr[pos] = j2_add(dzpr[pos], j2_scale(dr, cj));
            dzpi[pos] = j2_add(dzpi[pos], j2_scale(di, cj));
        } else {
            Jet2 u, dur, dui, v, dvr, dvi;
            mode_val_dz_j2(C->m_8p[j].m, C->a_8p[j], &up, C->N_rad, xj, yj, &zp, &u, &dur, &dui, &v, &dvr, &dvi);
            Iv scj = (C->m_8p[j].sgn == 1) ? cj : iv_neg(cj);
            p[pos]        = j2_add(p[pos],        j2_scale(u, cj));
            dzpr[pos]     = j2_add(dzpr[pos],     j2_scale(dur, cj));
            dzpi[pos]     = j2_add(dzpi[pos],     j2_scale(dui, cj));
            p[pos + 1]    = j2_add(p[pos + 1],    j2_scale(v, scj));
            dzpr[pos + 1] = j2_add(dzpr[pos + 1], j2_scale(dvr, scj));
            dzpi[pos + 1] = j2_add(dzpi[pos + 1], j2_scale(dvi, scj));
        }
    }

    /* rep7p: just L^2 norm squared sum u_k^2 */
    Jet2 u7[7];
    for (int k = 0; k < 7; k++) u7[k] = j2_const(z0);
    for (int j = 0; j < C->n_7p; j++) {
        Jet2 R, zmr, zmi;
        eval_rad2_with_deriv(C->a_7p[j], &up, C->N_rad, &R, NULL);
        eval_zpow2(&zp, C->m_7p[j].m, &zmr, &zmi);
        Iv cj = C->c_7p[j];
        int pos = C->m_7p[j].pos;
        if (C->m_7p[j].kind == 0) {
            u7[pos] = j2_add(u7[pos], j2_scale(j2_mul(R, zmr), cj));
        } else {
            Iv scj = (C->m_7p[j].sgn == 1) ? cj : iv_neg(cj);
            u7[pos]     = j2_add(u7[pos],     j2_scale(j2_mul(R, zmr), cj));
            u7[pos + 1] = j2_add(u7[pos + 1], j2_scale(j2_mul(R, zmi), scj));
        }
    }

    /* Q_plus and Q_minus = i J_6 Q_plus => mu^+ = conj(q^+)/rho, mu^- = -i J_6 mu^+! */
    Jet2 qr[6], qi[6];
    for (int a = 0; a < 6; a++) { qr[a] = j2_const(z0); qi[a] = j2_const(z0); }
    for (int j = 0; j < C->n_Qp; j++) {
        Jet2 re, im; eval_zpow2(&zp, C->m_Qp[j].n, &re, &im);
        Iv cj = C->c_Qp[j];
        int pos = C->m_Qp[j].pos;
        Iv scj = (C->m_Qp[j].sgn == 1) ? cj : iv_neg(cj);
        qr[pos]     = j2_add(qr[pos],     j2_scale(re, cj));
        qi[pos]     = j2_add(qi[pos],     j2_scale(im, cj));
        qr[pos + 1] = j2_sub(qr[pos + 1], j2_scale(im, scj));
        qi[pos + 1] = j2_add(qi[pos + 1], j2_scale(re, scj));
    }
    Jet2 mupr[6], mupi[6], mumr[6], mumi[6];
    for (int a = 0; a < 6; a++) {
        mupr[a] = j2_mul(qr[a], inv_rho);
        mupi[a] = j2_neg(j2_mul(qi[a], inv_rho));
    }
    /* mu^- = (+i mu^+_{2k+1}, -i mu^+_{2k})! Note i*(x+iy) = -y + ix, -i*(x+iy) = y - ix: */
    for (int k = 0; k < 3; k++) {
        mumr[2 * k]     = j2_neg(mupi[2 * k + 1]);
        mumi[2 * k]     = mupr[2 * k + 1];
        mumr[2 * k + 1] = mupi[2 * k];
        mumi[2 * k + 1] = j2_neg(mupr[2 * k]);
    }

    Jet2 phi2_sum = j2_const(z0), dzp2_sum = j2_const(z0);
    for (int k = 0; k < 8; k++) {
        phi2_sum = j2_add(phi2_sum, j2_mul(p[k], p[k]));
        dzp2_sum = j2_add(dzp2_sum, j2_add(j2_mul(dzpr[k], dzpr[k]), j2_mul(dzpi[k], dzpi[k])));
    }
    Jet2 u7_sq = j2_const(z0);
    for (int k = 0; k < 7; k++) u7_sq = j2_add(u7_sq, j2_mul(u7[k], u7[k]));

    Jet2 q2_sum = j2_const(z0);
    for (int a = 0; a < 6; a++) q2_sum = j2_add(q2_sum, j2_add(j2_mul(qr[a], qr[a]), j2_mul(qi[a], qi[a])));
    *q2_rho2_out = j2_mul(j2_mul(q2_sum, inv_rho), inv_rho);

    /* Exact G-invariant first-order splitting densities for 6+ (W_plus) and 6- (W_minus): */
    Jet2 cp_raw = j2_const(z0), cm_raw = j2_const(z0);
    for (int t = 0; t < C->n_wp; t++) {
        int a = C->wp[t].a, i = C->wp[t].i, j = C->wp[t].j;
        Jet2 trm = re_prod3_j2(mupr[a], mupi[a], dzpr[i], dzpi[i], dzpr[j], dzpi[j]);
        cp_raw = j2_add(cp_raw, j2_scale(trm, C->wp[t].w));
    }
    for (int t = 0; t < C->n_wm; t++) {
        int a = C->wm[t].a, i = C->wm[t].i, j = C->wm[t].j;
        Jet2 trm = re_prod3_j2(mumr[a], mumi[a], dzpr[i], dzpi[i], dzpr[j], dzpi[j]);
        cm_raw = j2_add(cm_raw, j2_scale(trm, C->wm[t].w));
    }
    cp_raw = j2_scale_int(cp_raw, -8);
    cm_raw = j2_scale_int(cm_raw, -8);

    ints[0] = j2_mul(phi2_sum, jac_dA);
    ints[1] = j2_mul(j2_scale_int(dzp2_sum, 4), jac_dxdy);
    ints[2] = j2_mul(u7_sq, jac_dA);
    ints[3] = j2_mul(j2_mul(q2_sum, inv_rho), jac_dxdy);
    ints[4] = j2_mul(cp_raw, jac_dxdy);
    ints[5] = j2_mul(cm_raw, jac_dxdy);
}

static void self_test_arithmetic(void) {
    Iv s2 = iv_sqrt(iv_from_int(2));
    Iv s2sq = iv_mul(s2, s2);
    if (s2sq.lo > (2 * SCALE) || s2sq.hi < (2 * SCALE)) die("sqrt(2) check failed");
    Iv t3 = iv_mul_int(iv_from_rat(1, 3), 3);
    if (t3.lo > SCALE || t3.hi < SCALE) die("1/3 check failed");
}


/* ===== Representation-matrix widening (manuscript Section 6; certify_reps_*.py) =====
 * The closed-form generator matrices built above enclose exact algebraic matrices A_k that are close to,
 * but not proved equal to, an exact representation.  The stability certificate shows that an exact
 * orthogonal representation sigma' satisfies |sigma'(s_k) - A_k| <= 1e-13 (operator norm) for the matrices
 * computed in Python; together with the C-versus-Python comparison made from --dump-gens, widening every
 * entry by REP_WIDEN_UNITS * 2^-56 >= 1e-13 makes the intervals enclose sigma'(s_k). */
#define REP_WIDEN_UNITS ((i128)7206)  /* 7206 * 2^-56 = 1.00002e-13 */
static Iv iv_widen_rep(Iv x) { return iv_make(x.lo - REP_WIDEN_UNITS, x.hi + REP_WIDEN_UNITS); }
static void print_i128_dec(i128 v) {
    char buf[64]; int n = 0; int neg = v < 0;
    unsigned __int128 u = neg ? (unsigned __int128)(-(v + 1)) + 1u : (unsigned __int128)v;
    if (u == 0) buf[n++] = '0';
    while (u > 0) { buf[n++] = (char)('0' + (int)(u % 10u)); u /= 10u; }
    if (neg) putchar('-');
    while (n > 0) putchar(buf[--n]);
}
static void dump_mat(const char *name, int d, const Iv *M, int stride, int last) {
    printf("\"%s\": [", name);
    for (int i = 0; i < d; i++) for (int j = 0; j < d; j++) {
        Iv x = M[i * stride + j];
        printf("[\""); print_i128_dec(x.lo); printf("\", \""); print_i128_dec(x.hi); printf("\"]");
        if (!(i == d - 1 && j == d - 1)) printf(", ");
    }
    printf("]%s\n", last ? "" : ",");
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <cert_txt> [N_pou] [N_ov_x] [N_ov_y] [N_quad]\n", argv[0]);
        return 1;
    }
    self_test_arithmetic();
    int N_pou = (argc >= 3) ? atoi(argv[2]) : 80;
    int N_ov_x = (argc >= 4) ? atoi(argv[3]) : 140;
    int N_ov_y = (argc >= 5) ? atoi(argv[4]) : 170;
    int N_quad = (argc >= 6) ? atoi(argv[5]) : 36;

    static Cert C;
    static KleinGeom G;
    build_klein_geom(&G);
    if (argc >= 2 && strcmp(argv[1], "--dump-gens") == 0) {
        printf("{\n\"shift\": %d,\n", (int)SHIFT);
        dump_mat("R3_8p", 8, &G.R3_8p[0][0], (int)(sizeof(G.R3_8p[0]) / sizeof(Iv)), 0);
        dump_mat("R3_7p", 7, &G.R3_7p[0][0], (int)(sizeof(G.R3_7p[0]) / sizeof(Iv)), 0);
        dump_mat("R3_6p", 6, &G.R3_6p[0][0], (int)(sizeof(G.R3_6p[0]) / sizeof(Iv)), 1);
        printf("}\n");
        return 0;
    }
    for (int wi = 0; wi < 8; wi++) for (int wj = 0; wj < 8; wj++) G.R3_8p[wi][wj] = iv_widen_rep(G.R3_8p[wi][wj]);
    for (int wi = 0; wi < 7; wi++) for (int wj = 0; wj < 7; wj++) G.R3_7p[wi][wj] = iv_widen_rep(G.R3_7p[wi][wj]);
    for (int wi = 0; wi < 6; wi++) for (int wj = 0; wj < 6; wj++) G.R3_6p[wi][wj] = iv_widen_rep(G.R3_6p[wi][wj]);
    load_cert_txt(argv[1], &C);

    Iv one = iv_from_int(1);
    Iv rm = G.rm;
    Iv rm2 = iv_sqr(rm);

    /* ===================================================================== */
    /* PHASE A: Partition of Unity & 3-Chart Covering on T_{2,3,7}           */
    /* ===================================================================== */
    Iv mx[7], my[7];
    for (int k = 0; k < 7; k++) {
        mx[k] = iv_mul(rm, G.cs[k]);
        my[k] = iv_mul(rm, G.sn[k]);
    }
    i128 max_tau0_hi = 0;
    i128 min_tau_other_lo = 10 * SCALE;
    i128 max_g1 = 0, max_g2 = 0, max_l1 = 0, max_l2 = 0;

    for (int i = 0; i < N_pou; i++) {
        Iv sb = iv_make(iv_from_rat(i, N_pou).lo, iv_from_rat(i + 1, N_pou).hi);
        Iv ms = iv_mul(G.t_pi7, sb);
        Iv q2 = iv_add(one, iv_sqr(ms));
        Iv xmax = iv_div(iv_sub(one, iv_sqrt(iv_sub(one, iv_mul(rm2, q2)))), iv_mul(rm, q2));
        for (int j = 0; j < N_pou; j++) {
            Iv vb = iv_make(iv_from_rat(j, N_pou).lo, iv_from_rat(j + 1, N_pou).hi);
            Iv xb = iv_mul(vb, xmax);
            Iv yb = iv_mul(ms, xb);
            Iv t2b = iv_add(iv_sqr(xb), iv_sqr(yb));
            if (t2b.hi > max_tau0_hi) max_tau0_hi = t2b.hi;
            for (int k = 2; k < 7; k++) {
                Iv dx = iv_sub(xb, mx[k]), dy = iv_sub(yb, my[k]);
                Iv dr = iv_sub(iv_sub(one, iv_mul(mx[k], xb)), iv_mul(my[k], yb));
                Iv di = iv_sub(iv_mul(my[k], xb), iv_mul(mx[k], yb));
                Iv tk = iv_div(iv_add(iv_sqr(dx), iv_sqr(dy)), iv_add(iv_sqr(dr), iv_sqr(di)));
                if (tk.lo < min_tau_other_lo) min_tau_other_lo = tk.lo;
            }
            Jet2 jx = j2_var_x(xb), jy = j2_var_y(yb);
            Jet2 t1j = tau_j2(jx, jy, mx[0], my[0]);
            Jet2 t2j = tau_j2(jx, jy, mx[1], my[1]);
            if (t1j.c00.lo >= C.tau_out.hi && t2j.c00.lo >= C.tau_out.hi) continue;
            Jet2 p1 = psi_quintic_j2(t1j, C.tau_in, C.tau_out);
            Jet2 p2 = psi_quintic_j2(t2j, C.tau_in, C.tau_out);
            Jet2 denom = j2_add_c(j2_add(p1, p2), one);
            Jet2 chi1 = j2_div(p1, denom), chi2 = j2_div(p2, denom);
            Iv omr2 = iv_sub(one, t2b);
            Iv sc1 = iv_div_int(omr2, 2);
            Iv sc2 = iv_div_int(iv_sqr(omr2), 4);
            Iv g1 = iv_mul(sc1, iv_sqrt(iv_add(iv_sqr(iv_abs_max(chi1.c10)), iv_sqr(iv_abs_max(chi1.c01)))));
            Iv g2 = iv_mul(sc1, iv_sqrt(iv_add(iv_sqr(iv_abs_max(chi2.c10)), iv_sqr(iv_abs_max(chi2.c01)))));
            Iv l1 = iv_mul(sc2, iv_abs_max(iv_mul_int(iv_add(chi1.c20, chi1.c02), 2)));
            Iv l2 = iv_mul(sc2, iv_abs_max(iv_mul_int(iv_add(chi2.c20, chi2.c02), 2)));
            if (g1.hi > max_g1) max_g1 = g1.hi;
            if (g2.hi > max_g2) max_g2 = g2.hi;
            if (l1.hi > max_l1) max_l1 = l1.hi;
            if (l2.hi > max_l2) max_l2 = l2.hi;
        }
    }

    /* ===================================================================== */
    /* PHASE B: Jet3 Overlap Certification on Half-Lens L_+                  */
    /* ===================================================================== */
    Iv rt = iv_sqrt(C.tau_out);
    Iv x_lo_ex = iv_div(iv_sub(rm, rt), iv_sub(one, iv_mul(rm, rt)));
    Iv x_min = iv_make(x_lo_ex.lo, x_lo_ex.lo);
    Iv x_max = iv_make(rt.hi, rt.hi);
    Iv y_max = iv_sqrt(iv_sub(C.tau_out, iv_sqr(x_min)));
    y_max = iv_make(y_max.hi, y_max.hi);
    Iv dx_ov = iv_div_int(iv_sub(x_max, x_min), N_ov_x);
    Iv dy_ov = iv_div_int(y_max, N_ov_y);
    Iv omr2_sq = iv_sqr(iv_sub(one, rm2));

    i128 dD1_sq = 0, dgD1_sq = 0, dD2_sq = 0, dgD2_sq = 0, dmu_sq = 0;
    int ov_boxes = 0;

    for (int i = 0; i < N_ov_x; i++) {
        Iv xl = iv_add(x_min, iv_mul_int(dx_ov, i));
        Iv xh = iv_add(x_min, iv_mul_int(dx_ov, i + 1));
        Iv xb = iv_make(xl.lo, xh.hi);
        Iv x0 = iv_make(xl.lo + ((xh.hi - xl.lo) >> 1), xl.lo + ((xh.hi - xl.lo) >> 1));
        Iv hx_b = iv_make(xh.hi - x0.lo, xh.hi - x0.lo);
        for (int j = 0; j < N_ov_y; j++) {
            Iv yl = iv_mul_int(dy_ov, j);
            Iv yh = iv_mul_int(dy_ov, j + 1);
            Iv yb = iv_make(yl.lo, yh.hi);
            Iv y0 = iv_make(yl.lo + ((yh.hi - yl.lo) >> 1), yl.lo + ((yh.hi - yl.lo) >> 1));
            Iv hy_b = iv_make(yh.hi - y0.lo, yh.hi - y0.lo);

            Iv t0_b = iv_add(iv_sqr(xb), iv_sqr(yb));
            if (t0_b.lo > C.tau_out.hi) continue;
            Iv d1x = iv_sub(xb, rm);
            Iv d1r = iv_sub(one, iv_mul(rm, xb));
            Iv d1i = iv_neg(iv_mul(rm, yb));
            Iv t1_b = iv_div(iv_add(iv_sqr(d1x), iv_sqr(yb)), iv_add(iv_sqr(d1r), iv_sqr(d1i)));
            if (t1_b.lo > C.tau_out.hi) continue;
            ov_boxes++;

            Jet3 jx0 = j3_var_x(x0), jy0 = j3_var_y(y0);
            Jet3 jxb = j3_var_x(xb), jyb = j3_var_y(yb);
            Jet3 rx0, ry0, rxb, ryb;
            eval_r3_j3(jx0, jy0, rm, &rx0, &ry0);
            eval_r3_j3(jxb, jyb, rm, &rxb, &ryb);

            Iv omr2_hi = iv_make(iv_sub(one, t0_b).hi, iv_sub(one, t0_b).hi);
            Iv gfac_sq = iv_sqr(iv_div_int(omr2_hi, 2));

            /* --- rep8p --- */
            Jet3 p0[8], pr0[8], pb[8], prb[8];
            eval_eig_j3(jx0, jy0, 8, C.n_8p, C.m_8p, C.c_8p, C.a_8p, C.M_ang, C.N_rad, p0);
            eval_eig_j3(rx0, ry0, 8, C.n_8p, C.m_8p, C.c_8p, C.a_8p, C.M_ang, C.N_rad, pr0);
            eval_eig_j3(jxb, jyb, 8, C.n_8p, C.m_8p, C.c_8p, C.a_8p, C.M_ang, C.N_rad, pb);
            eval_eig_j3(rxb, ryb, 8, C.n_8p, C.m_8p, C.c_8p, C.a_8p, C.M_ang, C.N_rad, prb);
            Iv vsq = iv_from_int(0), gsq = iv_from_int(0);
            for (int r = 0; r < 8; r++) {
                Jet3 dm = j3_neg(p0[r]), db = j3_neg(pb[r]);
                for (int c = 0; c < 8; c++) {
                    dm = j3_add(dm, j3_scale(pr0[c], G.R3_8p[r][c]));
                    db = j3_add(db, j3_scale(prb[c], G.R3_8p[r][c]));
                }
                Iv v, fx, fy;
                j3_enclose_val_grad(dm, db, hx_b, hy_b, &v, &fx, &fy);
                vsq = iv_add(vsq, iv_sqr(iv_abs_max(v)));
                gsq = iv_add(gsq, iv_mul(gfac_sq, iv_add(iv_sqr(iv_abs_max(fx)), iv_sqr(iv_abs_max(fy)))));
            }
            if (vsq.hi > dD1_sq) dD1_sq = vsq.hi;
            if (gsq.hi > dgD1_sq) dgD1_sq = gsq.hi;

            /* --- rep7p --- */
            Jet3 u0[7], ur0[7], ub[7], urb[7];
            eval_eig_j3(jx0, jy0, 7, C.n_7p, C.m_7p, C.c_7p, C.a_7p, C.M_ang, C.N_rad, u0);
            eval_eig_j3(rx0, ry0, 7, C.n_7p, C.m_7p, C.c_7p, C.a_7p, C.M_ang, C.N_rad, ur0);
            eval_eig_j3(jxb, jyb, 7, C.n_7p, C.m_7p, C.c_7p, C.a_7p, C.M_ang, C.N_rad, ub);
            eval_eig_j3(rxb, ryb, 7, C.n_7p, C.m_7p, C.c_7p, C.a_7p, C.M_ang, C.N_rad, urb);
            vsq = iv_from_int(0); gsq = iv_from_int(0);
            for (int r = 0; r < 7; r++) {
                Jet3 dm = j3_neg(u0[r]), db = j3_neg(ub[r]);
                for (int c = 0; c < 7; c++) {
                    dm = j3_add(dm, j3_scale(ur0[c], G.R3_7p[r][c]));
                    db = j3_add(db, j3_scale(urb[c], G.R3_7p[r][c]));
                }
                Iv v, fx, fy;
                j3_enclose_val_grad(dm, db, hx_b, hy_b, &v, &fx, &fy);
                vsq = iv_add(vsq, iv_sqr(iv_abs_max(v)));
                gsq = iv_add(gsq, iv_mul(gfac_sq, iv_add(iv_sqr(iv_abs_max(fx)), iv_sqr(iv_abs_max(fy)))));
            }
            if (vsq.hi > dD2_sq) dD2_sq = vsq.hi;
            if (gsq.hi > dgD2_sq) dgD2_sq = gsq.hi;

            /* --- Q_plus --- */
            Jet3 q0r[6], q0i[6], qrr0[6], qri0[6], qbr[6], qbi[6], qrrb[6], qrib[6];
            eval_Qp_j3(jx0, jy0, &C, q0r, q0i);
            eval_Qp_j3(rx0, ry0, &C, qrr0, qri0);
            eval_Qp_j3(jxb, jyb, &C, qbr, qbi);
            eval_Qp_j3(rxb, ryb, &C, qrrb, qrib);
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
            Iv rho_lo = iv_div(iv_from_int(4), iv_sqr(iv_sub(one, iv_make(t0_b.lo, t0_b.lo))));
            Iv ssq = iv_from_int(0);
            for (int r = 0; r < 6; r++) {
                /* (r3^* q)_r - (R3_6p q)_r */
                Jet3 pmr = j3_add(j3_mul(qrr0[r], jr0), j3_mul(qri0[r], ji0));
                Jet3 pmi = j3_sub(j3_mul(qrr0[r], ji0), j3_mul(qri0[r], jr0));
                Jet3 pbr = j3_add(j3_mul(qrrb[r], jrb), j3_mul(qrib[r], jib));
                Jet3 pbi = j3_sub(j3_mul(qrrb[r], jib), j3_mul(qrib[r], jrb));
                for (int c = 0; c < 6; c++) {
                    pmr = j3_sub(pmr, j3_scale(q0r[c], G.R3_6p[r][c]));
                    pmi = j3_sub(pmi, j3_scale(q0i[c], G.R3_6p[r][c]));
                    pbr = j3_sub(pbr, j3_scale(qbr[c], G.R3_6p[r][c]));
                    pbi = j3_sub(pbi, j3_scale(qbi[c], G.R3_6p[r][c]));
                }
                Iv vr, vi, d1, d2;
                j3_enclose_val_grad(pmr, pbr, hx_b, hy_b, &vr, &d1, &d2);
                j3_enclose_val_grad(pmi, pbi, hx_b, hy_b, &vi, &d1, &d2);
                ssq = iv_add(ssq, iv_add(iv_sqr(iv_abs_max(vr)), iv_sqr(iv_abs_max(vi))));
            }
            Iv musq = iv_div(ssq, iv_sqr(rho_lo));
            if (musq.hi > dmu_sq) dmu_sq = musq.hi;
        }
    }

    /* ===================================================================== */
    /* PHASE C: 2D Midpoint Quadrature over T_{2,3,7} (N_quad x N_quad Jet2) */
    /* ===================================================================== */
    Iv totals[6];
    for (int k = 0; k < 6; k++) totals[k] = iv_from_int(0);
    i128 q2_rho2_hi = 0;

    Iv hs = iv_from_rat(1, 2 * N_quad), hv = iv_from_rat(1, 2 * N_quad);
    Iv area_box = iv_mul_int(iv_mul(hs, hv), 4);
    Iv err_s = iv_div_int(iv_sqr(hs), 3), err_v = iv_div_int(iv_sqr(hv), 3);
    /* mixed Lagrange remainder: |int c11(xi) u w| <= |c11|_box hs^2 hv^2 = area * |c11|_box * hs hv / 4 */
    Iv err_uv_half = iv_div_int(iv_mul(hs, hv), 4);
    Iv err_uv = iv_make(-err_uv_half.hi, err_uv_half.hi);
    Iv Uq = iv_make(-hs.hi, hs.hi), Vq = iv_make(-hv.hi, hv.hi);
    Iv Uq2 = iv_make(0, iv_sqr(hs).hi), Vq2 = iv_make(0, iv_sqr(hv).hi);
    Iv UVq = iv_make(-iv_mul(hs, hv).hi, iv_mul(hs, hv).hi);

    for (int i = 0; i < N_quad; i++) {
        Iv s0 = iv_from_rat(2 * i + 1, 2 * N_quad);
        Iv sb = iv_make(iv_from_rat(i, N_quad).lo, iv_from_rat(i + 1, N_quad).hi);
        for (int j = 0; j < N_quad; j++) {
            Iv v0 = iv_from_rat(2 * j + 1, 2 * N_quad);
            Iv vb = iv_make(iv_from_rat(j, N_quad).lo, iv_from_rat(j + 1, N_quad).hi);
            Jet2 im[6], ib[6], qm, qb;
            eval_integrands_sv_j2(j2_var_x(s0), j2_var_y(v0), &C, &G, im, &qm);
            eval_integrands_sv_j2(j2_var_x(sb), j2_var_y(vb), &C, &G, ib, &qb);
            for (int k = 0; k < 6; k++) {
                Iv val = iv_add(im[k].c00, iv_add(iv_add(iv_mul(err_s, ib[k].c20), iv_mul(err_v, ib[k].c02)),
                                   iv_mul(ib[k].c11, err_uv)));
                totals[k] = iv_add(totals[k], iv_mul(area_box, val));
            }
            Iv qe = qm.c00;
            qe = iv_add(qe, iv_mul(qm.c10, Uq)); qe = iv_add(qe, iv_mul(qm.c01, Vq));
            qe = iv_add(qe, iv_mul(qb.c20, Uq2)); qe = iv_add(qe, iv_mul(qb.c11, UVq)); qe = iv_add(qe, iv_mul(qb.c02, Vq2));
            if (qe.hi > q2_rho2_hi) q2_rho2_hi = qe.hi;
        }
    }

    printf("{\n");
    printf("  \"shift\": %d,\n", SHIFT);
    printf("  \"ov_box_count\": %d,\n", ov_boxes);
    print_iv_json("eta", G.eta, 1);
    print_iv_json("max_tau0", iv_make(0, max_tau0_hi), 1);
    print_iv_json("min_tau_other", iv_make(min_tau_other_lo, 10 * SCALE), 1);
    print_iv_json("grad_chi_sum", iv_make(0, max_g1 + max_g2), 1);
    print_iv_json("lap_chi_sum", iv_make(0, max_l1 + max_l2), 1);
    print_iv_json("dD1", iv_sqrt(iv_make(0, dD1_sq)), 1);
    print_iv_json("dgD1", iv_sqrt(iv_make(0, dgD1_sq)), 1);
    print_iv_json("dD2", iv_sqrt(iv_make(0, dD2_sq)), 1);
    print_iv_json("dgD2", iv_sqrt(iv_make(0, dgD2_sq)), 1);
    print_iv_json("dmu_ov", iv_sqrt(iv_make(0, dmu_sq)), 1);
    for (int k = 0; k < 6; k++) {
        char kname[16];
        snprintf(kname, sizeof(kname), "tot_%d", k);
        print_iv_json(kname, totals[k], 1);
    }
    print_iv_json("Q2_rho2_max", iv_make(0, q2_rho2_hi), 0);
    printf("}\n");
    return 0;
}
