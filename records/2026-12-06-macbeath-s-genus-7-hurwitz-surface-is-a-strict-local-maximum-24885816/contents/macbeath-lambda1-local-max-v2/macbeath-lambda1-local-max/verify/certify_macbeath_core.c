/*
 * Pure-Integer Fixed-Point Interval Certifier for Macbeath's Surface X_7 (Genus 7)
 * Strict Local Maximality Proof in 36D Teichmuller Space T_7
 * (Scale S = 2^56, 256-bit exact mul/div/isqrt).
 *
 * Pure-integer fixed-point arithmetic only (no floating-point types or -lm).
 * Every arithmetic operation is outward-rounded with exact integer floor/ceil
 * and explicit overflow guards.
 *
 * Compile:
 *   clang -O3 -std=c99 -Wall -Wextra -Werror certify_macbeath_core.c -o certify_macbeath_core
 *
 * Usage:
 *   ./certify_macbeath_core <cert_txt_file> [N_pou] [N_ov_x] [N_ov_y] [N_quad]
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

static Iv iv_add(Iv a, Iv b) { return iv_make(a.lo + b.lo, a.hi + b.hi); }
static Iv iv_sub(Iv a, Iv b) { return iv_make(a.lo - b.hi, a.hi - b.lo); }
static Iv iv_neg(Iv a) { return iv_make(-a.hi, -a.lo); }
static Iv iv_hull(Iv a, Iv b) {
    i128 lo = a.lo < b.lo ? a.lo : b.lo;
    i128 hi = a.hi > b.hi ? a.hi : b.hi;
    return iv_make(lo, hi);
}
static i128 i128_abs(i128 x) { return x < 0 ? -x : x; }
static i128 iv_abs_max_i128(Iv a) {
    i128 u = i128_abs(a.lo), v = i128_abs(a.hi);
    return u > v ? u : v;
}
static Iv iv_abs_max(Iv a) { i128 m = iv_abs_max_i128(a); return iv_make(m, m); }

static void u128_mul_256(u128 a, u128 b, u128 *out_hi, u128 *out_lo) {
    uint64_t a0 = (uint64_t)a, a1 = (uint64_t)(a >> 64);
    uint64_t b0 = (uint64_t)b, b1 = (uint64_t)(b >> 64);
    u128 p00 = (u128)a0 * b0, p01 = (u128)a0 * b1;
    u128 p10 = (u128)a1 * b0, p11 = (u128)a1 * b1;
    u128 mid = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
    *out_lo = ((u128)(uint64_t)p00) | (mid << 64);
    *out_hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
}

static void mul_scale_bounds(i128 a, i128 b, i128 *out_fl, i128 *out_cl) {
    if (a == 0 || b == 0) { *out_fl = 0; *out_cl = 0; return; }
    int neg = ((a < 0) ^ (b < 0));
    u128 ua = (u128)(a < 0 ? -a : a), ub = (u128)(b < 0 ? -b : b);
    u128 hi, lo;
    u128_mul_256(ua, ub, &hi, &lo);
    if (hi >= ((u128)1 << (SHIFT - 4))) die("256-bit multiplication overflow after shift");
    u128 q = (hi << (128 - SHIFT)) | (lo >> SHIFT);
    u128 rem = lo & (((u128)1 << SHIFT) - 1);
    if (!neg) { *out_fl = (i128)q; *out_cl = (i128)(q + (rem != 0 ? 1 : 0)); }
    else      { *out_cl = -(i128)q; *out_fl = -(i128)(q + (rem != 0 ? 1 : 0)); }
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
    if (n < 0) { a = iv_neg(a); n = -n; }
    i128 lo = a.lo >= 0 ? (a.lo / n) : -(((-a.lo) + n - 1) / n);
    i128 hi = a.hi >= 0 ? ((a.hi + n - 1) / n) : -((-a.hi) / n);
    return iv_make(lo, hi);
}

static Iv iv_sqr(Iv a) {
    if (a.lo <= 0 && a.hi >= 0) {
        i128 m = iv_abs_max_i128(a), fl, cl;
        mul_scale_bounds(m, m, &fl, &cl);
        return iv_make(0, cl);
    }
    return iv_mul(a, a);
}

static void u256_div_u128(u128 num_hi, u128 num_lo, u128 den, u128 *out_q, u128 *out_rem) {
    if (den == 0) die("division by zero");
    if (num_hi >= den) die("u256_div_u128 quotient overflow");
    u128 rem = num_hi, q = 0;
    for (int bit = 127; bit >= 0; bit--) {
        int carry = (int)(rem >> 127);
        rem = (rem << 1) | ((num_lo >> bit) & 1);
        q <<= 1;
        if (carry || rem >= den) { rem -= den; q |= 1; }
    }
    *out_q = q; *out_rem = rem;
}

static void div_scale_bounds(i128 a, i128 b, i128 *out_fl, i128 *out_cl) {
    if (b == 0) die("division by zero in div_scale_bounds");
    if (a == 0) { *out_fl = 0; *out_cl = 0; return; }
    int neg = ((a < 0) ^ (b < 0));
    u128 ua = (u128)(a < 0 ? -a : a), ub = (u128)(b < 0 ? -b : b);
    u128 num_hi = ua >> (128 - SHIFT), num_lo = ua << SHIFT, q, rem;
    u256_div_u128(num_hi, num_lo, ub, &q, &rem);
    if (q > (u128)MAX_SAFE_I128) die("division overflow");
    if (!neg) { *out_fl = (i128)q; *out_cl = (i128)(q + (rem != 0 ? 1 : 0)); }
    else      { *out_cl = -(i128)q; *out_fl = -(i128)(q + (rem != 0 ? 1 : 0)); }
}

static Iv iv_from_rat(int64_t p, int64_t q) {
    i128 fl, cl; div_scale_bounds((i128)p, (i128)q, &fl, &cl);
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

static Iv iv_inv(Iv b) { return iv_div(iv_from_int(1), b); }

static i128 isqrt_scaled(i128 x, int ceil_mode) {
    if (x < 0) die("sqrt of negative interval endpoint");
    if (x == 0) return 0;
    u128 ux = (u128)x, n_hi = ux >> (128 - SHIFT), n_lo = ux << SHIFT;
    u128 lo = 0, hi = ((u128)1 << 92);
    while (lo < hi) {
        u128 mid = lo + ((hi - lo + 1) >> 1), sq_hi, sq_lo;
        u128_mul_256(mid, mid, &sq_hi, &sq_lo);
        if (sq_hi < n_hi || (sq_hi == n_hi && sq_lo <= n_lo)) lo = mid;
        else hi = mid - 1;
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
    while (*s >= '0' && *s <= '9') { acc = acc * 10 + (u128)(*s - '0'); s++; }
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
        int64_t p = strtoll(s, NULL, 10), q = strtoll(slash + 1, NULL, 10);
        if (neg) p = -p;
        return iv_from_rat(p, q);
    }
    u128 mant = 0;
    int exp10 = 0, seen_dot = 0, sig = 0, truncated = 0;
    while (*s && *s != 'e' && *s != 'E' && *s != ' ' && *s != '\n' && *s != '\r') {
        if (*s == '.') seen_dot = 1;
        else if (*s >= '0' && *s <= '9') {
            int d = *s - '0';
            if (sig < 26) {
                mant = mant * 10 + (u128)d;
                if (mant != 0) sig++;
                if (seen_dot) exp10--;
            } else {
                if (d != 0) truncated = 1;
                if (!seen_dot) exp10++;
            }
        } else die("invalid character in decimal string");
        s++;
    }
    if (*s == 'e' || *s == 'E') exp10 += (int)strtol(s + 1, NULL, 10);
    if (mant == 0 && !truncated) return iv_from_int(0);
    u128 m_lo = mant, m_hi = mant + (truncated ? 1 : 0);
    if (exp10 >= 0) {
        u128 p10 = 1;
        for (int k = 0; k < exp10; k++) p10 *= 10;
        i128 lo = (i128)((m_lo * p10) << SHIFT), hi = (i128)((m_hi * p10) << SHIFT);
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
            cur_lo_hi = 0; cur_lo_lo = q1; cur_hi_hi = 0; cur_hi_lo = q2;
            e -= step;
        }
        return neg ? iv_make(-(i128)cur_hi_lo, -(i128)cur_lo_lo) : iv_make((i128)cur_lo_lo, (i128)cur_hi_lo);
    }
}

static void print_i128(i128 x) {
    if (x < 0) { putchar('-'); x = -x; }
    char buf[48]; int len = 0;
    if (x == 0) { putchar('0'); return; }
    u128 u = (u128)x;
    while (u > 0) { buf[len++] = (char)('0' + (int)(u % 10)); u /= 10; }
    for (int i = len - 1; i >= 0; i--) putchar(buf[i]);
}

static void print_iv_json(const char *key, Iv a, int comma) {
    printf("  \"%s\": [\"", key); print_i128(a.lo); printf("\", \""); print_i128(a.hi);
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
              iv_add(a.c20, b.c20), iv_add(a.c11, b.c11), iv_add(a.c02, b.c02)}; return r;
}
static Jet2 j2_sub(Jet2 a, Jet2 b) {
    Jet2 r = {iv_sub(a.c00, b.c00), iv_sub(a.c10, b.c10), iv_sub(a.c01, b.c01),
              iv_sub(a.c20, b.c20), iv_sub(a.c11, b.c11), iv_sub(a.c02, b.c02)}; return r;
}
static Jet2 j2_neg(Jet2 a) {
    Jet2 r = {iv_neg(a.c00), iv_neg(a.c10), iv_neg(a.c01), iv_neg(a.c20), iv_neg(a.c11), iv_neg(a.c02)}; return r;
}
static Jet2 j2_add_c(Jet2 a, Iv c) { a.c00 = iv_add(a.c00, c); return a; }
static Jet2 j2_scale(Jet2 a, Iv s) {
    Jet2 r = {iv_mul(a.c00, s), iv_mul(a.c10, s), iv_mul(a.c01, s),
              iv_mul(a.c20, s), iv_mul(a.c11, s), iv_mul(a.c02, s)}; return r;
}
static Jet2 j2_scale_int(Jet2 a, int64_t n) {
    Jet2 r = {iv_mul_int(a.c00, n), iv_mul_int(a.c10, n), iv_mul_int(a.c01, n),
              iv_mul_int(a.c20, n), iv_mul_int(a.c11, n), iv_mul_int(a.c02, n)}; return r;
}
static Jet2 j2_div_int(Jet2 a, int64_t n) {
    Jet2 r = {iv_div_int(a.c00, n), iv_div_int(a.c10, n), iv_div_int(a.c01, n),
              iv_div_int(a.c20, n), iv_div_int(a.c11, n), iv_div_int(a.c02, n)}; return r;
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
    Iv inv0 = iv_inv(a.c00), z = iv_from_int(0);
    Jet2 d = {z, iv_mul(a.c10, inv0), iv_mul(a.c01, inv0),
              iv_mul(a.c20, inv0), iv_mul(a.c11, inv0), iv_mul(a.c02, inv0)};
    Jet2 d2 = j2_mul(d, d);
    Jet2 r = {inv0, iv_neg(iv_mul(d.c10, inv0)), iv_neg(iv_mul(d.c01, inv0)),
              iv_mul(iv_sub(d2.c20, d.c20), inv0), iv_mul(iv_sub(d2.c11, d.c11), inv0),
              iv_mul(iv_sub(d2.c02, d.c02), inv0)}; return r;
}
static Jet2 j2_div(Jet2 a, Jet2 b) { return j2_mul(a, j2_inv(b)); }
static Jet2 j2_sqrt(Jet2 a) {
    Iv s0 = iv_sqrt(a.c00), inv0 = iv_inv(a.c00), z = iv_from_int(0);
    Jet2 d = {z, iv_mul(a.c10, inv0), iv_mul(a.c01, inv0),
              iv_mul(a.c20, inv0), iv_mul(a.c11, inv0), iv_mul(a.c02, inv0)};
    Jet2 d2 = j2_mul(d, d);
    Jet2 r = {s0, iv_mul(s0, iv_div_int(d.c10, 2)), iv_mul(s0, iv_div_int(d.c01, 2)),
              iv_mul(s0, iv_sub(iv_div_int(d.c20, 2), iv_div_int(d2.c20, 8))),
              iv_mul(s0, iv_sub(iv_div_int(d.c11, 2), iv_div_int(d2.c11, 8))),
              iv_mul(s0, iv_sub(iv_div_int(d.c02, 2), iv_div_int(d2.c02, 8)))}; return r;
}

static Jet3 j3_const(Iv c) { Iv z = iv_from_int(0); Jet3 r = {c, z, z, z, z, z, z, z, z, z}; return r; }
static Jet3 j3_var_x(Iv x) { Iv z = iv_from_int(0), o = iv_from_int(1); Jet3 r = {x, o, z, z, z, z, z, z, z, z}; return r; }
static Jet3 j3_var_y(Iv y) { Iv z = iv_from_int(0), o = iv_from_int(1); Jet3 r = {y, z, o, z, z, z, z, z, z, z}; return r; }
static Jet3 j3_add(Jet3 a, Jet3 b) {
    Jet3 r = {iv_add(a.c00, b.c00), iv_add(a.c10, b.c10), iv_add(a.c01, b.c01),
              iv_add(a.c20, b.c20), iv_add(a.c11, b.c11), iv_add(a.c02, b.c02),
              iv_add(a.c30, b.c30), iv_add(a.c21, b.c21), iv_add(a.c12, b.c12), iv_add(a.c03, b.c03)}; return r;
}
static Jet3 j3_sub(Jet3 a, Jet3 b) {
    Jet3 r = {iv_sub(a.c00, b.c00), iv_sub(a.c10, b.c10), iv_sub(a.c01, b.c01),
              iv_sub(a.c20, b.c20), iv_sub(a.c11, b.c11), iv_sub(a.c02, b.c02),
              iv_sub(a.c30, b.c30), iv_sub(a.c21, b.c21), iv_sub(a.c12, b.c12), iv_sub(a.c03, b.c03)}; return r;
}
static Jet3 j3_neg(Jet3 a) {
    Jet3 r = {iv_neg(a.c00), iv_neg(a.c10), iv_neg(a.c01), iv_neg(a.c20), iv_neg(a.c11),
              iv_neg(a.c02), iv_neg(a.c30), iv_neg(a.c21), iv_neg(a.c12), iv_neg(a.c03)}; return r;
}
static Jet3 j3_add_c(Jet3 a, Iv c) { a.c00 = iv_add(a.c00, c); return a; }
static Jet3 j3_scale(Jet3 a, Iv s) {
    Jet3 r = {iv_mul(a.c00, s), iv_mul(a.c10, s), iv_mul(a.c01, s),
              iv_mul(a.c20, s), iv_mul(a.c11, s), iv_mul(a.c02, s),
              iv_mul(a.c30, s), iv_mul(a.c21, s), iv_mul(a.c12, s), iv_mul(a.c03, s)}; return r;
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
    Jet3 d2 = j3_mul(d, d), d3 = j3_mul(d2, d), one = j3_const(iv_from_int(1));
    return j3_scale(j3_sub(j3_add(j3_sub(one, d), d2), d3), inv0);
}

/* ========================================================================= */
/* Exact F_8 / F_64 Arithmetic & Closed-Form PSL_2(F_8) x C_2 Irreps         */
/* ========================================================================= */

static int f8_add(int x, int y) { return x ^ y; }
static int f8_mul(int x, int y) {
    int r = 0;
    for (int i = 0; i < 3; i++) if ((y >> i) & 1) r ^= (x << i);
    for (int b = 4; b >= 3; b--) if ((r >> b) & 1) r ^= (0xD << (b - 3)); /* a^3 + a^2 + 1 */
    return r;
}
static int f8_inv(int x) {
    for (int y = 1; y < 8; y++) if (f8_mul(x, y) == 1) return y;
    die("f8_inv(0)");
    return 0;
}
static int f8_tr(int x) {
    int x2 = f8_mul(x, x), x4 = f8_mul(x2, x2);
    return x ^ x2 ^ x4;
}
static int f8_sqrt(int x) {
    int x2 = f8_mul(x, x);
    return f8_mul(x2, x2);
}

typedef struct { int a, b, c, d; } M2;
static M2 m2_mul(M2 X, M2 Y) {
    M2 R = {
        f8_add(f8_mul(X.a, Y.a), f8_mul(X.b, Y.c)),
        f8_add(f8_mul(X.a, Y.b), f8_mul(X.b, Y.d)),
        f8_add(f8_mul(X.c, Y.a), f8_mul(X.d, Y.c)),
        f8_add(f8_mul(X.c, Y.b), f8_mul(X.d, Y.d))
    };
    return R;
}
static M2 m2_inv(M2 X) { M2 R = {X.d, X.b, X.c, X.a}; return R; }

typedef struct { int r, i; } F64;
static F64 f64_mul(F64 u, F64 v, int c0) {
    int p11 = f8_mul(u.i, v.i);
    F64 R = {
        f8_add(f8_mul(u.r, v.r), f8_mul(p11, c0)),
        f8_add(f8_add(f8_mul(u.r, v.i), f8_mul(u.i, v.r)), p11)
    };
    return R;
}
static int f64_norm(F64 u, int c0) {
    F64 conj_u = {f8_add(u.r, u.i), u.i};
    return f64_mul(u, conj_u, c0).r;
}

typedef struct {
    Iv eta, y9;
    Iv cs7[7], sn7[7], cs9[9];
    Iv c_pi7, s_pi7, t_pi7, rm;
    Iv R3_71m[7][7];
    Iv R3_91p[9][9];
    Iv R3_92p[9][9];
    Iv R3_93p[9][9];
} MacbeathGeom;

static Iv eval_eta_poly(Iv x) {
    Iv x2 = iv_sqr(x), x3 = iv_mul(x2, x);
    return iv_sub(iv_sub(iv_add(x3, x2), iv_mul_int(x, 2)), iv_from_int(1));
}

static Iv eval_y9_poly(Iv y) {
    Iv y2 = iv_sqr(y), y3 = iv_mul(y2, y);
    return iv_add(iv_sub(y3, iv_mul_int(y, 3)), iv_from_int(1));
}

static void mat_mul_7(const Iv A[7][7], const Iv B[7][7], Iv C[7][7]) {
    Iv z0 = iv_from_int(0);
    for (int i = 0; i < 7; i++) {
        for (int j = 0; j < 7; j++) {
            Iv acc = z0;
            for (int k = 0; k < 7; k++) acc = iv_add(acc, iv_mul(A[i][k], B[k][j]));
            C[i][j] = acc;
        }
    }
}

static void mat_mul_9(const Iv A[9][9], const Iv B[9][9], Iv C[9][9]) {
    Iv z0 = iv_from_int(0);
    for (int i = 0; i < 9; i++) {
        for (int j = 0; j < 9; j++) {
            Iv acc = z0;
            for (int k = 0; k < 9; k++) acc = iv_add(acc, iv_mul(A[i][k], B[k][j]));
            C[i][j] = acc;
        }
    }
}

static void assert_involution_7(const Iv M[7][7], const char *msg) {
    Iv sq[7][7];
    mat_mul_7(M, M, sq);
    for (int i = 0; i < 7; i++) {
        for (int j = 0; j < 7; j++) {
            i128 tgt = (i == j) ? SCALE : 0;
            if (sq[i][j].lo > tgt || sq[i][j].hi < tgt) die(msg);
        }
    }
}

static void assert_involution_9(const Iv M[9][9], const char *msg) {
    Iv sq[9][9];
    mat_mul_9(M, M, sq);
    for (int i = 0; i < 9; i++) {
        for (int j = 0; j < 9; j++) {
            i128 tgt = (i == j) ? SCALE : 0;
            if (sq[i][j].lo > tgt || sq[i][j].hi < tgt) die(msg);
        }
    }
}

static int act_p1(M2 g, int pt) {
    if (pt == 8) return (g.c == 0) ? 8 : f8_mul(g.a, f8_inv(g.c));
    int den = f8_add(f8_mul(g.c, pt), g.d);
    return (den == 0) ? 8 : f8_mul(f8_add(f8_mul(g.a, pt), g.b), f8_inv(den));
}

static void build_rep9_r3(int a_idx, const MacbeathGeom *G, const Iv V0r[9][9], const Iv V0i[9][9],
                          Iv R3_out[9][9]) {
    Iv one = iv_from_int(1), z0 = iv_from_int(0);
    Iv sq2 = iv_sqrt(iv_from_int(2));
    Iv al_t = iv_inv(iv_mul_int(sq2, 2));
    Iv cc_t = iv_sqrt(iv_div_int(iv_add(one, al_t), 2));
    Iv ss_t = iv_sqrt(iv_div_int(iv_sub(one, al_t), 2));
    Iv al_5 = iv_div(iv_from_int(5), iv_mul_int(sq2, 4));
    Iv c5_t = iv_sqrt(iv_div_int(iv_add(one, al_5), 2));
    Iv s5_t = iv_sqrt(iv_div_int(iv_sub(one, al_5), 2));

    Iv Wr[9][9], Wi[9][9];
    for (int i = 0; i < 9; i++)
        for (int j = 0; j < 9; j++) { Wr[i][j] = z0; Wi[i][j] = z0; }
    int p = 2 * a_idx + 1;
    Wr[0][0] = cc_t;          Wi[0][p] = iv_neg(ss_t);
    Wr[p][0] = ss_t;          Wi[p][p] = cc_t;
    Wr[1][1] = cc_t;          Wi[1][p + 1] = ss_t;
    Wr[p + 1][1] = iv_neg(ss_t); Wi[p + 1][p + 1] = cc_t;

    if (a_idx == 1) {
        Wr[2][2] = ss_t; Wi[2][2] = cc_t;
        Wr[5][5] = c5_t; Wi[5][5] = s5_t; Wr[6][6] = c5_t; Wi[6][6] = s5_t;
        Wr[7][7] = ss_t; Wi[7][7] = iv_neg(cc_t); Wr[8][8] = ss_t; Wi[8][8] = iv_neg(cc_t);
    } else if (a_idx == 2) {
        Wr[2][2] = ss_t; Wi[2][2] = cc_t;
        Wr[3][3] = ss_t; Wi[3][3] = iv_neg(cc_t); Wr[4][4] = ss_t; Wi[4][4] = iv_neg(cc_t);
        Wr[7][7] = c5_t; Wi[7][7] = s5_t; Wr[8][8] = c5_t; Wi[8][8] = s5_t;
    } else {
        Wr[2][2] = ss_t; Wi[2][2] = iv_neg(cc_t);
        Wr[3][3] = c5_t; Wi[3][3] = iv_neg(s5_t); Wr[4][4] = c5_t; Wi[4][4] = iv_neg(s5_t);
        Wr[5][5] = ss_t; Wi[5][5] = cc_t; Wr[6][6] = ss_t; Wi[6][6] = cc_t;
    }

    /* U = V0 * W (complex 9x9) */
    Iv Ur[9][9], Ui[9][9];
    for (int i = 0; i < 9; i++) {
        for (int j = 0; j < 9; j++) {
            Iv sr = z0, si = z0;
            for (int k = 0; k < 9; k++) {
                sr = iv_add(sr, iv_sub(iv_mul(V0r[i][k], Wr[k][j]), iv_mul(V0i[i][k], Wi[k][j])));
                si = iv_add(si, iv_add(iv_mul(V0r[i][k], Wi[k][j]), iv_mul(V0i[i][k], Wr[k][j])));
            }
            Ur[i][j] = sr; Ui[i][j] = si;
        }
    }

    M2 I_g = {1, 0, 0, 1}, T_std = {3, 0, 0, 4}, R1_std = {0, 1, 1, 0}, S_std = {5, 4, 4, 5};
    M2 R2_std = m2_mul(T_std, R1_std), R3_std = m2_mul(R1_std, S_std);
    M2 g1_rep = {1, 1, 1, 0};
    M2 creps9[9];
    creps9[0] = I_g; creps9[1] = R1_std;
    M2 cT = I_g;
    for (int j = 0; j < 7; j++) {
        creps9[2 + j] = m2_mul(cT, g1_rep);
        cT = m2_mul(cT, T_std);
    }
    int pts9[9], pt_to_i9[9];
    for (int i = 0; i < 9; i++) { pts9[i] = act_p1(creps9[i], 8); pt_to_i9[pts9[i]] = i; }
    int log_w0[8];
    int pw = 1;
    for (int k = 0; k < 7; k++) { log_w0[pw] = k; pw = f8_mul(pw, 3); }

    M2 gens[3] = {R1_std, R2_std, R3_std};
    Iv Rr[3][9][9];
    for (int gi = 0; gi < 3; gi++) {
        /* Sparse monomial matrix rep9_c(gens[gi]): col j has single nonzero at row row_of[j] with phase cs7[ph]+i*sn7[ph] */
        int row_of[9], ph_of[9];
        for (int j = 0; j < 9; j++) {
            int i = pt_to_i9[act_p1(gens[gi], pts9[j])];
            M2 b = m2_mul(m2_inv(creps9[i]), m2_mul(gens[gi], creps9[j]));
            row_of[j] = i;
            ph_of[j] = (a_idx * log_w0[b.a]) % 7;
        }
        /* Tmp = rep9_c(g) * U */
        Iv Tr[9][9], Ti[9][9];
        for (int j = 0; j < 9; j++) {
            int r = row_of[j], ph = ph_of[j];
            Iv cp = G->cs7[ph], sp = G->sn7[ph];
            for (int c = 0; c < 9; c++) {
                Tr[r][c] = iv_sub(iv_mul(cp, Ur[j][c]), iv_mul(sp, Ui[j][c]));
                Ti[r][c] = iv_add(iv_mul(cp, Ui[j][c]), iv_mul(sp, Ur[j][c]));
            }
        }
        /* M = U^H * Tmp, assert imag encloses 0 */
        for (int i = 0; i < 9; i++) {
            for (int j = 0; j < 9; j++) {
                Iv sr = z0, si = z0;
                for (int l = 0; l < 9; l++) {
                    sr = iv_add(sr, iv_add(iv_mul(Ur[l][i], Tr[l][j]), iv_mul(Ui[l][i], Ti[l][j])));
                    si = iv_add(si, iv_sub(iv_mul(Ur[l][i], Ti[l][j]), iv_mul(Ui[l][i], Tr[l][j])));
                }
                if (si.lo > 0 || si.hi < 0 || iv_abs_max_i128(si) > ((i128)1 << 18)) {
                    die("rep9 Takagi imaginary part nonzero");
                }
                Rr[gi][i][j] = sr;
            }
        }
    }

    /* Canonical D_7 permutation & sign alignment P: */
    Iv Tr_m[9][9];
    mat_mul_9(Rr[1], Rr[0], Tr_m);
    int pk[4] = {a_idx, 1, 2, 3};
    int pi0[4] = {0, 3, 5, 7};
    int pi1[4] = {1, 4, 6, 8};
    /* Bubble sort 4 pairs by (pk, pi0) */
    for (int u = 0; u < 4; u++) {
        for (int v = u + 1; v < 4; v++) {
            if (pk[v] < pk[u] || (pk[v] == pk[u] && pi0[v] < pi0[u])) {
                int t;
                t = pk[u]; pk[u] = pk[v]; pk[v] = t;
                t = pi0[u]; pi0[u] = pi0[v]; pi0[v] = t;
                t = pi1[u]; pi1[u] = pi1[v]; pi1[v] = t;
            }
        }
    }
    int perm_old[9], perm_sgn[9];
    perm_old[0] = 2; perm_sgn[0] = 1;
    for (int u = 0; u < 4; u++) {
        int k = pk[u], i0 = pi0[u], i1 = pi1[u];
        Iv d_r1p = iv_sub(Rr[0][i0][i0], one), d_r1m = iv_add(Rr[0][i1][i1], one);
        if (d_r1p.lo > 0 || d_r1p.hi < 0 || d_r1m.lo > 0 || d_r1m.hi < 0) die("rep9 R1 diag check failed");
        Iv d_pos = iv_sub(Tr_m[i1][i0], G->sn7[k]);
        Iv d_neg = iv_add(Tr_m[i1][i0], G->sn7[k]);
        int sg = 0;
        if (d_pos.lo <= 0 && d_pos.hi >= 0) sg = 1;
        else if (d_neg.lo <= 0 && d_neg.hi >= 0) sg = -1;
        else die("rep9 T rot sign check failed");
        perm_old[1 + 2 * u] = i0; perm_sgn[1 + 2 * u] = 1;
        perm_old[2 + 2 * u] = i1; perm_sgn[2 + 2 * u] = sg;
    }
    /* R3_out[r][c] = perm_sgn[r] * perm_sgn[c] * Rr[2][perm_old[r]][perm_old[c]] */
    for (int r = 0; r < 9; r++) {
        for (int c = 0; c < 9; c++) {
            Iv v = Rr[2][perm_old[r]][perm_old[c]];
            R3_out[r][c] = (perm_sgn[r] * perm_sgn[c] > 0) ? v : iv_neg(v);
        }
    }
    assert_involution_9(R3_out, "R3_9 involution check failed");
}

static void build_macbeath_geom(MacbeathGeom *G) {
    /* 1. Bisect eta^3 + eta^2 - 2*eta - 1 = 0 on [1, 2]: */
    i128 lo = SCALE, hi = 2 * SCALE;
    for (int it = 0; it < 60 && hi - lo > 1; it++) {
        i128 mid = lo + ((hi - lo) >> 1);
        Iv fm = eval_eta_poly(iv_make(mid, mid));
        if (fm.hi < 0) lo = mid;
        else if (fm.lo > 0) hi = mid;
        else break;
    }
    if (!(eval_eta_poly(iv_make(lo, lo)).hi < 0 && eval_eta_poly(iv_make(hi, hi)).lo > 0)) {
        die("eta bisection IVT check failed");
    }
    G->eta = iv_make(lo, hi);

    /* 2. Bisect y^3 - 3*y + 1 = 0 on [1, 2] for 2*cos(2pi/9): */
    lo = SCALE; hi = 2 * SCALE;
    for (int it = 0; it < 60 && hi - lo > 1; it++) {
        i128 mid = lo + ((hi - lo) >> 1);
        Iv fm = eval_y9_poly(iv_make(mid, mid));
        if (fm.hi < 0) lo = mid;
        else if (fm.lo > 0) hi = mid;
        else break;
    }
    if (!(eval_y9_poly(iv_make(lo, lo)).hi < 0 && eval_y9_poly(iv_make(hi, hi)).lo > 0)) {
        die("y9 bisection IVT check failed");
    }
    G->y9 = iv_make(lo, hi);

    Iv one = iv_from_int(1), z0 = iv_from_int(0);
    Iv eta = G->eta, eta2 = iv_sqr(eta);
    Iv c1 = iv_div_int(eta, 2);
    Iv c2 = iv_div_int(iv_sub(eta2, iv_from_int(2)), 2);
    Iv c3 = iv_div_int(iv_add(iv_sub(iv_neg(eta2), eta), one), 2);
    Iv s1 = iv_sqrt(iv_sub(one, iv_sqr(c1)));
    Iv s2 = iv_mul_int(iv_mul(s1, c1), 2);
    Iv s3 = iv_sqrt(iv_sub(one, iv_sqr(c3)));
    G->cs7[0] = one; G->cs7[1] = c1; G->cs7[2] = c2; G->cs7[3] = c3; G->cs7[4] = c3; G->cs7[5] = c2; G->cs7[6] = c1;
    G->sn7[0] = z0;  G->sn7[1] = s1; G->sn7[2] = s2; G->sn7[3] = s3;
    G->sn7[4] = iv_neg(s3); G->sn7[5] = iv_neg(s2); G->sn7[6] = iv_neg(s1);

    G->c_pi7 = iv_div_int(iv_sub(iv_add(eta2, eta), one), 2);
    G->s_pi7 = iv_sqrt(iv_sub(one, iv_sqr(G->c_pi7)));
    G->t_pi7 = iv_div(G->s_pi7, G->c_pi7);
    G->rm = iv_sqrt(iv_sub(one, iv_mul_int(iv_sqr(G->s_pi7), 4)));

    Iv y1 = G->y9, y2 = iv_sub(iv_sqr(y1), iv_from_int(2)), y4 = iv_neg(iv_add(y1, y2));
    Iv c9_1 = iv_div_int(y1, 2), c9_2 = iv_div_int(y2, 2), c9_4 = iv_div_int(y4, 2);
    Iv mhalf = iv_from_rat(-1, 2);
    G->cs9[0] = one;  G->cs9[1] = c9_1; G->cs9[2] = c9_2; G->cs9[3] = mhalf; G->cs9[4] = c9_4;
    G->cs9[5] = c9_4; G->cs9[6] = mhalf; G->cs9[7] = c9_2; G->cs9[8] = c9_1;

    /* 3. Real 7-point DFT F7: */
    Iv is7 = iv_inv(iv_sqrt(iv_from_int(7)));
    Iv s27 = iv_sqrt(iv_from_rat(2, 7));
    Iv F7[7][7], F7T[7][7];
    for (int j = 0; j < 7; j++) {
        F7[0][j] = is7;
        for (int k = 1; k <= 3; k++) {
            F7[2 * k - 1][j] = iv_mul(s27, G->cs7[(k * j) % 7]);
            F7[2 * k][j]     = iv_mul(s27, G->sn7[(k * j) % 7]);
        }
    }
    for (int i = 0; i < 7; i++)
        for (int j = 0; j < 7; j++) F7T[i][j] = F7[j][i];

    /* 4. Closed-form 7_1- (cuspidal rep, b_idx = 1, j_sign = -1): */
    int c0 = 0;
    for (int x = 1; x < 8; x++) if (f8_tr(x) == 1) { c0 = x; break; }
    if (c0 == 0) die("no trace-1 element in F_8");
    F64 zeta9 = {0, 0};
    for (int x = 0; x < 8 && !(zeta9.r || zeta9.i); x++) {
        for (int y = 0; y < 8; y++) {
            if (!x && !y) continue;
            F64 u = {x, y};
            if (f64_norm(u, c0) != 1) continue;
            if (u.r == 1 && u.i == 0) continue;
            F64 u3 = f64_mul(f64_mul(u, u, c0), u, c0);
            if (u3.r == 1 && u3.i == 0) continue;
            zeta9 = u;
            break;
        }
    }
    if (!zeta9.r && !zeta9.i) die("no order-9 norm-1 element in F_64");
    F64 pows_z9[9];
    pows_z9[0].r = 1; pows_z9[0].i = 0;
    for (int k = 1; k < 9; k++) pows_z9[k] = f64_mul(pows_z9[k - 1], zeta9, c0);
    F64 z9_9 = f64_mul(pows_z9[8], zeta9, c0);
    if (z9_9.r != 1 || z9_9.i != 0) die("zeta9^9 != 1");

    int u_orb[7] = {1, 7, 2, 3, 4, 6, 5};
    int u_idx[8];
    for (int j = 0; j < 7; j++) u_idx[u_orb[j]] = j;

    Iv W[7][7];
    for (int i = 0; i < 7; i++) {
        for (int j = 0; j < 7; j++) {
            int sv = f8_sqrt(f8_mul(u_orb[i], u_orb[j]));
            Iv acc = z0;
            for (int k = 0; k < 9; k++) {
                Iv term = G->cs9[k];
                if (f8_tr(f8_mul(sv, pows_z9[k].i))) term = iv_neg(term);
                acc = iv_add(acc, term);
            }
            W[i][j] = iv_div_int(iv_neg(acc), 8);
        }
    }
    assert_involution_7(W, "Kloosterman W^2 != I_7");

    /* Evaluate R3_std = (4, 5, 5, 4) in cuspidal basis: n(a/c) * d(1/c) * W * n(d/c) */
    int a3 = 4, c3_f = 5, d3 = 4;
    int ci = f8_inv(c3_f);
    int ac = f8_mul(a3, ci), dc = f8_mul(d3, ci);
    Iv ev_R3[7][7];
    for (int i = 0; i < 7; i++) {
        int sgn_i = f8_tr(f8_mul(ac, u_orb[i])) ? -1 : 1;
        /* d(ci) maps col k -> row u_idx[ci_inv2 * u_orb[k]], so row i of d(ci)*W is row k0 of W where ci_inv2 * u_orb[k0] = u_orb[i] */
        int k0 = u_idx[f8_mul(f8_mul(ci, ci), u_orb[i])];
        for (int j = 0; j < 7; j++) {
            int sgn_j = f8_tr(f8_mul(dc, u_orb[j])) ? -1 : 1;
            ev_R3[i][j] = (sgn_i * sgn_j > 0) ? W[k0][j] : iv_neg(W[k0][j]);
        }
    }
    Iv tmp7[7][7], R1_f[7][7], R3_f[7][7];
    mat_mul_7(F7, W, tmp7);     mat_mul_7(tmp7, F7T, R1_f);
    mat_mul_7(F7, ev_R3, tmp7); mat_mul_7(tmp7, F7T, R3_f);
    /* j_sign = -1: negate R1_f, R3_f */
    for (int i = 0; i < 7; i++) {
        for (int j = 0; j < 7; j++) {
            R1_f[i][j] = iv_neg(R1_f[i][j]);
            R3_f[i][j] = iv_neg(R3_f[i][j]);
        }
    }
    /* Closed-form 2x2 half-angle rotation Q diagonalizing R1_f: */
    Iv Q[7][7], QT[7][7];
    for (int i = 0; i < 7; i++)
        for (int j = 0; j < 7; j++) Q[i][j] = z0;
    Q[0][0] = one;
    for (int k = 1; k <= 3; k++) {
        int p = 2 * k - 1;
        Iv a = R1_f[p][p], b = R1_f[p][p + 1], c, s;
        if (iv_add(one, a).lo > iv_sub(one, a).lo) {
            c = iv_sqrt(iv_div_int(iv_add(one, a), 2));
            s = iv_div(b, iv_mul_int(c, 2));
        } else {
            s = iv_sqrt(iv_div_int(iv_sub(one, a), 2));
            c = iv_div(b, iv_mul_int(s, 2));
        }
        Q[p][p] = c; Q[p][p + 1] = iv_neg(s); Q[p + 1][p] = s; Q[p + 1][p + 1] = c;
    }
    for (int i = 0; i < 7; i++)
        for (int j = 0; j < 7; j++) QT[i][j] = Q[j][i];
    Iv R1_c[7][7];
    mat_mul_7(QT, R1_f, tmp7); mat_mul_7(tmp7, Q, R1_c);
    mat_mul_7(QT, R3_f, tmp7); mat_mul_7(tmp7, Q, G->R3_71m);
    /* Assert R1_c = diag(1, 1, -1, 1, -1, 1, -1): */
    int exp_r1[7] = {1, 1, -1, 1, -1, 1, -1};
    for (int i = 0; i < 7; i++) {
        for (int j = 0; j < 7; j++) {
            i128 tgt = (i == j) ? (exp_r1[i] * SCALE) : 0;
            if (R1_c[i][j].lo > tgt || R1_c[i][j].hi < tgt) die("R1_71m canonical check failed");
        }
    }
    assert_involution_7(G->R3_71m, "R3_71m involution check failed");

    /* 5. Closed-form 9_1+, 9_2+, 9_3+ via exact Takagi U = V0 * W_a: */
    Iv is2 = iv_inv(iv_sqrt(iv_from_int(2)));
    Iv V0r[9][9], V0i[9][9];
    for (int i = 0; i < 9; i++)
        for (int j = 0; j < 9; j++) { V0r[i][j] = z0; V0i[i][j] = z0; }
    V0r[0][0] = is2; V0r[1][0] = is2;
    V0i[0][1] = iv_neg(is2); V0i[1][1] = is2;
    for (int j = 0; j < 7; j++) {
        V0r[2 + j][2] = is7;
        for (int k = 1; k <= 3; k++) {
            V0r[2 + j][2 + 2 * k - 1] = iv_mul(s27, G->cs7[(k * j) % 7]);
            V0r[2 + j][2 + 2 * k]     = iv_mul(s27, G->sn7[(k * j) % 7]);
        }
    }
    build_rep9_r3(1, G, V0r, V0i, G->R3_91p);
    build_rep9_r3(2, G, V0r, V0i, G->R3_92p);
    build_rep9_r3(3, G, V0r, V0i, G->R3_93p);
}

/* ========================================================================= */
/* Certificate Storage & Strict Mod-7 D_7 Congruence Checking                */
/* ========================================================================= */

#define MAX_MODES 64
#define MAX_NRAD  32
#define MAX_M     36
#define MAX_TERMS 600

typedef struct { int kind; int pos; int m; int sgn; } EigMode;
typedef struct { int kind; int pos; int n; int sgn; } QMode;
typedef struct { int a, i, j; Iv w; } TensorTerm;

typedef struct {
    int M_ang, N_rad, N_Q;
    Iv tau_in, tau_out;
    Iv lam_71m, lam_91p, lam_92p;
    int n_71m, n_91p, n_92p, n_Q92, n_Q93;
    EigMode m_71m[MAX_MODES], m_91p[MAX_MODES], m_92p[MAX_MODES];
    Iv c_71m[MAX_MODES], c_91p[MAX_MODES], c_92p[MAX_MODES];
    Iv a_71m[MAX_MODES][MAX_NRAD + 2], a_91p[MAX_MODES][MAX_NRAD + 2], a_92p[MAX_MODES][MAX_NRAD + 2];
    QMode m_Q92[MAX_MODES], m_Q93[MAX_MODES];
    Iv c_Q92[MAX_MODES], c_Q93[MAX_MODES];
    /* 6 exact G-invariant tensors (ZERO entries dropped!):
       0: W_92p, 1: W_93p, 2: C_92m_91p, 3: C_92m_92p, 4: C_93m_91p, 5: C_93m_92p */
    int n_t[6];
    TensorTerm t[6][MAX_TERMS];
} Cert;

static void compute_radial_coeffs(Iv lam, int m, int N_rad, Iv *a) {
    a[0] = iv_from_int(1);
    for (int n = 0; n <= N_rad; n++) {
        Iv ap = (n >= 1) ? a[n - 1] : iv_from_int(0);
        Iv t1 = iv_mul(iv_sub(iv_from_int((int64_t)2 * n * (m + n)), lam), a[n]);
        Iv t2 = (n >= 1) ? iv_mul_int(ap, (int64_t)(n - 1) * (m + n - 1)) : iv_from_int(0);
        a[n + 1] = iv_div_int(iv_sub(t1, t2), (int64_t)(n + 1) * (m + n + 1));
    }
}

static void check_eig_d7(int rid, int kind, int pos, int m, int sgn, int M_ang) {
    if (m < 0 || m > M_ang) die("D7 eig mode m out of bounds");
    if (kind == 0) {
        if (!(pos == 0 && (m % 7 == 0) && sgn == 1)) die("D7 congruence failed: eig.cos0");
    } else if (kind == 1) {
        int k = 0;
        if (rid == 0) {
            if (pos != 1 && pos != 3 && pos != 5) die("D7 pos failed: rep7_1m.pair");
            k = (pos + 1) / 2; /* 1, 2, 3 */
        } else if (rid == 1) {
            static const int kt[4] = {1, 1, 2, 3};
            if (pos != 1 && pos != 3 && pos != 5 && pos != 7) die("D7 pos failed: rep9_1p.pair");
            k = kt[(pos - 1) / 2];
        } else {
            static const int kt[4] = {1, 2, 2, 3};
            if (pos != 1 && pos != 3 && pos != 5 && pos != 7) die("D7 pos failed: rep9_2p.pair");
            k = kt[(pos - 1) / 2];
        }
        if (!(m >= 1 && ((m % 7 == k && sgn == 1) || (m % 7 == 7 - k && sgn == -1)))) {
            die("D7 congruence failed: eig.pair");
        }
    } else die("invalid eig mode kind");
}

static void check_Q_d7(int qid, int kind, int pos, int n, int sgn, int N_Q) {
    if (n < 0 || n > N_Q) die("D7 Q mode n out of bounds");
    if (kind == 0) {
        if (!(pos == 0 && ((n + 2) % 7 == 0) && sgn == 1)) die("D7 congruence failed: Q.1d");
    } else if (kind == 1) {
        static const int kt0[4] = {1, 2, 2, 3};
        static const int kt1[4] = {1, 2, 3, 3};
        if (pos != 1 && pos != 3 && pos != 5 && pos != 7) die("D7 pos failed: Q.2d");
        int k = (qid == 0) ? kt0[(pos - 1) / 2] : kt1[(pos - 1) / 2];
        int r = (n + 2) % 7;
        if (!((r == k && sgn == -1) || (r == 7 - k && sgn == 1))) die("D7 congruence failed: Q.2d");
    } else die("invalid Q mode kind");
}

static void load_cert_txt(const char *path, Cert *C) {
    FILE *f = fopen(path, "r");
    if (!f) die("cannot open cert txt file");
    char b1[128], b2[128];
    if (fscanf(f, "%d %d %d %127s %127s", &C->M_ang, &C->N_rad, &C->N_Q, b1, b2) != 5) die("bad header");
    if (C->M_ang > MAX_M || C->N_rad > MAX_NRAD || C->N_Q > MAX_M) die("degree exceeds static max");
    C->tau_in = iv_from_dec_str(b1);
    C->tau_out = iv_from_dec_str(b2);

    Iv *lams[3] = {&C->lam_71m, &C->lam_91p, &C->lam_92p};
    int *ns[3] = {&C->n_71m, &C->n_91p, &C->n_92p};
    EigMode *ms[3] = {C->m_71m, C->m_91p, C->m_92p};
    Iv *cs[3] = {C->c_71m, C->c_91p, C->c_92p};
    Iv (*as[3])[MAX_NRAD + 2] = {C->a_71m, C->a_91p, C->a_92p};
    for (int r = 0; r < 3; r++) {
        if (fscanf(f, "%127s %d", b1, ns[r]) != 2) die("bad eig header");
        *lams[r] = iv_from_dec_str(b1);
        if (*ns[r] <= 0 || *ns[r] > MAX_MODES) die("bad eig mode count");
        for (int j = 0; j < *ns[r]; j++) {
            int kd, pos, m, sgn;
            if (fscanf(f, "%d %d %d %d %127s", &kd, &pos, &m, &sgn, b1) != 5) die("bad eig mode");
            check_eig_d7(r, kd, pos, m, sgn, C->M_ang);
            ms[r][j].kind = kd; ms[r][j].pos = pos; ms[r][j].m = m; ms[r][j].sgn = sgn;
            cs[r][j] = iv_from_dec_str(b1);
            compute_radial_coeffs(*lams[r], m, C->N_rad, as[r][j]);
        }
    }

    int *nqs[2] = {&C->n_Q92, &C->n_Q93};
    QMode *mqs[2] = {C->m_Q92, C->m_Q93};
    Iv *cqs[2] = {C->c_Q92, C->c_Q93};
    for (int qid = 0; qid < 2; qid++) {
        if (fscanf(f, "%d", nqs[qid]) != 1 || *nqs[qid] <= 0 || *nqs[qid] > MAX_MODES) die("bad Q count");
        for (int j = 0; j < *nqs[qid]; j++) {
            int kd, pos, n, sgn;
            if (fscanf(f, "%d %d %d %d %127s", &kd, &pos, &n, &sgn, b1) != 5) die("bad Q mode");
            check_Q_d7(qid, kd, pos, n, sgn, C->N_Q);
            mqs[qid][j].kind = kd; mqs[qid][j].pos = pos; mqs[qid][j].n = n; mqs[qid][j].sgn = sgn;
            cqs[qid][j] = iv_from_dec_str(b1);
        }
    }

    /* 6 exact G-invariant tensors: 0:W_92p, 1:W_93p, 2:C_92m_91p, 3:C_92m_92p, 4:C_93m_91p, 5:C_93m_92p */
    int dj_max[6] = {7, 7, 9, 9, 9, 9};
    for (int tid = 0; tid < 6; tid++) {
        if (fscanf(f, "%d", &C->n_t[tid]) != 1 || C->n_t[tid] <= 0 || C->n_t[tid] > MAX_TERMS) die("bad tensor count");
        for (int k = 0; k < C->n_t[tid]; k++) {
            int a, i, j;
            if (fscanf(f, "%d %d %d %127s %127s", &a, &i, &j, b1, b2) != 5) die("bad tensor term");
            if (a < 0 || a >= 9 || i < 0 || i >= 7 || j < 0 || j >= dj_max[tid]) die("tensor index OOB");
            if (tid <= 1 && j < i) die("symmetric tensor j < i");
            C->t[tid][k].a = a; C->t[tid][k].i = i; C->t[tid][k].j = j;
            C->t[tid][k].w = iv_make(parse_i128(b1), parse_i128(b2));
        }
    }
    fclose(f);
}

/* ========================================================================= */
/* Phase B: Jet3 Evaluators (Single Edge Half-Lens L_+, r_3)                 */
/* ========================================================================= */

typedef struct { Iv u0; Jet3 du, du2, du3; } UPre3;
typedef struct { Iv zr[MAX_M + 2], zi[MAX_M + 2]; Jet3 dx, dy, dz2_r, dz2_i, dz3_r, dz3_i; } ZPre3;

static UPre3 pre_u3(Jet3 u) {
    UPre3 p; p.u0 = u.c00; p.du = u; p.du.c00 = iv_from_int(0);
    p.du2 = j3_mul(p.du, p.du); p.du3 = j3_mul(p.du2, p.du); return p;
}

static Jet3 eval_rad3(const Iv *a, const UPre3 *up, int N_rad) {
    Iv z0 = iv_from_int(0), r0 = a[N_rad], r1 = z0, r2 = z0, r3 = z0, u0 = up->u0;
    for (int n = N_rad - 1; n >= 0; n--) {
        r3 = iv_add(iv_mul(r3, u0), r2); r2 = iv_add(iv_mul(r2, u0), r1);
        r1 = iv_add(iv_mul(r1, u0), r0); r0 = iv_add(iv_mul(r0, u0), a[n]);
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
    z.dx = jx; z.dx.c00 = iv_from_int(0); z.dy = jy; z.dy.c00 = iv_from_int(0);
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

static void eval_eig_j3(const UPre3 *up, const ZPre3 *zp, int d, int n_m, const EigMode *ms,
                        const Iv *cs_c, const Iv a_arr[][MAX_NRAD + 2], int N_rad, Jet3 *out) {
    Iv z0 = iv_from_int(0);
    for (int k = 0; k < d; k++) out[k] = j3_const(z0);
    for (int j = 0; j < n_m; j++) {
        Jet3 R = eval_rad3(a_arr[j], up, N_rad), re, im;
        eval_zpow3(zp, ms[j].m, &re, &im);
        Iv cj = cs_c[j]; int p = ms[j].pos;
        if (ms[j].kind == 0) out[p] = j3_add(out[p], j3_scale(j3_mul(R, re), cj));
        else {
            Iv scj = (ms[j].sgn == 1) ? cj : iv_neg(cj);
            out[p]     = j3_add(out[p],     j3_scale(j3_mul(R, re), cj));
            out[p + 1] = j3_add(out[p + 1], j3_scale(j3_mul(R, im), scj));
        }
    }
}

static void eval_Q_j3(const ZPre3 *zp, int d, int n_m, const QMode *ms, const Iv *cs_c,
                      Jet3 *qr, Jet3 *qi) {
    Iv z0 = iv_from_int(0);
    for (int a = 0; a < d; a++) { qr[a] = j3_const(z0); qi[a] = j3_const(z0); }
    for (int j = 0; j < n_m; j++) {
        Jet3 re, im; eval_zpow3(zp, ms[j].n, &re, &im);
        Iv cj = cs_c[j]; int p = ms[j].pos;
        if (ms[j].kind == 0) {
            qr[p] = j3_add(qr[p], j3_scale(re, cj));
            qi[p] = j3_add(qi[p], j3_scale(im, cj));
        } else {
            Iv scj = (ms[j].sgn == 1) ? cj : iv_neg(cj);
            qr[p]     = j3_add(qr[p],     j3_scale(re, cj));
            qi[p]     = j3_add(qi[p],     j3_scale(im, cj));
            qr[p + 1] = j3_sub(qr[p + 1], j3_scale(im, scj));
            qi[p + 1] = j3_add(qi[p + 1], j3_scale(re, scj));
        }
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

static void eval_jac4_j3(Jet3 jx, Jet3 jy, Iv rm, Iv omr2_sq, Jet3 *jr_out, Jet3 *ji_out) {
    Iv one = iv_from_int(1);
    Jet3 ar = j3_add_c(j3_neg(j3_scale(jx, rm)), one);
    Jet3 ai = j3_neg(j3_scale(jy, rm));
    Jet3 b2r = j3_sub(j3_mul(ar, ar), j3_mul(ai, ai));
    Jet3 b2i = j3_scale(j3_mul(ar, ai), iv_from_int(2));
    Jet3 b4r = j3_sub(j3_mul(b2r, b2r), j3_mul(b2i, b2i));
    Jet3 b4i = j3_scale(j3_mul(b2r, b2i), iv_from_int(2));
    Jet3 invb = j3_scale(j3_inv(j3_add(j3_mul(b4r, b4r), j3_mul(b4i, b4i))), omr2_sq);
    *jr_out = j3_mul(b4r, invb);
    *ji_out = j3_neg(j3_mul(b4i, invb));
}

/* ========================================================================= */
/* Phase A: 3-Chart Quintic Hermite PoU on T_{2,3,7}                         */
/* ========================================================================= */

static Iv p_quintic_val(Iv s) {
    Iv s2 = iv_sqr(s), s3 = iv_mul(s2, s);
    return iv_sub(iv_from_int(1), iv_mul(s3, iv_add(iv_sub(iv_from_int(10), iv_mul_int(s, 15)), iv_mul_int(s2, 6))));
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
    i128 s_lo = s_raw.lo > 0 ? s_raw.lo : 0, s_hi = s_raw.hi < SCALE ? s_raw.hi : SCALE;
    if (s_lo > s_hi) s_lo = s_hi;
    Iv s_cl = iv_make(s_lo, s_hi);
    Iv pv = iv_make(p_quintic_val(iv_make(s_hi, s_hi)).lo, p_quintic_val(iv_make(s_lo, s_lo)).hi);
    Iv psi1 = iv_mul(p_quintic_d1(s_cl), inv_w);
    Iv psi2 = iv_mul(p_quintic_d2(s_cl), iv_mul(inv_w, inv_w));
    Jet2 res;
    res.c00 = pv;
    res.c10 = iv_mul(psi1, tau_j.c10); res.c01 = iv_mul(psi1, tau_j.c01);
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
/* Phase C: Jet2 Evaluators for 16 Integrals + Ranges on T_{2,3,7}           */
/* ========================================================================= */

typedef struct { Iv u0; Jet2 du, du2; } UPre2;
typedef struct { Iv zr[MAX_M + 3], zi[MAX_M + 3]; Jet2 dx, dy, dz2_r, dz2_i; } ZPre2;

static UPre2 pre_u2(Jet2 u) {
    UPre2 p; p.u0 = u.c00; p.du = u; p.du.c00 = iv_from_int(0); p.du2 = j2_mul(p.du, p.du); return p;
}

static void eval_rad2_with_deriv(const Iv *a, const UPre2 *up, int N_rad, Jet2 *R_out, Jet2 *Rp_out) {
    Iv z0 = iv_from_int(0), r0 = a[N_rad], r1 = z0, r2 = z0, r3 = z0, u0 = up->u0;
    for (int n = N_rad - 1; n >= 0; n--) {
        r3 = iv_add(iv_mul(r3, u0), r2); r2 = iv_add(iv_mul(r2, u0), r1);
        r1 = iv_add(iv_mul(r1, u0), r0); r0 = iv_add(iv_mul(r0, u0), a[n]);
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
    z.dx = jx; z.dx.c00 = iv_from_int(0); z.dy = jy; z.dy.c00 = iv_from_int(0);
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

static void eval_eig_val_dz_j2(int d, int n_m, const EigMode *ms, const Iv *cs_c,
                               const Iv a_arr[][MAX_NRAD + 2], const UPre2 *up, int N_rad,
                               Jet2 xj, Jet2 yj, const ZPre2 *zp,
                               Jet2 *p, Jet2 *dzr, Jet2 *dzi) {
    Iv z0 = iv_from_int(0);
    for (int k = 0; k < d; k++) { p[k] = j2_const(z0); dzr[k] = j2_const(z0); dzi[k] = j2_const(z0); }
    for (int j = 0; j < n_m; j++) {
        Iv cj = cs_c[j]; int pos = ms[j].pos;
        if (ms[j].kind == 0) {
            Jet2 u, dr, di;
            mode_val_dz_j2(ms[j].m, a_arr[j], up, N_rad, xj, yj, zp, &u, &dr, &di, NULL, NULL, NULL);
            p[pos]   = j2_add(p[pos],   j2_scale(u, cj));
            dzr[pos] = j2_add(dzr[pos], j2_scale(dr, cj));
            dzi[pos] = j2_add(dzi[pos], j2_scale(di, cj));
        } else {
            Jet2 u, dur, dui, v, dvr, dvi;
            mode_val_dz_j2(ms[j].m, a_arr[j], up, N_rad, xj, yj, zp, &u, &dur, &dui, &v, &dvr, &dvi);
            Iv scj = (ms[j].sgn == 1) ? cj : iv_neg(cj);
            p[pos]       = j2_add(p[pos],       j2_scale(u, cj));
            dzr[pos]     = j2_add(dzr[pos],     j2_scale(dur, cj));
            dzi[pos]     = j2_add(dzi[pos],     j2_scale(dui, cj));
            p[pos + 1]   = j2_add(p[pos + 1],   j2_scale(v, scj));
            dzr[pos + 1] = j2_add(dzr[pos + 1], j2_scale(dvr, scj));
            dzi[pos + 1] = j2_add(dzi[pos + 1], j2_scale(dvi, scj));
        }
    }
}

static void eval_Q_j2(int d, int n_m, const QMode *ms, const Iv *cs_c, const ZPre2 *zp, Jet2 *qr, Jet2 *qi) {
    Iv z0 = iv_from_int(0);
    for (int a = 0; a < d; a++) { qr[a] = j2_const(z0); qi[a] = j2_const(z0); }
    for (int j = 0; j < n_m; j++) {
        Jet2 re, im; eval_zpow2(zp, ms[j].n, &re, &im);
        Iv cj = cs_c[j]; int p = ms[j].pos;
        if (ms[j].kind == 0) {
            qr[p] = j2_add(qr[p], j2_scale(re, cj));
            qi[p] = j2_add(qi[p], j2_scale(im, cj));
        } else {
            Iv scj = (ms[j].sgn == 1) ? cj : iv_neg(cj);
            qr[p]     = j2_add(qr[p],     j2_scale(re, cj));
            qi[p]     = j2_add(qi[p],     j2_scale(im, cj));
            qr[p + 1] = j2_sub(qr[p + 1], j2_scale(im, scj));
            qi[p + 1] = j2_add(qi[p + 1], j2_scale(re, scj));
        }
    }
}

static void eval_integrands_sv_j2(Jet2 sj, Jet2 vj, const Cert *C, const MacbeathGeom *G,
                                  Jet2 ints[16], Jet2 *q92_rho2, Jet2 *q93_rho2, Jet2 *fphi_raw) {
    Iv one = iv_from_int(1), z0 = iv_from_int(0);
    Jet2 msj = j2_scale(sj, G->t_pi7);
    Jet2 q2j = j2_add_c(j2_mul(msj, msj), one);
    Iv rm2 = iv_sqr(G->rm);
    Jet2 rad = j2_sqrt(j2_add_c(j2_neg(j2_scale(q2j, rm2)), one));
    Jet2 xmax = j2_div(j2_add_c(j2_neg(rad), one), j2_scale(q2j, G->rm));
    Jet2 xj = j2_mul(vj, xmax), yj = j2_mul(msj, xj);
    /* |Isom(X_7)| = 1008 triangles T_{2,3,7} tile Macbeath's surface X_7: */
    Jet2 jac_dxdy = j2_scale(j2_mul(vj, j2_mul(xmax, xmax)), iv_mul_int(G->t_pi7, 1008));

    Jet2 t2j = j2_add(j2_mul(xj, xj), j2_mul(yj, yj));
    Jet2 omr2 = j2_add_c(j2_neg(t2j), one);
    Jet2 omr2_sq = j2_mul(omr2, omr2);
    Jet2 rhoj = j2_scale_int(j2_inv(omr2_sq), 4);
    Jet2 inv_rho = j2_div_int(omr2_sq, 4);
    Jet2 jac_dA = j2_mul(jac_dxdy, rhoj);

    UPre2 up = pre_u2(t2j);
    int max_m = (C->M_ang > C->N_Q ? C->M_ang : C->N_Q) + 1;
    ZPre2 zp = pre_z2(xj, yj, max_m);

    Jet2 p7[7], dz7r[7], dz7i[7];
    eval_eig_val_dz_j2(7, C->n_71m, C->m_71m, C->c_71m, C->a_71m, &up, C->N_rad, xj, yj, &zp, p7, dz7r, dz7i);
    Jet2 p91[9], dz91r[9], dz91i[9];
    eval_eig_val_dz_j2(9, C->n_91p, C->m_91p, C->c_91p, C->a_91p, &up, C->N_rad, xj, yj, &zp, p91, dz91r, dz91i);
    Jet2 p92[9], dz92r[9], dz92i[9];
    eval_eig_val_dz_j2(9, C->n_92p, C->m_92p, C->c_92p, C->a_92p, &up, C->N_rad, xj, yj, &zp, p92, dz92r, dz92i);

    Jet2 q92r[9], q92i[9], q93r[9], q93i[9];
    eval_Q_j2(9, C->n_Q92, C->m_Q92, C->c_Q92, &zp, q92r, q92i);
    eval_Q_j2(9, C->n_Q93, C->m_Q93, C->c_Q93, &zp, q93r, q93i);

    /* mu^+ = conj(q^+)/rho; mu^- = -i mu^+ = (mu^+_i) - i(mu^+_r) */
    Jet2 m92pr[9], m92pi[9], m92mr[9], m92mi[9];
    Jet2 m93pr[9], m93pi[9], m93mr[9], m93mi[9];
    for (int a = 0; a < 9; a++) {
        m92pr[a] = j2_mul(q92r[a], inv_rho); m92pi[a] = j2_neg(j2_mul(q92i[a], inv_rho));
        m92mr[a] = m92pi[a];                 m92mi[a] = j2_neg(m92pr[a]);
        m93pr[a] = j2_mul(q93r[a], inv_rho); m93pi[a] = j2_neg(j2_mul(q93i[a], inv_rho));
        m93mr[a] = m93pi[a];                 m93mi[a] = j2_neg(m93pr[a]);
    }

    Jet2 phi2 = j2_const(z0), dz7_2 = j2_const(z0);
    for (int k = 0; k < 7; k++) {
        phi2  = j2_add(phi2,  j2_mul(p7[k], p7[k]));
        dz7_2 = j2_add(dz7_2, j2_add(j2_mul(dz7r[k], dz7r[k]), j2_mul(dz7i[k], dz7i[k])));
    }
    Jet2 u91_2 = j2_const(z0), dz91_2 = j2_const(z0), u92_2 = j2_const(z0), dz92_2 = j2_const(z0);
    for (int k = 0; k < 9; k++) {
        u91_2  = j2_add(u91_2,  j2_mul(p91[k], p91[k]));
        dz91_2 = j2_add(dz91_2, j2_add(j2_mul(dz91r[k], dz91r[k]), j2_mul(dz91i[k], dz91i[k])));
        u92_2  = j2_add(u92_2,  j2_mul(p92[k], p92[k]));
        dz92_2 = j2_add(dz92_2, j2_add(j2_mul(dz92r[k], dz92r[k]), j2_mul(dz92i[k], dz92i[k])));
    }
    Jet2 q92s = j2_const(z0), q93s = j2_const(z0);
    for (int a = 0; a < 9; a++) {
        q92s = j2_add(q92s, j2_add(j2_mul(q92r[a], q92r[a]), j2_mul(q92i[a], q92i[a])));
        q93s = j2_add(q93s, j2_add(j2_mul(q93r[a], q93r[a]), j2_mul(q93i[a], q93i[a])));
    }
    *q92_rho2 = j2_mul(j2_mul(q92s, inv_rho), inv_rho);
    *q93_rho2 = j2_mul(j2_mul(q93s, inv_rho), inv_rho);
    *fphi_raw = phi2;

    /* Precompute complex pairwise derivative products once:
       p77[i][j] = dz7[i]*dz7[j] (i<=j), p71[i][j] = dz7[i]*dz91[j], p72[i][j] = dz7[i]*dz92[j] */
    Jet2 p77r[7][7], p77i[7][7], p71r[7][9], p71i[7][9], p72r[7][9], p72i[7][9];
    for (int i = 0; i < 7; i++) {
        for (int j = i; j < 7; j++) {
            p77r[i][j] = j2_sub(j2_mul(dz7r[i], dz7r[j]), j2_mul(dz7i[i], dz7i[j]));
            p77i[i][j] = j2_add(j2_mul(dz7r[i], dz7i[j]), j2_mul(dz7i[i], dz7r[j]));
        }
        for (int j = 0; j < 9; j++) {
            p71r[i][j] = j2_sub(j2_mul(dz7r[i], dz91r[j]), j2_mul(dz7i[i], dz91i[j]));
            p71i[i][j] = j2_add(j2_mul(dz7r[i], dz91i[j]), j2_mul(dz7i[i], dz91r[j]));
            p72r[i][j] = j2_sub(j2_mul(dz7r[i], dz92r[j]), j2_mul(dz7i[i], dz92i[j]));
            p72i[i][j] = j2_add(j2_mul(dz7r[i], dz92i[j]), j2_mul(dz7i[i], dz92r[j]));
        }
    }

    /* 6 exact G-invariant tensor contractions (grouped by 'a' for exact linearity & speed):
       0: W_92p (m92p, p77), 1: W_93p (m93p, p77),
       2: C_92m_91p (m92m, p71), 3: C_92m_92p (m92m, p72),
       4: C_93m_91p (m93m, p71), 5: C_93m_92p (m93m, p72) */
    Jet2 tc[6];
    for (int tid = 0; tid < 6; tid++) {
        Jet2 sr[9], si[9];
        for (int a = 0; a < 9; a++) { sr[a] = j2_const(z0); si[a] = j2_const(z0); }
        for (int k = 0; k < C->n_t[tid]; k++) {
            int a = C->t[tid][k].a, i = C->t[tid][k].i, j = C->t[tid][k].j;
            Iv w = C->t[tid][k].w;
            Jet2 pr = (tid <= 1) ? p77r[i][j] : (tid == 2 || tid == 4) ? p71r[i][j] : p72r[i][j];
            Jet2 pi = (tid <= 1) ? p77i[i][j] : (tid == 2 || tid == 4) ? p71i[i][j] : p72i[i][j];
            sr[a] = j2_add(sr[a], j2_scale(pr, w));
            si[a] = j2_add(si[a], j2_scale(pi, w));
        }
        const Jet2 *mr = (tid == 0) ? m92pr : (tid == 1) ? m93pr : (tid <= 3) ? m92mr : m93mr;
        const Jet2 *mi = (tid == 0) ? m92pi : (tid == 1) ? m93pi : (tid <= 3) ? m92mi : m93mi;
        Jet2 acc = j2_const(z0);
        for (int a = 0; a < 9; a++) {
            acc = j2_add(acc, j2_sub(j2_mul(mr[a], sr[a]), j2_mul(mi[a], si[a])));
        }
        tc[tid] = j2_scale_int(acc, -8);
    }

    Jet2 grad7_euc = j2_scale_int(dz7_2, 4);
    ints[0]  = j2_mul(phi2, jac_dA);
    ints[1]  = j2_mul(grad7_euc, jac_dxdy);
    ints[2]  = j2_mul(u91_2, jac_dA);
    ints[3]  = j2_mul(j2_scale_int(dz91_2, 4), jac_dxdy);
    ints[4]  = j2_mul(u92_2, jac_dA);
    ints[5]  = j2_mul(j2_scale_int(dz92_2, 4), jac_dxdy);
    ints[6]  = j2_mul(j2_mul(q92s, inv_rho), jac_dxdy);
    ints[7]  = j2_mul(j2_mul(q93s, inv_rho), jac_dxdy);
    ints[8]  = j2_mul(tc[0], jac_dxdy);
    ints[9]  = j2_mul(tc[1], jac_dxdy);
    ints[10] = j2_mul(j2_mul(*q92_rho2, grad7_euc), jac_dxdy);
    ints[11] = j2_mul(j2_mul(*q93_rho2, grad7_euc), jac_dxdy);
    ints[12] = j2_mul(tc[2], jac_dxdy);
    ints[13] = j2_mul(tc[3], jac_dxdy);
    ints[14] = j2_mul(tc[4], jac_dxdy);
    ints[15] = j2_mul(tc[5], jac_dxdy);
}

static void self_test_arithmetic(void) {
    Iv s2 = iv_sqrt(iv_from_int(2)), s2sq = iv_mul(s2, s2);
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
    int N_pou  = (argc >= 3) ? atoi(argv[2]) : 80;
    int N_ov_x = (argc >= 4) ? atoi(argv[3]) : 220;
    int N_ov_y = (argc >= 5) ? atoi(argv[4]) : 260;
    int N_quad = (argc >= 6) ? atoi(argv[5]) : 36;

    static Cert C;
    static MacbeathGeom G;
    build_macbeath_geom(&G);
    if (argc >= 2 && strcmp(argv[1], "--dump-gens") == 0) {
        printf("{\n\"shift\": %d,\n", (int)SHIFT);
        dump_mat("R3_71m", 7, &G.R3_71m[0][0], (int)(sizeof(G.R3_71m[0]) / sizeof(Iv)), 0);
        dump_mat("R3_91p", 9, &G.R3_91p[0][0], (int)(sizeof(G.R3_91p[0]) / sizeof(Iv)), 0);
        dump_mat("R3_92p", 9, &G.R3_92p[0][0], (int)(sizeof(G.R3_92p[0]) / sizeof(Iv)), 0);
        dump_mat("R3_93p", 9, &G.R3_93p[0][0], (int)(sizeof(G.R3_93p[0]) / sizeof(Iv)), 1);
        printf("}\n");
        return 0;
    }
    for (int wi = 0; wi < 7; wi++) for (int wj = 0; wj < 7; wj++) G.R3_71m[wi][wj] = iv_widen_rep(G.R3_71m[wi][wj]);
    for (int wi = 0; wi < 9; wi++) for (int wj = 0; wj < 9; wj++) G.R3_91p[wi][wj] = iv_widen_rep(G.R3_91p[wi][wj]);
    for (int wi = 0; wi < 9; wi++) for (int wj = 0; wj < 9; wj++) G.R3_92p[wi][wj] = iv_widen_rep(G.R3_92p[wi][wj]);
    for (int wi = 0; wi < 9; wi++) for (int wj = 0; wj < 9; wj++) G.R3_93p[wi][wj] = iv_widen_rep(G.R3_93p[wi][wj]);
    load_cert_txt(argv[1], &C);

    Iv one = iv_from_int(1);
    Iv rm = G.rm, rm2 = iv_sqr(rm);

    /* ===================================================================== */
    /* PHASE A: 3-Chart Quintic Hermite PoU on T_{2,3,7}                     */
    /* ===================================================================== */
    Iv mx[7], my[7];
    for (int k = 0; k < 7; k++) {
        mx[k] = iv_mul(rm, G.cs7[k]);
        my[k] = iv_mul(rm, G.sn7[k]);
    }
    i128 max_tau0_hi = 0, min_tau_other_lo = 10 * SCALE;
    i128 max_g1 = 0, max_g2 = 0, max_l1 = 0, max_l2 = 0;

    for (int i = 0; i < N_pou; i++) {
        Iv sb = iv_make(iv_from_rat(i, N_pou).lo, iv_from_rat(i + 1, N_pou).hi);
        Iv ms = iv_mul(G.t_pi7, sb);
        Iv q2 = iv_add(one, iv_sqr(ms));
        Iv xmax = iv_div(iv_sub(one, iv_sqrt(iv_sub(one, iv_mul(rm2, q2)))), iv_mul(rm, q2));
        for (int j = 0; j < N_pou; j++) {
            Iv vb = iv_make(iv_from_rat(j, N_pou).lo, iv_from_rat(j + 1, N_pou).hi);
            Iv xb = iv_mul(vb, xmax), yb = iv_mul(ms, xb);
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
            Jet2 inv_d = j2_inv(denom);
            Jet2 chi1 = j2_mul(p1, inv_d), chi2 = j2_mul(p2, inv_d);
            Iv omr2 = iv_sub(one, t2b);
            Iv sc1 = iv_div_int(omr2, 2), sc2 = iv_div_int(iv_sqr(omr2), 4);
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
    /* PHASE B: Single Half-Lens L_+ Jet3 Overlap Certification (r_3)        */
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
    int max_m_ov = (C.M_ang > C.N_Q) ? C.M_ang : C.N_Q;

    i128 dD1_sq = 0, dgD1_sq = 0, dD2_sq = 0, dgD2_sq = 0, dD3_sq = 0, dgD3_sq = 0;
    i128 dmu92_sq = 0, dmu93_sq = 0;
    int ov_boxes = 0;

    for (int i = 0; i < N_ov_x; i++) {
        Iv xl = iv_add(x_min, iv_mul_int(dx_ov, i)), xh = iv_add(x_min, iv_mul_int(dx_ov, i + 1));
        Iv xb = iv_make(xl.lo, xh.hi);
        Iv x0 = iv_make(xl.lo + ((xh.hi - xl.lo) >> 1), xl.lo + ((xh.hi - xl.lo) >> 1));
        Iv hx_b = iv_make(xh.hi - x0.lo, xh.hi - x0.lo);
        for (int j = 0; j < N_ov_y; j++) {
            Iv yl = iv_mul_int(dy_ov, j), yh = iv_mul_int(dy_ov, j + 1);
            Iv yb = iv_make(yl.lo, yh.hi);
            Iv y0 = iv_make(yl.lo + ((yh.hi - yl.lo) >> 1), yl.lo + ((yh.hi - yl.lo) >> 1));
            Iv hy_b = iv_make(yh.hi - y0.lo, yh.hi - y0.lo);

            Iv t0_b = iv_add(iv_sqr(xb), iv_sqr(yb));
            if (t0_b.lo > C.tau_out.hi) continue;
            Iv d1x = iv_sub(xb, rm), d1r = iv_sub(one, iv_mul(rm, xb)), d1i = iv_neg(iv_mul(rm, yb));
            Iv t1_b = iv_div(iv_add(iv_sqr(d1x), iv_sqr(yb)), iv_add(iv_sqr(d1r), iv_sqr(d1i)));
            if (t1_b.lo > C.tau_out.hi) continue;
            ov_boxes++;

            Jet3 jx0 = j3_var_x(x0), jy0 = j3_var_y(y0), jxb = j3_var_x(xb), jyb = j3_var_y(yb);
            Jet3 rx0, ry0, rxb, ryb;
            eval_r3_j3(jx0, jy0, rm, &rx0, &ry0);
            eval_r3_j3(jxb, jyb, rm, &rxb, &ryb);

            /* Hoisted radial UPre3 & angular ZPre3 tables shared across all 5 witnesses: */
            UPre3 up0  = pre_u3(j3_add(j3_mul(jx0, jx0), j3_mul(jy0, jy0)));
            UPre3 upr0 = pre_u3(j3_add(j3_mul(rx0, rx0), j3_mul(ry0, ry0)));
            UPre3 upb  = pre_u3(j3_add(j3_mul(jxb, jxb), j3_mul(jyb, jyb)));
            UPre3 uprb = pre_u3(j3_add(j3_mul(rxb, rxb), j3_mul(ryb, ryb)));
            ZPre3 zp0  = pre_z3(jx0, jy0, max_m_ov);
            ZPre3 zpr0 = pre_z3(rx0, ry0, max_m_ov);
            ZPre3 zpb  = pre_z3(jxb, jyb, max_m_ov);
            ZPre3 zprb = pre_z3(rxb, ryb, max_m_ov);

            Iv omr2_hi = iv_make(iv_sub(one, t0_b).hi, iv_sub(one, t0_b).hi);
            Iv gfac_sq = iv_sqr(iv_div_int(omr2_hi, 2));
            Iv rho_lo = iv_div(iv_from_int(4), iv_sqr(iv_sub(one, iv_make(t0_b.lo, t0_b.lo))));

            /* --- 3 Eigenmodes: 7_1- (d=7), 9_1+ (d=9), 9_2+ (d=9) --- */
            for (int rid = 0; rid < 3; rid++) {
                int d = (rid == 0) ? 7 : 9;
                int nm = (rid == 0) ? C.n_71m : (rid == 1 ? C.n_91p : C.n_92p);
                const EigMode *ms = (rid == 0) ? C.m_71m : (rid == 1 ? C.m_91p : C.m_92p);
                const Iv *cs = (rid == 0) ? C.c_71m : (rid == 1 ? C.c_91p : C.c_92p);
                const Iv (*aa)[MAX_NRAD + 2] = (rid == 0) ? C.a_71m : (rid == 1 ? C.a_91p : C.a_92p);
                Jet3 p0[9], pr0[9], pb[9], prb[9];
                eval_eig_j3(&up0,  &zp0,  d, nm, ms, cs, aa, C.N_rad, p0);
                eval_eig_j3(&upr0, &zpr0, d, nm, ms, cs, aa, C.N_rad, pr0);
                eval_eig_j3(&upb,  &zpb,  d, nm, ms, cs, aa, C.N_rad, pb);
                eval_eig_j3(&uprb, &zprb, d, nm, ms, cs, aa, C.N_rad, prb);
                Iv vsq = iv_from_int(0), gsq = iv_from_int(0);
                for (int r = 0; r < d; r++) {
                    Jet3 dm = j3_neg(p0[r]), db = j3_neg(pb[r]);
                    for (int c = 0; c < d; c++) {
                        Iv mrc = (rid == 0) ? G.R3_71m[r][c] : (rid == 1 ? G.R3_91p[r][c] : G.R3_92p[r][c]);
                        dm = j3_add(dm, j3_scale(pr0[c], mrc));
                        db = j3_add(db, j3_scale(prb[c], mrc));
                    }
                    Iv v, fx, fy;
                    j3_enclose_val_grad(dm, db, hx_b, hy_b, &v, &fx, &fy);
                    vsq = iv_add(vsq, iv_sqr(iv_abs_max(v)));
                    gsq = iv_add(gsq, iv_mul(gfac_sq, iv_add(iv_sqr(iv_abs_max(fx)), iv_sqr(iv_abs_max(fy)))));
                }
                if (rid == 0)      { if (vsq.hi > dD1_sq) dD1_sq = vsq.hi; if (gsq.hi > dgD1_sq) dgD1_sq = gsq.hi; }
                else if (rid == 1) { if (vsq.hi > dD2_sq) dD2_sq = vsq.hi; if (gsq.hi > dgD2_sq) dgD2_sq = gsq.hi; }
                else               { if (vsq.hi > dD3_sq) dD3_sq = vsq.hi; if (gsq.hi > dgD3_sq) dgD3_sq = gsq.hi; }
            }

            /* --- 2 Holomorphic Quadratic Differentials: Q_92+ (d=9), Q_93+ (d=9) --- */
            Jet3 jr0, ji0, jrb, jib;
            eval_jac4_j3(jx0, jy0, rm, omr2_sq, &jr0, &ji0);
            eval_jac4_j3(jxb, jyb, rm, omr2_sq, &jrb, &jib);
            for (int qid = 0; qid < 2; qid++) {
                int nm = (qid == 0) ? C.n_Q92 : C.n_Q93;
                const QMode *ms = (qid == 0) ? C.m_Q92 : C.m_Q93;
                const Iv *cs = (qid == 0) ? C.c_Q92 : C.c_Q93;
                Jet3 q0r[9], q0i[9], qrr0[9], qri0[9], qbr[9], qbi[9], qrrb[9], qrib[9];
                eval_Q_j3(&zp0,  9, nm, ms, cs, q0r,  q0i);
                eval_Q_j3(&zpr0, 9, nm, ms, cs, qrr0, qri0);
                eval_Q_j3(&zpb,  9, nm, ms, cs, qbr,  qbi);
                eval_Q_j3(&zprb, 9, nm, ms, cs, qrrb, qrib);
                Iv ssq = iv_from_int(0);
                for (int r = 0; r < 9; r++) {
                    /* Antilinear r3: conj(q(r3(z))) * jac */
                    Jet3 pmr = j3_add(j3_mul(qrr0[r], jr0), j3_mul(qri0[r], ji0));
                    Jet3 pmi = j3_sub(j3_mul(qrr0[r], ji0), j3_mul(qri0[r], jr0));
                    Jet3 pbr = j3_add(j3_mul(qrrb[r], jrb), j3_mul(qrib[r], jib));
                    Jet3 pbi = j3_sub(j3_mul(qrrb[r], jib), j3_mul(qrib[r], jrb));
                    for (int c = 0; c < 9; c++) {
                        Iv mrc = (qid == 0) ? G.R3_92p[r][c] : G.R3_93p[r][c];
                        pmr = j3_sub(pmr, j3_scale(q0r[c], mrc));
                        pmi = j3_sub(pmi, j3_scale(q0i[c], mrc));
                        pbr = j3_sub(pbr, j3_scale(qbr[c], mrc));
                        pbi = j3_sub(pbi, j3_scale(qbi[c], mrc));
                    }
                    Iv vr, vi, d1, d2;
                    j3_enclose_val_grad(pmr, pbr, hx_b, hy_b, &vr, &d1, &d2);
                    j3_enclose_val_grad(pmi, pbi, hx_b, hy_b, &vi, &d1, &d2);
                    ssq = iv_add(ssq, iv_add(iv_sqr(iv_abs_max(vr)), iv_sqr(iv_abs_max(vi))));
                }
                Iv musq = iv_div(ssq, iv_sqr(rho_lo));
                if (qid == 0) { if (musq.hi > dmu92_sq) dmu92_sq = musq.hi; }
                else          { if (musq.hi > dmu93_sq) dmu93_sq = musq.hi; }
            }
        }
    }

    /* ===================================================================== */
    /* PHASE C: 2D Midpoint Quadrature over T_{2,3,7} (N_quad x N_quad Jet2) */
    /* ===================================================================== */
    Iv totals[16];
    for (int k = 0; k < 16; k++) totals[k] = iv_from_int(0);
    i128 q92_rho2_hi = 0, q93_rho2_hi = 0;
    i128 fphi_lo = 100 * SCALE, fphi_hi = 0;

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
            Jet2 im[16], ib[16], q92m, q92b, q93m, q93b, fpm, fpb;
            eval_integrands_sv_j2(j2_var_x(s0), j2_var_y(v0), &C, &G, im, &q92m, &q93m, &fpm);
            eval_integrands_sv_j2(j2_var_x(sb), j2_var_y(vb), &C, &G, ib, &q92b, &q93b, &fpb);
            for (int k = 0; k < 16; k++) {
                Iv val = iv_add(im[k].c00, iv_add(iv_add(iv_mul(err_s, ib[k].c20), iv_mul(err_v, ib[k].c02)),
                                   iv_mul(ib[k].c11, err_uv)));
                totals[k] = iv_add(totals[k], iv_mul(area_box, val));
            }
            Iv e92 = iv_add(iv_add(iv_add(q92m.c00, iv_mul(q92m.c10, Uq)), iv_mul(q92m.c01, Vq)),
                            iv_add(iv_add(iv_mul(q92b.c20, Uq2), iv_mul(q92b.c11, UVq)), iv_mul(q92b.c02, Vq2)));
            Iv e93 = iv_add(iv_add(iv_add(q93m.c00, iv_mul(q93m.c10, Uq)), iv_mul(q93m.c01, Vq)),
                            iv_add(iv_add(iv_mul(q93b.c20, Uq2), iv_mul(q93b.c11, UVq)), iv_mul(q93b.c02, Vq2)));
            Iv ef  = iv_add(iv_add(iv_add(fpm.c00,  iv_mul(fpm.c10,  Uq)), iv_mul(fpm.c01,  Vq)),
                            iv_add(iv_add(iv_mul(fpb.c20,  Uq2), iv_mul(fpb.c11,  UVq)), iv_mul(fpb.c02,  Vq2)));
            if (e92.hi > q92_rho2_hi) q92_rho2_hi = e92.hi;
            if (e93.hi > q93_rho2_hi) q93_rho2_hi = e93.hi;
            if (ef.lo < fphi_lo) fphi_lo = ef.lo;
            if (ef.hi > fphi_hi) fphi_hi = ef.hi;
        }
    }

    printf("{\n");
    printf("  \"shift\": %d,\n", SHIFT);
    printf("  \"ov_boxes\": %d,\n", ov_boxes);
    print_iv_json("eta", G.eta, 1);
    print_iv_json("y9", G.y9, 1);
    print_iv_json("max_tau0", iv_make(0, max_tau0_hi), 1);
    print_iv_json("min_tau_other", iv_make(min_tau_other_lo, 10 * SCALE), 1);
    print_iv_json("grad_chi_sum", iv_make(0, max_g1 + max_g2), 1);
    print_iv_json("lap_chi_sum", iv_make(0, max_l1 + max_l2), 1);
    print_iv_json("dD1", iv_sqrt(iv_make(0, dD1_sq)), 1);
    print_iv_json("dgD1", iv_sqrt(iv_make(0, dgD1_sq)), 1);
    print_iv_json("dD2", iv_sqrt(iv_make(0, dD2_sq)), 1);
    print_iv_json("dgD2", iv_sqrt(iv_make(0, dgD2_sq)), 1);
    print_iv_json("dD3", iv_sqrt(iv_make(0, dD3_sq)), 1);
    print_iv_json("dgD3", iv_sqrt(iv_make(0, dgD3_sq)), 1);
    print_iv_json("dmu92_ov", iv_sqrt(iv_make(0, dmu92_sq)), 1);
    print_iv_json("dmu93_ov", iv_sqrt(iv_make(0, dmu93_sq)), 1);
    for (int k = 0; k < 16; k++) {
        char kname[16]; snprintf(kname, sizeof(kname), "tot_%d", k);
        print_iv_json(kname, totals[k], 1);
    }
    print_iv_json("Q92_rho2_max", iv_make(0, q92_rho2_hi), 1);
    print_iv_json("Q93_rho2_max", iv_make(0, q93_rho2_hi), 1);
    print_iv_json("Fphi_raw_range", iv_make(fphi_lo, fphi_hi), 0);
    printf("}\n");
    return 0;
}
