/*
 * Pure-Integer Fixed-Point Interval Certifier for Bring's Curve X_4 (Genus 4)
 * Strict Local Maximality Proof in 18D Teichmuller Space T_4
 * (Scale S = 2^56, 256-bit exact mul/div/isqrt).
 *
 * Pure-integer fixed-point arithmetic only (no floating-point types or -lm).
 * Every arithmetic operation is outward-rounded with exact integer floor/ceil
 * and explicit overflow guards.
 *
 * Compile:
 *   clang -O3 -std=c99 -Wall -Wextra -Werror certify_bring_core.c -o certify_bring_core
 *
 * Usage:
 *   ./certify_bring_core <cert_txt_file> [N_pou] [N_ov_x] [N_ov_y] [N_quad]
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
/* Exact Algebraic Bring Geometry & Closed-Form S_5 x C_2 Irreps             */
/* ========================================================================= */

typedef struct {
    Iv phi;
    Iv cs[5], sn[5];
    Iv c_pi5, s_pi5, t_pi5, rm, r_diag, md_x, md_y;
    Iv R3_6m[6][6], Gd_6m[6][6];
    Iv R3_5p[5][5], Gd_5p[5][5];
    Iv R3_5pp[5][5], Gd_5pp[5][5];
    Iv R3_4p[4][4], Gd_4p[4][4];
} BringGeom;

static Iv eval_phi_poly(Iv x) {
    return iv_sub(iv_sub(iv_sqr(x), x), iv_from_int(1));
}

static void mat_mul_n(int d, const Iv A[6][6], const Iv B[6][6], Iv C[6][6]) {
    Iv z0 = iv_from_int(0);
    for (int i = 0; i < d; i++) {
        for (int j = 0; j < d; j++) {
            Iv acc = z0;
            for (int k = 0; k < d; k++) acc = iv_add(acc, iv_mul(A[i][k], B[k][j]));
            C[i][j] = acc;
        }
    }
}


/* ===== Representation-matrix widening (manuscript Section 6; certify_reps_bring.py) =====
 * The closed-form generator matrices of the base representations 4+ and 5+ enclose exact algebraic matrices
 * A_k close to, but not proved equal to, an exact representation.  The stability certificate shows that an
 * exact orthogonal representation sigma' satisfies |sigma'(s_k) - A_k| <= 1e-13; widening every entry by
 * REP_WIDEN_UNITS * 2^-56 >= 1e-13 BEFORE the derived matrices (g_d, wedge^2) are formed makes all
 * matrices used below enclose the corresponding values of sigma'. */
#define REP_WIDEN_UNITS ((i128)7206)  /* 7206 * 2^-56 = 1.00002e-13 */
static int g_dump_gens = 0;
static Iv iv_widen_rep(Iv x) { return iv_make(x.lo - REP_WIDEN_UNITS, x.hi + REP_WIDEN_UNITS); }
static void print_i128_dec(i128 v) {
    char buf[64]; int n = 0; int neg = v < 0;
    unsigned __int128 u = neg ? (unsigned __int128)(-(v + 1)) + 1u : (unsigned __int128)v;
    if (u == 0) buf[n++] = '0';
    while (u > 0) { buf[n++] = (char)('0' + (int)(u % 10u)); u /= 10u; }
    if (neg) putchar('-');
    while (n > 0) putchar(buf[--n]);
}
static void dump_mat6(const char *name, int d, Iv M[6][6], int last) {
    printf("\"%s\": [", name);
    for (int i = 0; i < d; i++) for (int j = 0; j < d; j++) {
        printf("[\""); print_i128_dec(M[i][j].lo); printf("\", \""); print_i128_dec(M[i][j].hi); printf("\"]");
        if (!(i == d - 1 && j == d - 1)) printf(", ");
    }
    printf("]%s\n", last ? "" : ",");
}

static void build_bring_geom(BringGeom *G) {
    /* Exact bisection of phi^2 - phi - 1 = 0 on [1, 2]: */
    i128 lo = SCALE, hi = 2 * SCALE;
    for (int it = 0; it < 60 && hi - lo > 1; it++) {
        i128 mid = lo + ((hi - lo) >> 1);
        Iv fm = eval_phi_poly(iv_make(mid, mid));
        if (fm.hi < 0) lo = mid;
        else if (fm.lo > 0) hi = mid;
        else break;
    }
    if (!(eval_phi_poly(iv_make(lo, lo)).hi < 0 && eval_phi_poly(iv_make(hi, hi)).lo > 0)) {
        die("phi bisection IVT check failed");
    }
    G->phi = iv_make(lo, hi);
    Iv phi = G->phi, one = iv_from_int(1), z0 = iv_from_int(0);
    Iv c1 = iv_div_int(iv_sub(phi, one), 2);
    Iv c2 = iv_neg(iv_div_int(phi, 2));
    Iv s1 = iv_sqrt(iv_sub(one, iv_sqr(c1)));
    Iv s2 = iv_sqrt(iv_sub(one, iv_sqr(c2)));
    G->cs[0] = one; G->cs[1] = c1; G->cs[2] = c2; G->cs[3] = c2; G->cs[4] = c1;
    G->sn[0] = z0;  G->sn[1] = s1; G->sn[2] = s2; G->sn[3] = iv_neg(s2); G->sn[4] = iv_neg(s1);

    G->c_pi5 = iv_div_int(phi, 2);
    G->s_pi5 = iv_sqrt(iv_sub(one, iv_sqr(G->c_pi5)));
    G->t_pi5 = iv_div(G->s_pi5, G->c_pi5);
    G->rm = iv_sqrt(c1);
    G->r_diag = iv_sqrt(iv_sub(one, iv_sqr(G->t_pi5)));
    G->md_x = iv_mul(G->r_diag, G->c_pi5);
    G->md_y = iv_mul(G->r_diag, G->s_pi5);

    /* Permutations R2_P = (2,1,0,4,3), R3_P = (0,1,4,3,2): */
    int p2[5] = {2, 1, 0, 4, 3};
    int p3[5] = {0, 1, 4, 3, 2};

    /* 1. 4+: F5 (4x5) in shifted index j = (i - 3) % 5: */
    Iv sq25 = iv_sqrt(iv_from_rat(2, 5));
    Iv F5[4][5];
    for (int k = 1; k <= 2; k++) {
        for (int i = 0; i < 5; i++) {
            int j = (i + 2) % 5; /* (i - 3) mod 5 */
            F5[2 * k - 2][i] = iv_mul(sq25, G->cs[(k * j) % 5]);
            F5[2 * k - 1][i] = iv_mul(sq25, G->sn[(k * j) % 5]);
        }
    }
    Iv R2_4[6][6], R3_4[6][6], T23_4[6][6], Gd_4[6][6];
    for (int r = 0; r < 4; r++) {
        for (int c = 0; c < 4; c++) {
            Iv a2 = z0, a3 = z0;
            for (int i = 0; i < 5; i++) {
                a2 = iv_add(a2, iv_mul(F5[r][p2[i]], F5[c][i]));
                a3 = iv_add(a3, iv_mul(F5[r][p3[i]], F5[c][i]));
            }
            R2_4[r][c] = a2; R3_4[r][c] = a3;
            G->R3_4p[r][c] = a3;
        }
    }
    if (g_dump_gens) { printf("{\n\"shift\": %d,\n", (int)SHIFT); dump_mat6("R2_4", 4, R2_4, 0); dump_mat6("R3_4", 4, R3_4, 0); }
    for (int r = 0; r < 4; r++)
        for (int c = 0; c < 4; c++) {
            R2_4[r][c] = iv_widen_rep(R2_4[r][c]); R3_4[r][c] = iv_widen_rep(R3_4[r][c]);
            G->R3_4p[r][c] = R3_4[r][c];
        }
    mat_mul_n(4, R2_4, R3_4, T23_4);
    mat_mul_n(4, T23_4, T23_4, Gd_4);
    for (int r = 0; r < 4; r++)
        for (int c = 0; c < 4; c++) G->Gd_4p[r][c] = Gd_4[r][c];

    /* 2. 5+ and 5p+: Q5 (5x10) on the 10 unordered pairs in shifted j-coordinates! */
    int subs[10][2];
    for (int j = 0; j < 5; j++) {
        int u = (j + 3) % 5, v = (j + 2) % 5;
        if (u > v) { int t = u; u = v; v = t; }
        subs[j][0] = u; subs[j][1] = v;
        u = (j + 4) % 5; v = (j + 1) % 5;
        if (u > v) { int t = u; u = v; v = t; }
        subs[5 + j][0] = u; subs[5 + j][1] = v;
    }
    int p2j[5], p3j[5], map2[10], map3[10];
    for (int j = 0; j < 5; j++) {
        p2j[j] = (p2[(j + 3) % 5] + 2) % 5;
        p3j[j] = (p3[(j + 3) % 5] + 2) % 5;
    }
    for (int idx = 0; idx < 10; idx++) {
        int u2 = p2j[subs[idx][0]], v2 = p2j[subs[idx][1]];
        if (u2 > v2) { int t = u2; u2 = v2; v2 = t; }
        int u3 = p3j[subs[idx][0]], v3 = p3j[subs[idx][1]];
        if (u3 > v3) { int t = u3; u3 = v3; v3 = t; }
        map2[idx] = -1; map3[idx] = -1;
        for (int r = 0; r < 10; r++) {
            if (subs[r][0] == u2 && subs[r][1] == v2) map2[idx] = r;
            if (subs[r][0] == u3 && subs[r][1] == v3) map3[idx] = r;
        }
        if (map2[idx] < 0 || map3[idx] < 0) die("perm10 map failed");
    }
    Iv Q5[5][10];
    Iv inv_s10 = iv_inv(iv_sqrt(iv_from_int(10)));
    Iv snrm = iv_sqrt(iv_from_rat(8, 15));
    for (int j = 0; j < 5; j++) {
        Q5[0][j] = inv_s10; Q5[0][5 + j] = iv_neg(inv_s10);
        Q5[1][j]     = iv_mul(snrm, iv_mul(c1, G->cs[j]));
        Q5[1][5 + j] = iv_neg(iv_mul(snrm, iv_mul(c2, G->cs[j])));
        Q5[2][j]     = iv_mul(snrm, iv_mul(c1, G->sn[j]));
        Q5[2][5 + j] = iv_neg(iv_mul(snrm, iv_mul(c2, G->sn[j])));
        Q5[3][j]     = iv_mul(snrm, iv_mul(c2, G->cs[(2 * j) % 5]));
        Q5[3][5 + j] = iv_neg(iv_mul(snrm, iv_mul(c1, G->cs[(2 * j) % 5])));
        Q5[4][j]     = iv_mul(snrm, iv_mul(c2, G->sn[(2 * j) % 5]));
        Q5[4][5 + j] = iv_neg(iv_mul(snrm, iv_mul(c1, G->sn[(2 * j) % 5])));
    }
    Iv R2_5[6][6], R3_5[6][6], T23_5[6][6], Gd_5[6][6];
    for (int r = 0; r < 5; r++) {
        for (int c = 0; c < 5; c++) {
            Iv a2 = z0, a3 = z0;
            for (int k = 0; k < 10; k++) {
                a2 = iv_add(a2, iv_mul(Q5[r][map2[k]], Q5[c][k]));
                a3 = iv_add(a3, iv_mul(Q5[r][map3[k]], Q5[c][k]));
            }
            R2_5[r][c] = a2; R3_5[r][c] = a3;
            G->R3_5p[r][c] = a3;
            G->R3_5pp[r][c] = iv_neg(a3);
        }
    }
    if (g_dump_gens) { dump_mat6("R2_5", 5, R2_5, 0); dump_mat6("R3_5", 5, R3_5, 1); printf("}\n"); }
    for (int r = 0; r < 5; r++)
        for (int c = 0; c < 5; c++) {
            R2_5[r][c] = iv_widen_rep(R2_5[r][c]); R3_5[r][c] = iv_widen_rep(R3_5[r][c]);
            G->R3_5p[r][c] = R3_5[r][c];
            G->R3_5pp[r][c] = iv_neg(R3_5[r][c]);
        }
    mat_mul_n(5, R2_5, R3_5, T23_5);
    mat_mul_n(5, T23_5, T23_5, Gd_5);
    for (int r = 0; r < 5; r++) {
        for (int c = 0; c < 5; c++) {
            G->Gd_5p[r][c] = Gd_5[r][c];
            G->Gd_5pp[r][c] = Gd_5[r][c]; /* (-R3)^2 cancels sign! */
        }
    }

    /* 3. 6- = U6^T * (-Lambda^2(4+)) * U6: */
    int pr6[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    Iv is2 = iv_inv(iv_sqrt(iv_from_int(2))), nis2 = iv_neg(is2);
    Iv U6[6][6] = {
        {one, z0,   z0,   z0,   z0,   z0},
        {z0,  z0,   z0, nis2,   z0, nis2},
        {z0,  z0,  is2,   z0, nis2,   z0},
        {z0,  z0, nis2,   z0, nis2,   z0},
        {z0,  z0,   z0, nis2,   z0,  is2},
        {z0, one,   z0,   z0,   z0,   z0},
    };
    Iv U6T[6][6];
    for (int i = 0; i < 6; i++)
        for (int j = 0; j < 6; j++) U6T[i][j] = U6[j][i];
    Iv W2_2[6][6], W2_3[6][6];
    for (int r = 0; r < 6; r++) {
        int a = pr6[r][0], b = pr6[r][1];
        for (int c = 0; c < 6; c++) {
            int u = pr6[c][0], v = pr6[c][1];
            W2_2[r][c] = iv_neg(iv_sub(iv_mul(R2_4[a][u], R2_4[b][v]), iv_mul(R2_4[a][v], R2_4[b][u])));
            W2_3[r][c] = iv_neg(iv_sub(iv_mul(R3_4[a][u], R3_4[b][v]), iv_mul(R3_4[a][v], R3_4[b][u])));
        }
    }
    Iv tmp6[6][6], R2_6[6][6], R3_6[6][6], T23_6[6][6];
    mat_mul_n(6, U6T, W2_2, tmp6); mat_mul_n(6, tmp6, U6, R2_6);
    mat_mul_n(6, U6T, W2_3, tmp6); mat_mul_n(6, tmp6, U6, R3_6);
    mat_mul_n(6, R2_6, R3_6, T23_6);
    mat_mul_n(6, T23_6, T23_6, G->Gd_6m);
    for (int r = 0; r < 6; r++)
        for (int c = 0; c < 6; c++) G->R3_6m[r][c] = R3_6[r][c];
}

/* ========================================================================= */
/* Certificate Storage & Strict Mod-5 D_5 Congruence Checking                */
/* ========================================================================= */

#define MAX_MODES 64
#define MAX_NRAD  32
#define MAX_M     36
#define MAX_TERMS 180

typedef struct { int kind; int pos; int m; int sgn; } EigMode;
typedef struct { int kind; int pos; int n; int sgn; } QMode;
typedef struct { int a, i, j; Iv w; } TensorTerm;

typedef struct {
    int M_ang, N_rad, N_Q;
    Iv tau_in, tau_out;
    Iv lam_6m, lam_5p, lam_5pp;
    int n_6m, n_5p, n_5pp, n_Q4, n_Q5;
    EigMode m_6m[MAX_MODES], m_5p[MAX_MODES], m_5pp[MAX_MODES];
    Iv c_6m[MAX_MODES], c_5p[MAX_MODES], c_5pp[MAX_MODES];
    Iv a_6m[MAX_MODES][MAX_NRAD + 2], a_5p[MAX_MODES][MAX_NRAD + 2], a_5pp[MAX_MODES][MAX_NRAD + 2];
    QMode m_Q4[MAX_MODES], m_Q5[MAX_MODES];
    Iv c_Q4[MAX_MODES], c_Q5[MAX_MODES];
    /* 7 exact G-invariant tensors (ZERO entries dropped!): */
    int n_t[7];
    TensorTerm t[7][MAX_TERMS];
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

static void check_eig_d5(int rep_id, int kind, int pos, int m, int sgn, int M_ang) {
    if (m < 0 || m > M_ang) die("D5 mode m out of bounds");
    if (rep_id == 0) { /* 6-: cos0 at pos 0,1; pair at pos 2(k=1), 4(k=2) */
        if (kind == 0) {
            if (!((pos == 0 || pos == 1) && (m % 5 == 0) && sgn == 1)) die("D5 congruence failed: rep6m.cos0");
        } else if (kind == 1) {
            if (pos != 2 && pos != 4) die("D5 pos failed: rep6m.pair");
            int k = pos / 2;
            if (!(m >= 1 && ((m % 5 == k && sgn == 1) || (m % 5 == 5 - k && sgn == -1)))) die("D5 congruence failed: rep6m.pair");
        } else die("invalid mode kind");
    } else { /* 5+ and 5p+: cos0 at pos 0; pair at pos 1(k=1), 3(k=2) */
        if (kind == 0) {
            if (!(pos == 0 && (m % 5 == 0) && sgn == 1)) die("D5 congruence failed: rep5.cos0");
        } else if (kind == 1) {
            if (pos != 1 && pos != 3) die("D5 pos failed: rep5.pair");
            int k = (pos + 1) / 2;
            if (!(m >= 1 && ((m % 5 == k && sgn == 1) || (m % 5 == 5 - k && sgn == -1)))) die("D5 congruence failed: rep5.pair");
        } else die("invalid mode kind");
    }
}

static void load_cert_txt(const char *path, Cert *C) {
    FILE *f = fopen(path, "r");
    if (!f) die("cannot open cert txt file");
    char b1[128], b2[128];
    if (fscanf(f, "%d %d %d %127s %127s", &C->M_ang, &C->N_rad, &C->N_Q, b1, b2) != 5) die("bad header");
    if (C->M_ang > MAX_M || C->N_rad > MAX_NRAD || C->N_Q > MAX_M) die("degree exceeds static max");
    C->tau_in = iv_from_dec_str(b1);
    C->tau_out = iv_from_dec_str(b2);

    Iv *lams[3] = {&C->lam_6m, &C->lam_5p, &C->lam_5pp};
    int *ns[3] = {&C->n_6m, &C->n_5p, &C->n_5pp};
    EigMode *ms[3] = {C->m_6m, C->m_5p, C->m_5pp};
    Iv *cs[3] = {C->c_6m, C->c_5p, C->c_5pp};
    Iv (*as[3])[MAX_NRAD + 2] = {C->a_6m, C->a_5p, C->a_5pp};
    for (int r = 0; r < 3; r++) {
        if (fscanf(f, "%127s %d", b1, ns[r]) != 2) die("bad eig header");
        *lams[r] = iv_from_dec_str(b1);
        if (*ns[r] <= 0 || *ns[r] > MAX_MODES) die("bad eig mode count");
        for (int j = 0; j < *ns[r]; j++) {
            int kd, pos, m, sgn;
            if (fscanf(f, "%d %d %d %d %127s", &kd, &pos, &m, &sgn, b1) != 5) die("bad eig mode");
            check_eig_d5(r, kd, pos, m, sgn, C->M_ang);
            ms[r][j].kind = kd; ms[r][j].pos = pos; ms[r][j].m = m; ms[r][j].sgn = sgn;
            cs[r][j] = iv_from_dec_str(b1);
            compute_radial_coeffs(*lams[r], m, C->N_rad, as[r][j]);
        }
    }

    /* Q_4p (dim 4: 2d at pos 0(k=1), 2(k=2)): */
    if (fscanf(f, "%d", &C->n_Q4) != 1 || C->n_Q4 <= 0 || C->n_Q4 > MAX_MODES) die("bad Q4 count");
    for (int j = 0; j < C->n_Q4; j++) {
        int kd, pos, n, sgn;
        if (fscanf(f, "%d %d %d %d %127s", &kd, &pos, &n, &sgn, b1) != 5) die("bad Q4 mode");
        if (kd != 1 || (pos != 0 && pos != 2) || n < 0 || n > C->N_Q) die("D5 Q4 bounds failed");
        int k = pos / 2 + 1, r = (n + 2) % 5;
        if (!((r == k && sgn == -1) || (r == 5 - k && sgn == 1))) die("D5 congruence failed: Q_4p");
        C->m_Q4[j].kind = kd; C->m_Q4[j].pos = pos; C->m_Q4[j].n = n; C->m_Q4[j].sgn = sgn;
        C->c_Q4[j] = iv_from_dec_str(b1);
    }

    /* Q_5p (dim 5: 1d at pos 0, 2d at pos 1(k=1), 3(k=2)): */
    if (fscanf(f, "%d", &C->n_Q5) != 1 || C->n_Q5 <= 0 || C->n_Q5 > MAX_MODES) die("bad Q5 count");
    for (int j = 0; j < C->n_Q5; j++) {
        int kd, pos, n, sgn;
        if (fscanf(f, "%d %d %d %d %127s", &kd, &pos, &n, &sgn, b1) != 5) die("bad Q5 mode");
        if (n < 0 || n > C->N_Q) die("D5 Q5 degree failed");
        if (kd == 0) {
            if (!(pos == 0 && (n + 2) % 5 == 0 && sgn == 1)) die("D5 congruence failed: Q_5p.1d");
        } else if (kd == 1) {
            if (pos != 1 && pos != 3) die("D5 pos failed: Q_5p.2d");
            int k = (pos + 1) / 2, r = (n + 2) % 5;
            if (!((r == k && sgn == -1) || (r == 5 - k && sgn == 1))) die("D5 congruence failed: Q_5p.2d");
        } else die("invalid Q5 kind");
        C->m_Q5[j].kind = kd; C->m_Q5[j].pos = pos; C->m_Q5[j].n = n; C->m_Q5[j].sgn = sgn;
        C->c_Q5[j] = iv_from_dec_str(b1);
    }

    /* 7 tensor lists: W4p, W5p1, W5p2, C4m_5p, C4m_5pp, C5m_5p, C5m_5pp: */
    int da_max[7] = {4, 5, 5, 4, 4, 5, 5};
    int dj_max[7] = {6, 6, 6, 5, 5, 5, 5};
    for (int tid = 0; tid < 7; tid++) {
        if (fscanf(f, "%d", &C->n_t[tid]) != 1 || C->n_t[tid] <= 0 || C->n_t[tid] > MAX_TERMS) die("bad tensor count");
        for (int k = 0; k < C->n_t[tid]; k++) {
            int a, i, j;
            if (fscanf(f, "%d %d %d %127s %127s", &a, &i, &j, b1, b2) != 5) die("bad tensor term");
            if (a < 0 || a >= da_max[tid] || i < 0 || i >= 6 || j < 0 || j >= dj_max[tid]) die("tensor index OOB");
            C->t[tid][k].a = a; C->t[tid][k].i = i; C->t[tid][k].j = j;
            C->t[tid][k].w = iv_make(parse_i128(b1), parse_i128(b2));
        }
    }
    fclose(f);
}

/* ========================================================================= */
/* Phase B1 & B2: Jet3 Evaluators (r3 edge overlap AND gd diagonal overlap)  */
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

static void eval_gd_from_w_j3(Jet3 ju, Jet3 jv, const BringGeom *G,
                              Jet3 *zx, Jet3 *zy, Jet3 *gx, Jet3 *gy) {
    /* z = e^{i pi/5} w, g_d(z) = e^{i pi/5} * (r_diag - w)/(1 - r_diag * w) */
    Iv one = iv_from_int(1), rd = G->r_diag, omrd2 = iv_sub(one, iv_sqr(rd));
    *zx = j3_sub(j3_scale(ju, G->c_pi5), j3_scale(jv, G->s_pi5));
    *zy = j3_add(j3_scale(ju, G->s_pi5), j3_scale(jv, G->c_pi5));
    Jet3 omru = j3_add_c(j3_neg(j3_scale(ju, rd)), one);
    Jet3 rv = j3_scale(jv, rd);
    Jet3 invd = j3_inv(j3_add(j3_mul(omru, omru), j3_mul(rv, rv)));
    Jet3 rmu = j3_add_c(j3_neg(ju), rd);
    Jet3 wr = j3_mul(j3_add(j3_mul(rmu, omru), j3_mul(rv, jv)), invd);
    Jet3 wi = j3_mul(j3_neg(j3_scale(jv, omrd2)), invd);
    *gx = j3_sub(j3_scale(wr, G->c_pi5), j3_scale(wi, G->s_pi5));
    *gy = j3_add(j3_scale(wr, G->s_pi5), j3_scale(wi, G->c_pi5));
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

static void eval_jac4_j3(Jet3 jx, Jet3 jy, Iv r_par, Iv omr2_sq, Jet3 *jr_out, Jet3 *ji_out) {
    /* (1 - r_par^2)^2 / (1 - r_par * (x + i y))^4 */
    Iv one = iv_from_int(1);
    Jet3 ar = j3_add_c(j3_neg(j3_scale(jx, r_par)), one);
    Jet3 ai = j3_neg(j3_scale(jy, r_par));
    Jet3 b2r = j3_sub(j3_mul(ar, ar), j3_mul(ai, ai));
    Jet3 b2i = j3_scale(j3_mul(ar, ai), iv_from_int(2));
    Jet3 b4r = j3_sub(j3_mul(b2r, b2r), j3_mul(b2i, b2i));
    Jet3 b4i = j3_scale(j3_mul(b2r, b2i), iv_from_int(2));
    Jet3 invb = j3_scale(j3_inv(j3_add(j3_mul(b4r, b4r), j3_mul(b4i, b4i))), omr2_sq);
    *jr_out = j3_mul(b4r, invb);
    *ji_out = j3_neg(j3_mul(b4i, invb));
}

/* ========================================================================= */
/* Phase A: 4-Chart Quintic Hermite PoU                                      */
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
/* Phase C: Jet2 Evaluators for 17 Integrals + Ranges on T_{2,4,5}           */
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

static Jet2 re_prod3_j2(Jet2 ar, Jet2 ai, Jet2 br, Jet2 bi, Jet2 cr, Jet2 ci) {
    Jet2 p12r = j2_sub(j2_mul(ar, br), j2_mul(ai, bi));
    Jet2 p12i = j2_add(j2_mul(ar, bi), j2_mul(ai, br));
    return j2_sub(j2_mul(p12r, cr), j2_mul(p12i, ci));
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

static void eval_integrands_sv_j2(Jet2 sj, Jet2 vj, const Cert *C, const BringGeom *G,
                                  Jet2 ints[17], Jet2 *q4_rho2, Jet2 *q5_rho2, Jet2 *fphi_raw) {
    Iv one = iv_from_int(1), z0 = iv_from_int(0);
    Jet2 msj = j2_scale(sj, G->t_pi5);
    Jet2 q2j = j2_add_c(j2_mul(msj, msj), one);
    Iv rm2 = iv_sqr(G->rm);
    Jet2 rad = j2_sqrt(j2_add_c(j2_neg(j2_scale(q2j, rm2)), one));
    Jet2 xmax = j2_div(j2_add_c(j2_neg(rad), one), j2_scale(q2j, G->rm));
    Jet2 xj = j2_mul(vj, xmax), yj = j2_mul(msj, xj);
    Jet2 jac_dxdy = j2_scale(j2_mul(vj, j2_mul(xmax, xmax)), iv_mul_int(G->t_pi5, 240));

    Jet2 t2j = j2_add(j2_mul(xj, xj), j2_mul(yj, yj));
    Jet2 omr2 = j2_add_c(j2_neg(t2j), one);
    Jet2 omr2_sq = j2_mul(omr2, omr2);
    Jet2 rhoj = j2_scale_int(j2_inv(omr2_sq), 4);
    Jet2 inv_rho = j2_div_int(omr2_sq, 4);
    Jet2 jac_dA = j2_mul(jac_dxdy, rhoj);

    UPre2 up = pre_u2(t2j);
    int max_m = (C->M_ang > C->N_Q ? C->M_ang : C->N_Q) + 1;
    ZPre2 zp = pre_z2(xj, yj, max_m);

    Jet2 p6[6], dz6r[6], dz6i[6];
    eval_eig_val_dz_j2(6, C->n_6m, C->m_6m, C->c_6m, C->a_6m, &up, C->N_rad, xj, yj, &zp, p6, dz6r, dz6i);
    Jet2 p5[5], dz5r[5], dz5i[5];
    eval_eig_val_dz_j2(5, C->n_5p, C->m_5p, C->c_5p, C->a_5p, &up, C->N_rad, xj, yj, &zp, p5, dz5r, dz5i);
    Jet2 p5p[5], dz5pr[5], dz5pi[5];
    eval_eig_val_dz_j2(5, C->n_5pp, C->m_5pp, C->c_5pp, C->a_5pp, &up, C->N_rad, xj, yj, &zp, p5p, dz5pr, dz5pi);

    Jet2 q4r[4], q4i[4], q5r[5], q5i[5];
    eval_Q_j2(4, C->n_Q4, C->m_Q4, C->c_Q4, &zp, q4r, q4i);
    eval_Q_j2(5, C->n_Q5, C->m_Q5, C->c_Q5, &zp, q5r, q5i);

    /* mu^+ = conj(q^+)/rho; mu^- = -i mu^+ = (mu^+_i) - i(mu^+_r)! */
    Jet2 m4pr[4], m4pi[4], m4mr[4], m4mi[4];
    for (int a = 0; a < 4; a++) {
        m4pr[a] = j2_mul(q4r[a], inv_rho); m4pi[a] = j2_neg(j2_mul(q4i[a], inv_rho));
        m4mr[a] = m4pi[a];                 m4mi[a] = j2_neg(m4pr[a]);
    }
    Jet2 m5pr[5], m5pi[5], m5mr[5], m5mi[5];
    for (int a = 0; a < 5; a++) {
        m5pr[a] = j2_mul(q5r[a], inv_rho); m5pi[a] = j2_neg(j2_mul(q5i[a], inv_rho));
        m5mr[a] = m5pi[a];                 m5mi[a] = j2_neg(m5pr[a]);
    }

    Jet2 phi2 = j2_const(z0), dz6_2 = j2_const(z0);
    for (int k = 0; k < 6; k++) {
        phi2 = j2_add(phi2, j2_mul(p6[k], p6[k]));
        dz6_2 = j2_add(dz6_2, j2_add(j2_mul(dz6r[k], dz6r[k]), j2_mul(dz6i[k], dz6i[k])));
    }
    Jet2 u5_2 = j2_const(z0), dz5_2 = j2_const(z0), u5p_2 = j2_const(z0), dz5p_2 = j2_const(z0);
    for (int k = 0; k < 5; k++) {
        u5_2   = j2_add(u5_2,   j2_mul(p5[k], p5[k]));
        dz5_2  = j2_add(dz5_2,  j2_add(j2_mul(dz5r[k], dz5r[k]), j2_mul(dz5i[k], dz5i[k])));
        u5p_2  = j2_add(u5p_2,  j2_mul(p5p[k], p5p[k]));
        dz5p_2 = j2_add(dz5p_2, j2_add(j2_mul(dz5pr[k], dz5pr[k]), j2_mul(dz5pi[k], dz5pi[k])));
    }
    Jet2 q4s = j2_const(z0), q5s = j2_const(z0);
    for (int a = 0; a < 4; a++) q4s = j2_add(q4s, j2_add(j2_mul(q4r[a], q4r[a]), j2_mul(q4i[a], q4i[a])));
    for (int a = 0; a < 5; a++) q5s = j2_add(q5s, j2_add(j2_mul(q5r[a], q5r[a]), j2_mul(q5i[a], q5i[a])));
    *q4_rho2 = j2_mul(j2_mul(q4s, inv_rho), inv_rho);
    *q5_rho2 = j2_mul(j2_mul(q5s, inv_rho), inv_rho);
    *fphi_raw = phi2;

    /* 7 tensor contractions:
       0: W4p (m4p, dz6, dz6), 1: W5p1 (m5p, dz6, dz6), 2: W5p2 (m5p, dz6, dz6),
       3: C4m_5p (m4m, dz6, dz5), 4: C4m_5pp (m4m, dz6, dz5p),
       5: C5m_5p (m5m, dz6, dz5), 6: C5m_5pp (m5m, dz6, dz5p) */
    Jet2 tc[7];
    for (int tid = 0; tid < 7; tid++) {
        Jet2 acc = j2_const(z0);
        const Jet2 *mr = (tid == 0) ? m4pr : (tid <= 2) ? m5pr : (tid <= 4) ? m4mr : m5mr;
        const Jet2 *mi = (tid == 0) ? m4pi : (tid <= 2) ? m5pi : (tid <= 4) ? m4mi : m5mi;
        const Jet2 *cr = (tid <= 2) ? dz6r : (tid == 3 || tid == 5) ? dz5r : dz5pr;
        const Jet2 *ci = (tid <= 2) ? dz6i : (tid == 3 || tid == 5) ? dz5i : dz5pi;
        for (int k = 0; k < C->n_t[tid]; k++) {
            int a = C->t[tid][k].a, i = C->t[tid][k].i, j = C->t[tid][k].j;
            Jet2 trm = re_prod3_j2(mr[a], mi[a], dz6r[i], dz6i[i], cr[j], ci[j]);
            acc = j2_add(acc, j2_scale(trm, C->t[tid][k].w));
        }
        tc[tid] = j2_scale_int(acc, -8);
    }

    Jet2 grad6_euc = j2_scale_int(dz6_2, 4);
    ints[0]  = j2_mul(phi2, jac_dA);
    ints[1]  = j2_mul(grad6_euc, jac_dxdy);
    ints[2]  = j2_mul(u5_2, jac_dA);
    ints[3]  = j2_mul(j2_scale_int(dz5_2, 4), jac_dxdy);
    ints[4]  = j2_mul(u5p_2, jac_dA);
    ints[5]  = j2_mul(j2_scale_int(dz5p_2, 4), jac_dxdy);
    ints[6]  = j2_mul(j2_mul(q4s, inv_rho), jac_dxdy);
    ints[7]  = j2_mul(j2_mul(q5s, inv_rho), jac_dxdy);
    ints[8]  = j2_mul(tc[0], jac_dxdy);
    ints[9]  = j2_mul(tc[1], jac_dxdy);
    ints[10] = j2_mul(tc[2], jac_dxdy);
    ints[11] = j2_mul(j2_mul(*q4_rho2, grad6_euc), jac_dxdy); /* sum |mu4|^2 * sum |nabla_E phi|^2 dxdy */
    ints[12] = j2_mul(j2_mul(*q5_rho2, grad6_euc), jac_dxdy);
    ints[13] = j2_mul(tc[3], jac_dxdy);
    ints[14] = j2_mul(tc[4], jac_dxdy);
    ints[15] = j2_mul(tc[5], jac_dxdy);
    ints[16] = j2_mul(tc[6], jac_dxdy);
}

static void self_test_arithmetic(void) {
    Iv s2 = iv_sqrt(iv_from_int(2)), s2sq = iv_mul(s2, s2);
    if (s2sq.lo > (2 * SCALE) || s2sq.hi < (2 * SCALE)) die("sqrt(2) check failed");
    Iv t3 = iv_mul_int(iv_from_rat(1, 3), 3);
    if (t3.lo > SCALE || t3.hi < SCALE) die("1/3 check failed");
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <cert_txt> [N_pou] [N_ov_x] [N_ov_y] [N_quad]\n", argv[0]);
        return 1;
    }
    self_test_arithmetic();
    int N_pou  = (argc >= 3) ? atoi(argv[2]) : 80;
    int N_ov_x = (argc >= 4) ? atoi(argv[3]) : 130;
    int N_ov_y = (argc >= 5) ? atoi(argv[4]) : 150;
    int N_quad = (argc >= 6) ? atoi(argv[5]) : 36;

    static Cert C;
    static BringGeom G;
    if (argc >= 2 && strcmp(argv[1], "--dump-gens") == 0) { g_dump_gens = 1; build_bring_geom(&G); return 0; }
    build_bring_geom(&G);
    load_cert_txt(argv[1], &C);

    Iv one = iv_from_int(1);
    Iv rm = G.rm, rm2 = iv_sqr(rm), rd = G.r_diag, rd2 = iv_sqr(rd);

    /* ===================================================================== */
    /* PHASE A: 4-Chart Quintic Hermite PoU on T_{2,4,5}                     */
    /* ===================================================================== */
    /* 10 1-ring centers: 5 edge (m0..m4) + 5 vertex (md0..md4): */
    Iv mx[5], my[5], dx_c[5], dy_c[5];
    for (int k = 0; k < 5; k++) {
        mx[k] = iv_mul(rm, G.cs[k]); my[k] = iv_mul(rm, G.sn[k]);
        /* angle (2k+1)*pi/5 = pi/5 + 2k*pi/5: cos(a+b)=ca*cb-sa*sb, sin(a+b)=sa*cb+ca*sb */
        Iv ck = iv_sub(iv_mul(G.c_pi5, G.cs[k]), iv_mul(G.s_pi5, G.sn[k]));
        Iv sk = iv_add(iv_mul(G.s_pi5, G.cs[k]), iv_mul(G.c_pi5, G.sn[k]));
        dx_c[k] = iv_mul(rd, ck); dy_c[k] = iv_mul(rd, sk);
    }
    i128 max_tau0_hi = 0, min_tau_other_lo = 10 * SCALE;
    i128 max_g1 = 0, max_g2 = 0, max_g3 = 0, max_l1 = 0, max_l2 = 0, max_l3 = 0;

    for (int i = 0; i < N_pou; i++) {
        Iv sb = iv_make(iv_from_rat(i, N_pou).lo, iv_from_rat(i + 1, N_pou).hi);
        Iv ms = iv_mul(G.t_pi5, sb);
        Iv q2 = iv_add(one, iv_sqr(ms));
        Iv xmax = iv_div(iv_sub(one, iv_sqrt(iv_sub(one, iv_mul(rm2, q2)))), iv_mul(rm, q2));
        for (int j = 0; j < N_pou; j++) {
            Iv vb = iv_make(iv_from_rat(j, N_pou).lo, iv_from_rat(j + 1, N_pou).hi);
            Iv xb = iv_mul(vb, xmax), yb = iv_mul(ms, xb);
            Iv t2b = iv_add(iv_sqr(xb), iv_sqr(yb));
            if (t2b.hi > max_tau0_hi) max_tau0_hi = t2b.hi;

            /* Check all 7 non-active 1-ring centers: m2,m3,m4 and md1,md2,md3,md4: */
            Iv ox[7] = {mx[2], mx[3], mx[4], dx_c[1], dx_c[2], dx_c[3], dx_c[4]};
            Iv oy[7] = {my[2], my[3], my[4], dy_c[1], dy_c[2], dy_c[3], dy_c[4]};
            for (int k = 0; k < 7; k++) {
                Iv dx = iv_sub(xb, ox[k]), dy = iv_sub(yb, oy[k]);
                Iv dr = iv_sub(iv_sub(one, iv_mul(ox[k], xb)), iv_mul(oy[k], yb));
                Iv di = iv_sub(iv_mul(oy[k], xb), iv_mul(ox[k], yb));
                Iv tk = iv_div(iv_add(iv_sqr(dx), iv_sqr(dy)), iv_add(iv_sqr(dr), iv_sqr(di)));
                if (tk.lo < min_tau_other_lo) min_tau_other_lo = tk.lo;
            }
            Jet2 jx = j2_var_x(xb), jy = j2_var_y(yb);
            Jet2 t1j = tau_j2(jx, jy, mx[0], my[0]);
            Jet2 t2j = tau_j2(jx, jy, mx[1], my[1]);
            Jet2 t3j = tau_j2(jx, jy, dx_c[0], dy_c[0]);
            if (t1j.c00.lo >= C.tau_out.hi && t2j.c00.lo >= C.tau_out.hi && t3j.c00.lo >= C.tau_out.hi) continue;
            Jet2 p1 = psi_quintic_j2(t1j, C.tau_in, C.tau_out);
            Jet2 p2 = psi_quintic_j2(t2j, C.tau_in, C.tau_out);
            Jet2 p3 = psi_quintic_j2(t3j, C.tau_in, C.tau_out);
            Jet2 denom = j2_add_c(j2_add(j2_add(p1, p2), p3), one);
            Jet2 inv_d = j2_inv(denom);
            Jet2 chi1 = j2_mul(p1, inv_d), chi2 = j2_mul(p2, inv_d), chi3 = j2_mul(p3, inv_d);
            Iv omr2 = iv_sub(one, t2b);
            Iv sc1 = iv_div_int(omr2, 2), sc2 = iv_div_int(iv_sqr(omr2), 4);
            Iv g1 = iv_mul(sc1, iv_sqrt(iv_add(iv_sqr(iv_abs_max(chi1.c10)), iv_sqr(iv_abs_max(chi1.c01)))));
            Iv g2 = iv_mul(sc1, iv_sqrt(iv_add(iv_sqr(iv_abs_max(chi2.c10)), iv_sqr(iv_abs_max(chi2.c01)))));
            Iv g3 = iv_mul(sc1, iv_sqrt(iv_add(iv_sqr(iv_abs_max(chi3.c10)), iv_sqr(iv_abs_max(chi3.c01)))));
            Iv l1 = iv_mul(sc2, iv_abs_max(iv_mul_int(iv_add(chi1.c20, chi1.c02), 2)));
            Iv l2 = iv_mul(sc2, iv_abs_max(iv_mul_int(iv_add(chi2.c20, chi2.c02), 2)));
            Iv l3 = iv_mul(sc2, iv_abs_max(iv_mul_int(iv_add(chi3.c20, chi3.c02), 2)));
            if (g1.hi > max_g1) max_g1 = g1.hi;
            if (g2.hi > max_g2) max_g2 = g2.hi;
            if (g3.hi > max_g3) max_g3 = g3.hi;
            if (l1.hi > max_l1) max_l1 = l1.hi;
            if (l2.hi > max_l2) max_l2 = l2.hi;
            if (l3.hi > max_l3) max_l3 = l3.hi;
        }
    }

    /* ===================================================================== */
    /* PHASE B1 (Edge L_+, r3) & PHASE B2 (Diagonal L_{diag,+}, g_d)         */
    /* ===================================================================== */
    i128 dD1_sq = 0, dgD1_sq = 0, dD2_sq = 0, dgD2_sq = 0, dD3_sq = 0, dgD3_sq = 0;
    i128 dmu4_sq = 0, dmu5_sq = 0;
    int ov_edge_boxes = 0, ov_diag_boxes = 0;
    Iv rt = iv_sqrt(C.tau_out);

    for (int mode = 0; mode < 2; mode++) {
        /* mode 0: Edge half-lens L_+ (r3, antilinear on Q); mode 1: Diag half-lens L_{diag,+} (gd, holomorphic on Q) */
        Iv r_par = (mode == 0) ? rm : rd;
        Iv om_par_sq = iv_sqr(iv_sub(one, (mode == 0) ? rm2 : rd2));
        int nx = (mode == 0) ? N_ov_x : (N_ov_x / 2 + 10);
        int ny = (mode == 0) ? N_ov_y : ((N_ov_y * 3) / 4 + 5);
        int max_m_ov = (C.M_ang > C.N_Q) ? C.M_ang : C.N_Q;
        Iv x_lo_ex = iv_div(iv_sub(r_par, rt), iv_sub(one, iv_mul(r_par, rt)));
        Iv x_min = iv_make(x_lo_ex.lo, x_lo_ex.lo);
        Iv x_max = iv_make(rt.hi, rt.hi);
        Iv y_max = iv_sqrt(iv_sub(C.tau_out, iv_sqr(x_min)));
        y_max = iv_make(y_max.hi, y_max.hi);
        Iv dx_ov = iv_div_int(iv_sub(x_max, x_min), nx);
        Iv dy_ov = iv_div_int(y_max, ny);

        for (int i = 0; i < nx; i++) {
            Iv xl = iv_add(x_min, iv_mul_int(dx_ov, i)), xh = iv_add(x_min, iv_mul_int(dx_ov, i + 1));
            Iv xb = iv_make(xl.lo, xh.hi);
            Iv x0 = iv_make(xl.lo + ((xh.hi - xl.lo) >> 1), xl.lo + ((xh.hi - xl.lo) >> 1));
            Iv hx_b = iv_make(xh.hi - x0.lo, xh.hi - x0.lo);
            for (int j = 0; j < ny; j++) {
                Iv yl = iv_mul_int(dy_ov, j), yh = iv_mul_int(dy_ov, j + 1);
                Iv yb = iv_make(yl.lo, yh.hi);
                Iv y0 = iv_make(yl.lo + ((yh.hi - yl.lo) >> 1), yl.lo + ((yh.hi - yl.lo) >> 1));
                Iv hy_b = iv_make(yh.hi - y0.lo, yh.hi - y0.lo);

                Iv t0_b = iv_add(iv_sqr(xb), iv_sqr(yb));
                if (t0_b.lo > C.tau_out.hi) continue;
                Iv d1x = iv_sub(xb, r_par), d1r = iv_sub(one, iv_mul(r_par, xb)), d1i = iv_neg(iv_mul(r_par, yb));
                Iv t1_b = iv_div(iv_add(iv_sqr(d1x), iv_sqr(yb)), iv_add(iv_sqr(d1r), iv_sqr(d1i)));
                if (t1_b.lo > C.tau_out.hi) continue;
                if (mode == 0) ov_edge_boxes++; else ov_diag_boxes++;

                Jet3 ju0 = j3_var_x(x0), jv0 = j3_var_y(y0), jub = j3_var_x(xb), jvb = j3_var_y(yb);
                Jet3 jx0, jy0, rx0, ry0, jxb, jyb, rxb, ryb;
                if (mode == 0) {
                    jx0 = ju0; jy0 = jv0; jxb = jub; jyb = jvb;
                    eval_r3_j3(jx0, jy0, rm, &rx0, &ry0);
                    eval_r3_j3(jxb, jyb, rm, &rxb, &ryb);
                } else {
                    eval_gd_from_w_j3(ju0, jv0, &G, &jx0, &jy0, &rx0, &ry0);
                    eval_gd_from_w_j3(jub, jvb, &G, &jxb, &jyb, &rxb, &ryb);
                }

                /* Precompute shared radial UPre3 & angular ZPre3 tables once per box: */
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

                /* --- 3 Eigenmodes: 6- (d=6), 5+ (d=5), 5p+ (d=5) --- */
                for (int rid = 0; rid < 3; rid++) {
                    int d = (rid == 0) ? 6 : 5;
                    int nm = (rid == 0) ? C.n_6m : (rid == 1 ? C.n_5p : C.n_5pp);
                    const EigMode *ms = (rid == 0) ? C.m_6m : (rid == 1 ? C.m_5p : C.m_5pp);
                    const Iv *cs = (rid == 0) ? C.c_6m : (rid == 1 ? C.c_5p : C.c_5pp);
                    const Iv (*aa)[MAX_NRAD + 2] = (rid == 0) ? C.a_6m : (rid == 1 ? C.a_5p : C.a_5pp);
                    Jet3 p0[6], pr0[6], pb[6], prb[6];
                    eval_eig_j3(&up0,  &zp0,  d, nm, ms, cs, aa, C.N_rad, p0);
                    eval_eig_j3(&upr0, &zpr0, d, nm, ms, cs, aa, C.N_rad, pr0);
                    eval_eig_j3(&upb,  &zpb,  d, nm, ms, cs, aa, C.N_rad, pb);
                    eval_eig_j3(&uprb, &zprb, d, nm, ms, cs, aa, C.N_rad, prb);
                    Iv vsq = iv_from_int(0), gsq = iv_from_int(0);
                    for (int r = 0; r < d; r++) {
                        Jet3 dm = j3_neg(p0[r]), db = j3_neg(pb[r]);
                        for (int c = 0; c < d; c++) {
                            Iv mrc = (rid == 0) ? (mode == 0 ? G.R3_6m[r][c] : G.Gd_6m[r][c])
                                   : (rid == 1) ? (mode == 0 ? G.R3_5p[r][c] : G.Gd_5p[r][c])
                                                : (mode == 0 ? G.R3_5pp[r][c] : G.Gd_5pp[r][c]);
                            dm = j3_add(dm, j3_scale(pr0[c], mrc));
                            db = j3_add(db, j3_scale(prb[c], mrc));
                        }
                        Iv v, fx, fy;
                        j3_enclose_val_grad(dm, db, hx_b, hy_b, &v, &fx, &fy);
                        vsq = iv_add(vsq, iv_sqr(iv_abs_max(v)));
                        gsq = iv_add(gsq, iv_mul(gfac_sq, iv_add(iv_sqr(iv_abs_max(fx)), iv_sqr(iv_abs_max(fy)))));
                    }
                    if (rid == 0) { if (vsq.hi > dD1_sq) dD1_sq = vsq.hi; if (gsq.hi > dgD1_sq) dgD1_sq = gsq.hi; }
                    else if (rid == 1) { if (vsq.hi > dD2_sq) dD2_sq = vsq.hi; if (gsq.hi > dgD2_sq) dgD2_sq = gsq.hi; }
                    else { if (vsq.hi > dD3_sq) dD3_sq = vsq.hi; if (gsq.hi > dgD3_sq) dgD3_sq = gsq.hi; }
                }

                /* --- 2 Holomorphic Quadratic Differentials: Q_4+ (d=4), Q_5+ (d=5) --- */
                Jet3 jr0, ji0, jrb, jib;
                eval_jac4_j3(ju0, jv0, r_par, om_par_sq, &jr0, &ji0);
                eval_jac4_j3(jub, jvb, r_par, om_par_sq, &jrb, &jib);
                for (int qid = 0; qid < 2; qid++) {
                    int d = (qid == 0) ? 4 : 5;
                    int nm = (qid == 0) ? C.n_Q4 : C.n_Q5;
                    const QMode *ms = (qid == 0) ? C.m_Q4 : C.m_Q5;
                    const Iv *cs = (qid == 0) ? C.c_Q4 : C.c_Q5;
                    Jet3 q0r[5], q0i[5], qrr0[5], qri0[5], qbr[5], qbi[5], qrrb[5], qrib[5];
                    eval_Q_j3(&zp0,  d, nm, ms, cs, q0r,  q0i);
                    eval_Q_j3(&zpr0, d, nm, ms, cs, qrr0, qri0);
                    eval_Q_j3(&zpb,  d, nm, ms, cs, qbr,  qbi);
                    eval_Q_j3(&zprb, d, nm, ms, cs, qrrb, qrib);
                    Iv ssq = iv_from_int(0);
                    for (int r = 0; r < d; r++) {
                        Jet3 pmr, pmi, pbr, pbi;
                        if (mode == 0) {
                            /* Antilinear r3: conj(q(r3(z))) * jac */
                            pmr = j3_add(j3_mul(qrr0[r], jr0), j3_mul(qri0[r], ji0));
                            pmi = j3_sub(j3_mul(qrr0[r], ji0), j3_mul(qri0[r], jr0));
                            pbr = j3_add(j3_mul(qrrb[r], jrb), j3_mul(qrib[r], jib));
                            pbi = j3_sub(j3_mul(qrrb[r], jib), j3_mul(qrib[r], jrb));
                        } else {
                            /* Holomorphic gd: q(gd(z)) * jac */
                            pmr = j3_sub(j3_mul(qrr0[r], jr0), j3_mul(qri0[r], ji0));
                            pmi = j3_add(j3_mul(qrr0[r], ji0), j3_mul(qri0[r], jr0));
                            pbr = j3_sub(j3_mul(qrrb[r], jrb), j3_mul(qrib[r], jib));
                            pbi = j3_add(j3_mul(qrrb[r], jib), j3_mul(qrib[r], jrb));
                        }
                        for (int c = 0; c < d; c++) {
                            Iv mrc = (qid == 0) ? (mode == 0 ? G.R3_4p[r][c] : G.Gd_4p[r][c])
                                                : (mode == 0 ? G.R3_5p[r][c] : G.Gd_5p[r][c]);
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
                    if (qid == 0) { if (musq.hi > dmu4_sq) dmu4_sq = musq.hi; }
                    else          { if (musq.hi > dmu5_sq) dmu5_sq = musq.hi; }
                }
            }
        }
    }

    /* ===================================================================== */
    /* PHASE C: 2D Midpoint Quadrature over T_{2,4,5} (N_quad x N_quad Jet2) */
    /* ===================================================================== */
    Iv totals[17];
    for (int k = 0; k < 17; k++) totals[k] = iv_from_int(0);
    i128 q4_rho2_hi = 0, q5_rho2_hi = 0;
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
            Jet2 im[17], ib[17], q4m, q4b, q5m, q5b, fpm, fpb;
            eval_integrands_sv_j2(j2_var_x(s0), j2_var_y(v0), &C, &G, im, &q4m, &q5m, &fpm);
            eval_integrands_sv_j2(j2_var_x(sb), j2_var_y(vb), &C, &G, ib, &q4b, &q5b, &fpb);
            for (int k = 0; k < 17; k++) {
                Iv val = iv_add(im[k].c00, iv_add(iv_add(iv_mul(err_s, ib[k].c20), iv_mul(err_v, ib[k].c02)),
                                   iv_mul(ib[k].c11, err_uv)));
                totals[k] = iv_add(totals[k], iv_mul(area_box, val));
            }
            Iv e4 = iv_add(iv_add(iv_add(q4m.c00, iv_mul(q4m.c10, Uq)), iv_mul(q4m.c01, Vq)),
                           iv_add(iv_add(iv_mul(q4b.c20, Uq2), iv_mul(q4b.c11, UVq)), iv_mul(q4b.c02, Vq2)));
            Iv e5 = iv_add(iv_add(iv_add(q5m.c00, iv_mul(q5m.c10, Uq)), iv_mul(q5m.c01, Vq)),
                           iv_add(iv_add(iv_mul(q5b.c20, Uq2), iv_mul(q5b.c11, UVq)), iv_mul(q5b.c02, Vq2)));
            Iv ef = iv_add(iv_add(iv_add(fpm.c00, iv_mul(fpm.c10, Uq)), iv_mul(fpm.c01, Vq)),
                           iv_add(iv_add(iv_mul(fpb.c20, Uq2), iv_mul(fpb.c11, UVq)), iv_mul(fpb.c02, Vq2)));
            if (e4.hi > q4_rho2_hi) q4_rho2_hi = e4.hi;
            if (e5.hi > q5_rho2_hi) q5_rho2_hi = e5.hi;
            if (ef.lo < fphi_lo) fphi_lo = ef.lo;
            if (ef.hi > fphi_hi) fphi_hi = ef.hi;
        }
    }

    printf("{\n");
    printf("  \"shift\": %d,\n", SHIFT);
    printf("  \"ov_edge_boxes\": %d,\n", ov_edge_boxes);
    printf("  \"ov_diag_boxes\": %d,\n", ov_diag_boxes);
    print_iv_json("phi", G.phi, 1);
    print_iv_json("max_tau0", iv_make(0, max_tau0_hi), 1);
    print_iv_json("min_tau_other", iv_make(min_tau_other_lo, 10 * SCALE), 1);
    print_iv_json("grad_chi_sum", iv_make(0, max_g1 + max_g2 + max_g3), 1);
    print_iv_json("lap_chi_sum", iv_make(0, max_l1 + max_l2 + max_l3), 1);
    print_iv_json("dD1", iv_sqrt(iv_make(0, dD1_sq)), 1);
    print_iv_json("dgD1", iv_sqrt(iv_make(0, dgD1_sq)), 1);
    print_iv_json("dD2", iv_sqrt(iv_make(0, dD2_sq)), 1);
    print_iv_json("dgD2", iv_sqrt(iv_make(0, dgD2_sq)), 1);
    print_iv_json("dD3", iv_sqrt(iv_make(0, dD3_sq)), 1);
    print_iv_json("dgD3", iv_sqrt(iv_make(0, dgD3_sq)), 1);
    print_iv_json("dmu4_ov", iv_sqrt(iv_make(0, dmu4_sq)), 1);
    print_iv_json("dmu5_ov", iv_sqrt(iv_make(0, dmu5_sq)), 1);
    for (int k = 0; k < 17; k++) {
        char kname[16]; snprintf(kname, sizeof(kname), "tot_%d", k);
        print_iv_json(kname, totals[k], 1);
    }
    print_iv_json("Q4_rho2_max", iv_make(0, q4_rho2_hi), 1);
    print_iv_json("Q5_rho2_max", iv_make(0, q5_rho2_hi), 1);
    print_iv_json("Fphi_raw_range", iv_make(fphi_lo, fphi_hi), 0);
    printf("}\n");
    return 0;
}
