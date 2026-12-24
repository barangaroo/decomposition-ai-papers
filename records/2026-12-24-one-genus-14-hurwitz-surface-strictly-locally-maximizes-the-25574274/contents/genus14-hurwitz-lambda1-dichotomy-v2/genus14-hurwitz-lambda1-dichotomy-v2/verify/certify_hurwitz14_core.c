/*
 * Pure-Integer Fixed-Point Interval Certifier for the First Hurwitz Triplet
 * Dichotomy at Genus 14 (78-Dimensional Teichmuller Space T_14):
 *   - X_14^(1) (eta = 7 mod 13, Isom = PGL_2(F_13)): strict local maximum
 *   - X_14^(3) (eta = 10 mod 13, Isom = PSL_2(F_13) x C_2): strict saddle point
 *
 * Pure-integer __int128 fixed-point arithmetic only (Scale S = 2^56, 256-bit
 * exact mul/div/isqrt; zero floating-point types, no math library / -lm).
 * Every arithmetic operation is strictly outward-rounded with overflow guards.
 *
 * Compile:
 *   clang -O3 -std=c99 -Wall -Wextra -Werror -pthread certify_hurwitz14_core.c -o certify_hurwitz14_core
 *
 * Usage:
 *   ./certify_hurwitz14_core <input_txt> [N_pou] [N_ov_x] [N_ov_y] [N_quad]
 *   ./certify_hurwitz14_core --self-test     (only the self-test of the per-cell quadrature rule)
 */

#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NUM_THREADS 16

typedef __int128 i128;
typedef unsigned __int128 u128;

#define SHIFT 56
#define SCALE ((i128)1 << SHIFT)
#define MAX_SAFE_I128 ((i128)1 << 118)

#define MAX_D 14
#define MAX_M 30
#define MAX_NRAD 26
#define MAX_X1_EIG 8
#define MAX_X1_QD 6
#define MAX_X1_RES 13
#define MAX_X3_EIG 2
#define MAX_X3_QD 3
#define MAX_X3_PDE 7

typedef struct { i128 lo, hi; } Iv;

static void die(const char *msg) {
    fprintf(stderr, "FATAL ERROR: %s\n", msg);
    exit(99);
}

static void check_range(i128 x) {
    if (x > MAX_SAFE_I128 || x < -MAX_SAFE_I128) die("i128 fixed-point overflow");
}

static void check_iv(Iv a) {
    if (a.lo > a.hi) die("inverted interval lo > hi");
    check_range(a.lo);
    check_range(a.hi);
}

static Iv iv_make(i128 lo, i128 hi) { Iv r = {lo, hi}; check_iv(r); return r; }
static Iv iv_from_int(int64_t n) { i128 v = (i128)n << SHIFT; return iv_make(v, v); }
static Iv iv_add(Iv a, Iv b) { return iv_make(a.lo + b.lo, a.hi + b.hi); }
static Iv iv_sub(Iv a, Iv b) { return iv_make(a.lo - b.hi, a.hi - b.lo); }
static Iv iv_neg(Iv a) { return iv_make(-a.hi, -a.lo); }
static Iv iv_hull(Iv a, Iv b) {
    return iv_make(a.lo < b.lo ? a.lo : b.lo, a.hi > b.hi ? a.hi : b.hi);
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

static Iv read_iv_pair(FILE *fp) {
    char s1[96], s2[96];
    if (fscanf(fp, "%95s %95s", s1, s2) != 2) die("unexpected EOF reading Iv pair");
    return iv_make(parse_i128(s1), parse_i128(s2));
}

static int read_int(FILE *fp) {
    int v;
    if (fscanf(fp, "%d", &v) != 1) die("unexpected EOF reading int");
    return v;
}

static void expect_tag(FILE *fp, const char *expected) {
    char buf[96];
    if (fscanf(fp, "%95s", buf) != 1 || strcmp(buf, expected) != 0) {
        fprintf(stderr, "Expected tag '%s', got '%s'\n", expected, buf);
        die("input format tag mismatch");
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

static void print_iv_arr_json(const char *key, const Iv *arr, int n, int comma) {
    printf("  \"%s\": [\n", key);
    for (int i = 0; i < n; i++) {
        printf("    [\""); print_i128(arr[i].lo); printf("\", \""); print_i128(arr[i].hi);
        printf("\"]%s\n", (i + 1 < n) ? "," : "");
    }
    printf("  ]%s\n", comma ? "," : "");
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
static Jet3 j3_scale_int(Jet3 a, int64_t n) {
    Jet3 r = {iv_mul_int(a.c00, n), iv_mul_int(a.c10, n), iv_mul_int(a.c01, n),
              iv_mul_int(a.c20, n), iv_mul_int(a.c11, n), iv_mul_int(a.c02, n),
              iv_mul_int(a.c30, n), iv_mul_int(a.c21, n), iv_mul_int(a.c12, n), iv_mul_int(a.c03, n)}; return r;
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
/* Exact (2,3,7) Triangle Geometry (derived from eta^3 + eta^2 - 2eta - 1=0) */
/* ========================================================================= */

typedef struct {
    Iv eta, c_pi7, s_pi7, t_pi7, rm, omr2_sq;
    Iv cs7[7], sn7[7];
    Iv inv_52pi;
} TriGeom;

static Iv eval_eta_poly(Iv x) {
    Iv x2 = iv_sqr(x), x3 = iv_mul(x2, x);
    return iv_sub(iv_sub(iv_add(x3, x2), iv_mul_int(x, 2)), iv_from_int(1));
}

static void init_geom(TriGeom *G, Iv inv_52pi) {
    /* Bisect root eta = 2 cos(2pi/7) in [1.24, 1.25] to 2^-56 precision: */
    i128 lo = (SCALE * 124) / 100, hi = (SCALE * 125) / 100;
    while (hi - lo > 1) {
        i128 mid = lo + ((hi - lo) >> 1);
        Iv vm = eval_eta_poly(iv_make(mid, mid));
        if (vm.hi < 0) lo = mid;
        else if (vm.lo > 0) hi = mid;
        else break;
    }
    if (eval_eta_poly(iv_make(lo, lo)).hi >= 0) die("eta lower sign fail");
    if (eval_eta_poly(iv_make(hi, hi)).lo <= 0) die("eta upper sign fail");
    G->eta = iv_make(lo, hi);

    /* Exact cos(pi/7) = sqrt((2 + eta)/4), sin(pi/7) = sqrt((2 - eta)/4) */
    Iv two = iv_from_int(2), one = iv_from_int(1);
    G->c_pi7 = iv_sqrt(iv_div_int(iv_add(two, G->eta), 4));
    G->s_pi7 = iv_sqrt(iv_div_int(iv_sub(two, G->eta), 4));
    G->t_pi7 = iv_div(G->s_pi7, G->c_pi7);

    /* cos(2k pi/7), sin(2k pi/7) for k=0..6: */
    Iv c1 = iv_div_int(G->eta, 2);
    Iv s1 = iv_sqrt(iv_sub(one, iv_sqr(c1)));
    G->cs7[0] = one; G->sn7[0] = iv_from_int(0);
    G->cs7[1] = c1;  G->sn7[1] = s1;
    for (int k = 2; k < 7; k++) {
        G->cs7[k] = iv_sub(iv_mul(G->cs7[k - 1], c1), iv_mul(G->sn7[k - 1], s1));
        G->sn7[k] = iv_add(iv_mul(G->sn7[k - 1], c1), iv_mul(G->cs7[k - 1], s1));
    }

    /* cosh(a) = cos(pi/3)/sin(pi/7) = 1/(2 sin(pi/7)), rm = tanh(a) = sqrt(1 - 1/cosh^2(a)) = sqrt(1 - 4 sin^2(pi/7)) = sqrt(eta - 1)! */
    /* Wait: 4 sin^2(pi/7) = 2 - eta => 1 - 4 sin^2(pi/7) = eta - 1! EXACT!! */
    G->rm = iv_sqrt(iv_sub(G->eta, one));
    G->omr2_sq = iv_sqr(iv_sub(one, iv_sqr(G->rm)));
    G->inv_52pi = inv_52pi;
}

/* ========================================================================= */
/* Data Structures for Generic Eigenfunctions, QDs, PDEs, and CG Tensors     */
/* ========================================================================= */

typedef struct {
    int d, M_ang, N_rad;
    Iv lam;
    Iv M3[MAX_D][MAX_D];
    Iv a_rad[MAX_M + 1][MAX_NRAD + 1];
    Iv cr[MAX_M + 1][MAX_D];
    Iv ci[MAX_M + 1][MAX_D];
    int active_n[MAX_M + 1];
} EigFunc;

typedef struct {
    int d, N_Q;
    Iv M3[MAX_D][MAX_D];
    Iv ar[MAX_M + 1][MAX_D];
    Iv ai[MAX_M + 1][MAX_D];
    int active_n[MAX_M + 1];
} QDFunc;

typedef struct {
    int d, M_pde, N_pde;
    Iv M3[MAX_D][MAX_D];
    Iv cr[MAX_M + 1][MAX_NRAD + 1][MAX_D];
    Iv ci[MAX_M + 1][MAX_NRAD + 1][MAX_D];
    /* Precomputed exact polynomial L_Psi = (Delta_0 - lam1) Psi_0: degree N_pde + 1 in u=r^2 */
    Iv lr[MAX_M + 1][MAX_NRAD + 2][MAX_D];
    Iv li[MAX_M + 1][MAX_NRAD + 2][MAX_D];
    int active_n[MAX_M + 1];
} PdeFunc;

typedef struct {
    int d1, d2, d3;
    int nnz;
    int *a_idx, *i_idx, *j_idx;
    Iv *val;
} SparseTensor3;

typedef struct {
    int x1_n_eig, x1_n_qd, x1_n_res;
    EigFunc x1_eigs[MAX_X1_EIG];
    QDFunc  x1_qds[MAX_X1_QD];
    SparseTensor3 x1_W[4];       /* 1st-order tensors for q1_irreps[0..3] */
    int x1_res_qidx[MAX_X1_RES]; /* 4 or 5 (index in x1_qds) */
    int x1_res_eidx[MAX_X1_RES]; /* 1..7 (index in x1_eigs) */
    SparseTensor3 x1_C[MAX_X1_RES];

    int x3_n_eig, x3_n_qd, x3_n_pde;
    EigFunc x3_eigs[MAX_X3_EIG];
    QDFunc  x3_qds[MAX_X3_QD];
    SparseTensor3 x3_W[2];       /* 1st-order isomorphism tensors for 13+, 14_1+ */
    SparseTensor3 x3_C[MAX_X3_PDE]; /* 7 multiplicity-free CG tensors for 12_3+ x 7_a- -> e- */
    PdeFunc x3_pdes[MAX_X3_PDE];
} CertBundle;

static void assert_involution_mat(int d, const Iv M[MAX_D][MAX_D], const char *msg) {
    Iv z0 = iv_from_int(0);
    for (int i = 0; i < d; i++) {
        for (int j = 0; j < d; j++) {
            Iv acc = z0;
            for (int k = 0; k < d; k++) acc = iv_add(acc, iv_mul(M[i][k], M[k][j]));
            i128 tgt = (i == j) ? SCALE : 0;
            if (acc.lo > tgt || acc.hi < tgt) die(msg);
        }
    }
}

static void read_mat(FILE *fp, int d, Iv M[MAX_D][MAX_D]) {
    for (int i = 0; i < d; i++)
        for (int j = 0; j < d; j++)
            M[i][j] = read_iv_pair(fp);
    assert_involution_mat(d, M, "M3 involution check failed");
}

static void build_rad_recurrence(EigFunc *E) {
    Iv one = iv_from_int(1), z0 = iv_from_int(0);
    for (int n = 0; n <= E->M_ang; n++) {
        E->a_rad[n][0] = one;
        for (int m = 0; m < E->N_rad; m++) {
            int64_t den = (int64_t)(m + 1) * (n + m + 1);
            Iv t1 = iv_mul(iv_sub(iv_from_int(2 * (int64_t)m * (n + m)), E->lam), E->a_rad[n][m]);
            Iv prev = (m >= 1) ? iv_mul_int(E->a_rad[n][m - 1], (int64_t)(m - 1) * (n + m - 1)) : z0;
            E->a_rad[n][m + 1] = iv_div_int(iv_sub(t1, prev), den);
        }
    }
}

static void read_eig(FILE *fp, EigFunc *E) {
    expect_tag(fp, "EIG");
    E->d = read_int(fp);
    E->M_ang = read_int(fp);
    E->N_rad = read_int(fp);
    if (E->d > MAX_D || E->M_ang > MAX_M || E->N_rad > MAX_NRAD) die("EigFunc bounds exceeded");
    E->lam = read_iv_pair(fp);
    read_mat(fp, E->d, E->M3);
    Iv z0 = iv_from_int(0);
    for (int n = 0; n <= E->M_ang; n++) {
        E->active_n[n] = 0;
        for (int k = 0; k < E->d; k++) { E->cr[n][k] = z0; E->ci[n][k] = z0; }
    }
    int n_modes = read_int(fp);
    for (int j = 0; j < n_modes; j++) {
        int n = read_int(fp);
        if (n < 0 || n > E->M_ang) die("invalid mode n in EIG");
        E->active_n[n] = 1;
        for (int k = 0; k < E->d; k++) E->cr[n][k] = read_iv_pair(fp);
        for (int k = 0; k < E->d; k++) E->ci[n][k] = read_iv_pair(fp);
    }
    build_rad_recurrence(E);
}

static void read_qd(FILE *fp, QDFunc *Q) {
    expect_tag(fp, "QD");
    Q->d = read_int(fp);
    Q->N_Q = read_int(fp);
    if (Q->d > MAX_D || Q->N_Q > MAX_M) die("QDFunc bounds exceeded");
    read_mat(fp, Q->d, Q->M3);
    Iv z0 = iv_from_int(0);
    for (int n = 0; n <= Q->N_Q; n++) {
        Q->active_n[n] = 0;
        for (int k = 0; k < Q->d; k++) { Q->ar[n][k] = z0; Q->ai[n][k] = z0; }
    }
    int n_modes = read_int(fp);
    for (int j = 0; j < n_modes; j++) {
        int n = read_int(fp);
        if (n < 0 || n > Q->N_Q) die("invalid mode n in QD");
        Q->active_n[n] = 1;
        for (int k = 0; k < Q->d; k++) Q->ar[n][k] = read_iv_pair(fp);
        for (int k = 0; k < Q->d; k++) Q->ai[n][k] = read_iv_pair(fp);
    }
}

static void read_pde(FILE *fp, PdeFunc *P, Iv lam1) {
    expect_tag(fp, "PDE");
    P->d = read_int(fp);
    P->M_pde = read_int(fp);
    P->N_pde = read_int(fp);
    if (P->d > MAX_D || P->M_pde > MAX_M || P->N_pde > MAX_NRAD) die("PdeFunc bounds exceeded");
    read_mat(fp, P->d, P->M3);
    Iv z0 = iv_from_int(0);
    for (int n = 0; n <= P->M_pde; n++) {
        P->active_n[n] = 0;
        for (int k = 0; k <= P->N_pde; k++)
            for (int c = 0; c < P->d; c++) { P->cr[n][k][c] = z0; P->ci[n][k][c] = z0; }
    }
    int n_terms = read_int(fp);
    for (int t = 0; t < n_terms; t++) {
        int n = read_int(fp), k = read_int(fp);
        if (n < 0 || n > P->M_pde || k < 0 || k > P->N_pde) die("invalid (n,k) in PDE");
        P->active_n[n] = 1;
        for (int c = 0; c < P->d; c++) P->cr[n][k][c] = read_iv_pair(fp);
        for (int c = 0; c < P->d; c++) P->ci[n][k][c] = read_iv_pair(fp);
    }
    /* Precompute exact polynomial L_Psi = (Delta_0 - lam1) Psi_0:
     * L[n][m] = -(m+1)(n+m+1) c[n][m+1] + (2 m(n+m) - lam1) c[n][m] - (m-1)(n+m-1) c[n][m-1] */
    for (int n = 0; n <= P->M_pde; n++) {
        for (int m = 0; m <= P->N_pde + 1; m++) {
            Iv cm_coeff = iv_sub(iv_from_int(2 * (int64_t)m * (n + m)), lam1);
            int64_t c_next = (int64_t)(m + 1) * (n + m + 1);
            int64_t c_prev = (m >= 1) ? (int64_t)(m - 1) * (n + m - 1) : 0;
            for (int c = 0; c < P->d; c++) {
                Iv r = z0, im = z0;
                if (m <= P->N_pde) {
                    r = iv_add(r, iv_mul(cm_coeff, P->cr[n][m][c]));
                    im = iv_add(im, iv_mul(cm_coeff, P->ci[n][m][c]));
                }
                if (m + 1 <= P->N_pde) {
                    r = iv_sub(r, iv_mul_int(P->cr[n][m + 1][c], c_next));
                    im = iv_sub(im, iv_mul_int(P->ci[n][m + 1][c], c_next));
                }
                if (m >= 1 && m - 1 <= P->N_pde) {
                    r = iv_sub(r, iv_mul_int(P->cr[n][m - 1][c], c_prev));
                    im = iv_sub(im, iv_mul_int(P->ci[n][m - 1][c], c_prev));
                }
                P->lr[n][m][c] = r;
                P->li[n][m][c] = im;
            }
        }
    }
}

static void read_tensor3(FILE *fp, SparseTensor3 *T) {
    expect_tag(fp, "TENSOR3");
    T->d1 = read_int(fp); T->d2 = read_int(fp); T->d3 = read_int(fp);
    T->nnz = read_int(fp);
    T->a_idx = (int *)malloc((size_t)T->nnz * sizeof(int));
    T->i_idx = (int *)malloc((size_t)T->nnz * sizeof(int));
    T->j_idx = (int *)malloc((size_t)T->nnz * sizeof(int));
    T->val   = (Iv *)malloc((size_t)T->nnz * sizeof(Iv));
    if (!T->a_idx || !T->i_idx || !T->j_idx || !T->val) die("OOM allocating SparseTensor3");
    for (int k = 0; k < T->nnz; k++) {
        T->a_idx[k] = read_int(fp);
        T->i_idx[k] = read_int(fp);
        T->j_idx[k] = read_int(fp);
        T->val[k]   = read_iv_pair(fp);
    }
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
/* Phase B: Jet3 Half-Lens L_+ Overlap Mismatch Evaluator                    */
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
    z.dx = jx; z.dx.c00 = iv_from_int(0); z.dy = jy; z.dy.c00 = iv_from_int(0);
    z.dz2_r = j3_sub(j3_mul(z.dx, z.dx), j3_mul(z.dy, z.dy));
    z.dz2_i = j3_scale_int(j3_mul(z.dx, z.dy), 2);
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

static void eval_jac4_j3(Jet3 jx, Jet3 jy, Iv rm, Iv omr2_sq, Jet3 *jr_out, Jet3 *ji_out) {
    Iv one = iv_from_int(1);
    Jet3 ar = j3_add_c(j3_neg(j3_scale(jx, rm)), one);
    Jet3 ai = j3_neg(j3_scale(jy, rm));
    Jet3 b2r = j3_sub(j3_mul(ar, ar), j3_mul(ai, ai));
    Jet3 b2i = j3_scale_int(j3_mul(ar, ai), 2);
    Jet3 b4r = j3_sub(j3_mul(b2r, b2r), j3_mul(b2i, b2i));
    Jet3 b4i = j3_scale_int(j3_mul(b2r, b2i), 2);
    Jet3 invb = j3_scale(j3_inv(j3_add(j3_mul(b4r, b4r), j3_mul(b4i, b4i))), omr2_sq);
    *jr_out = j3_mul(b4r, invb);
    *ji_out = j3_neg(j3_mul(b4i, invb));
}

static void eval_eig_j3(const EigFunc *E, const UPre3 *up, const ZPre3 *zp, Jet3 out[MAX_D]) {
    Iv z0 = iv_from_int(0);
    for (int k = 0; k < E->d; k++) out[k] = j3_const(z0);
    for (int n = 0; n <= E->M_ang; n++) {
        if (!E->active_n[n]) continue;
        Jet3 R = eval_rad3(E->a_rad[n], up, E->N_rad);
        if (n == 0) {
            for (int k = 0; k < E->d; k++) {
                Iv cr = E->cr[0][k];
                if (cr.lo || cr.hi) out[k] = j3_add(out[k], j3_scale(R, cr));
            }
        } else {
            Jet3 zr, zi; eval_zpow3(zp, n, &zr, &zi);
            Jet3 Rr2 = j3_scale_int(j3_mul(R, zr), 2);
            Jet3 Ri2 = j3_scale_int(j3_mul(R, zi), 2);
            for (int k = 0; k < E->d; k++) {
                Iv cr = E->cr[n][k], ci = E->ci[n][k];
                if (cr.lo || cr.hi) out[k] = j3_add(out[k], j3_scale(Rr2, cr));
                if (ci.lo || ci.hi) out[k] = j3_sub(out[k], j3_scale(Ri2, ci));
            }
        }
    }
}

static void eval_qd_j3(const QDFunc *Q, const ZPre3 *zp, Jet3 qr[MAX_D], Jet3 qi[MAX_D]) {
    Iv z0 = iv_from_int(0);
    for (int k = 0; k < Q->d; k++) { qr[k] = j3_const(z0); qi[k] = j3_const(z0); }
    for (int n = 0; n <= Q->N_Q; n++) {
        if (!Q->active_n[n]) continue;
        Jet3 zr, zi; eval_zpow3(zp, n, &zr, &zi);
        for (int k = 0; k < Q->d; k++) {
            Iv ar = Q->ar[n][k], ai = Q->ai[n][k];
            if (ar.lo || ar.hi) {
                qr[k] = j3_add(qr[k], j3_scale(zr, ar));
                qi[k] = j3_add(qi[k], j3_scale(zi, ar));
            }
            if (ai.lo || ai.hi) {
                qr[k] = j3_sub(qr[k], j3_scale(zi, ai));
                qi[k] = j3_add(qi[k], j3_scale(zr, ai));
            }
        }
    }
}

/* Precomputed Horner-Taylor basis for fast zero-j3_mul evaluation of all 7 PDE channels!
 * For u = u0 + du, R(u) = r0 + r1 du + r2 du^2 + r3 du^3 (computed via 4-line scalar Horner),
 * so R(u) * (2 Re z^n) = r0*Br[n][0] + r1*Br[n][1] + r2*Br[n][2] + r3*Br[n][3],
 * where Br[n][j] = du^j * (2 Re z^n) is precomputed ONCE per box and shared by ALL 7 PDEs! */
typedef struct {
    Iv u0;
    Jet3 du[4];
    Jet3 Br[MAX_M + 1][4];
    Jet3 Bi[MAX_M + 1][4];
} PdeBasis3;

static void build_pde_basis3(const UPre3 *up, const ZPre3 *zp, int max_m, PdeBasis3 *pb) {
    Iv one = iv_from_int(1);
    pb->u0 = up->u0;
    pb->du[0] = j3_const(one);
    pb->du[1] = up->du;
    pb->du[2] = up->du2;
    pb->du[3] = up->du3;
    for (int n = 1; n <= max_m; n++) {
        Jet3 zr, zi; eval_zpow3(zp, n, &zr, &zi);
        Jet3 zr2 = j3_scale_int(zr, 2), zi2 = j3_scale_int(zi, 2);
        pb->Br[n][0] = zr2;                  pb->Bi[n][0] = zi2;
        pb->Br[n][1] = j3_mul(up->du,  zr2); pb->Bi[n][1] = j3_mul(up->du,  zi2);
        pb->Br[n][2] = j3_mul(up->du2, zr2); pb->Bi[n][2] = j3_mul(up->du2, zi2);
        pb->Br[n][3] = j3_mul(up->du3, zr2); pb->Bi[n][3] = j3_mul(up->du3, zi2);
    }
}

static void eval_pde_j3_fast(const PdeFunc *P, const PdeBasis3 *pb, Jet3 out[MAX_D]) {
    Iv z0 = iv_from_int(0), u0 = pb->u0;
    for (int c = 0; c < P->d; c++) out[c] = j3_const(z0);
    for (int n = 0; n <= P->M_pde; n++) {
        if (!P->active_n[n]) continue;
        if (n == 0) {
            for (int c = 0; c < P->d; c++) {
                Iv r0 = P->cr[0][P->N_pde][c], r1 = z0, r2 = z0, r3 = z0;
                for (int k = P->N_pde - 1; k >= 0; k--) {
                    r3 = iv_add(iv_mul(r3, u0), r2);
                    r2 = iv_add(iv_mul(r2, u0), r1);
                    r1 = iv_add(iv_mul(r1, u0), r0);
                    r0 = iv_add(iv_mul(r0, u0), P->cr[0][k][c]);
                }
                if (r0.lo || r0.hi) out[c] = j3_add_c(out[c], r0);
                if (r1.lo || r1.hi) out[c] = j3_add(out[c], j3_scale(pb->du[1], r1));
                if (r2.lo || r2.hi) out[c] = j3_add(out[c], j3_scale(pb->du[2], r2));
                if (r3.lo || r3.hi) out[c] = j3_add(out[c], j3_scale(pb->du[3], r3));
            }
        } else {
            const Jet3 *Br = pb->Br[n], *Bi = pb->Bi[n];
            for (int c = 0; c < P->d; c++) {
                Iv r0 = P->cr[n][P->N_pde][c], r1 = z0, r2 = z0, r3 = z0;
                Iv i0 = P->ci[n][P->N_pde][c], i1 = z0, i2 = z0, i3 = z0;
                for (int k = P->N_pde - 1; k >= 0; k--) {
                    r3 = iv_add(iv_mul(r3, u0), r2); r2 = iv_add(iv_mul(r2, u0), r1);
                    r1 = iv_add(iv_mul(r1, u0), r0); r0 = iv_add(iv_mul(r0, u0), P->cr[n][k][c]);
                    i3 = iv_add(iv_mul(i3, u0), i2); i2 = iv_add(iv_mul(i2, u0), i1);
                    i1 = iv_add(iv_mul(i1, u0), i0); i0 = iv_add(iv_mul(i0, u0), P->ci[n][k][c]);
                }
                Jet3 acc = out[c];
                if (r0.lo || r0.hi) acc = j3_add(acc, j3_scale(Br[0], r0));
                if (r1.lo || r1.hi) acc = j3_add(acc, j3_scale(Br[1], r1));
                if (r2.lo || r2.hi) acc = j3_add(acc, j3_scale(Br[2], r2));
                if (r3.lo || r3.hi) acc = j3_add(acc, j3_scale(Br[3], r3));
                if (i0.lo || i0.hi) acc = j3_sub(acc, j3_scale(Bi[0], i0));
                if (i1.lo || i1.hi) acc = j3_sub(acc, j3_scale(Bi[1], i1));
                if (i2.lo || i2.hi) acc = j3_sub(acc, j3_scale(Bi[2], i2));
                if (i3.lo || i3.hi) acc = j3_sub(acc, j3_scale(Bi[3], i3));
                out[c] = acc;
            }
        }
    }
}

static void j3_enclose_val_grad_hess(Jet3 jm, Jet3 jb, Iv hx, Iv hy,
                                     Iv *v_out, Iv *fx_out, Iv *fy_out,
                                     Iv *fxx_out, Iv *fxy_out, Iv *fyy_out) {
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
    *v_out = val;

    if (fx_out && fy_out) {
        Iv fx = jm.c10;
        fx = iv_add(fx, iv_mul(iv_mul_int(jm.c20, 2), U)); fx = iv_add(fx, iv_mul(jm.c11, V));
        fx = iv_add(fx, iv_mul(iv_mul_int(jb.c30, 3), U2)); fx = iv_add(fx, iv_mul(iv_mul_int(jb.c21, 2), UV));
        fx = iv_add(fx, iv_mul(jb.c12, V2));
        Iv fy = jm.c01;
        fy = iv_add(fy, iv_mul(jm.c11, U)); fy = iv_add(fy, iv_mul(iv_mul_int(jm.c02, 2), V));
        fy = iv_add(fy, iv_mul(jb.c21, U2)); fy = iv_add(fy, iv_mul(iv_mul_int(jb.c12, 2), UV));
        fy = iv_add(fy, iv_mul(iv_mul_int(jb.c03, 3), V2));
        *fx_out = fx; *fy_out = fy;
    }
    if (fxx_out && fxy_out && fyy_out) {
        Iv fxx = iv_mul_int(jm.c20, 2);
        fxx = iv_add(fxx, iv_mul(iv_mul_int(jb.c30, 6), U));
        fxx = iv_add(fxx, iv_mul(iv_mul_int(jb.c21, 2), V));
        Iv fxy = jm.c11;
        fxy = iv_add(fxy, iv_mul(iv_mul_int(jb.c21, 2), U));
        fxy = iv_add(fxy, iv_mul(iv_mul_int(jb.c12, 2), V));
        Iv fyy = iv_mul_int(jm.c02, 2);
        fyy = iv_add(fyy, iv_mul(iv_mul_int(jb.c12, 2), U));
        fyy = iv_add(fyy, iv_mul(iv_mul_int(jb.c03, 6), V));
        *fxx_out = fxx; *fxy_out = fxy; *fyy_out = fyy;
    }
}

/* ========================================================================= */
/* Phase C: Jet2 Evaluators on T_{2,3,7}                                     */
/* ========================================================================= */

typedef struct { Iv u0; Jet2 du, du2; } UPre2;
typedef struct { Iv zr[MAX_M + 4], zi[MAX_M + 4]; Jet2 dx, dy, dz2_r, dz2_i; } ZPre2;

static UPre2 pre_u2(Jet2 u) {
    UPre2 p; p.u0 = u.c00; p.du = u; p.du.c00 = iv_from_int(0); p.du2 = j2_mul(p.du, p.du); return p;
}

static void eval_rad2_derivs(const Iv *a, const UPre2 *up, int N_rad,
                             Jet2 *R_out, Jet2 *Rp_out, Jet2 *Rpp_out) {
    Iv z0 = iv_from_int(0), r0 = a[N_rad], r1 = z0, r2 = z0, r3 = z0, r4 = z0, u0 = up->u0;
    for (int n = N_rad - 1; n >= 0; n--) {
        r4 = iv_add(iv_mul(r4, u0), r3);
        r3 = iv_add(iv_mul(r3, u0), r2);
        r2 = iv_add(iv_mul(r2, u0), r1);
        r1 = iv_add(iv_mul(r1, u0), r0);
        r0 = iv_add(iv_mul(r0, u0), a[n]);
    }
    *R_out = j2_add_c(j2_add(j2_scale(up->du, r1), j2_scale(up->du2, r2)), r0);
    if (Rp_out) *Rp_out = j2_add_c(j2_add(j2_scale(up->du, iv_mul_int(r2, 2)), j2_scale(up->du2, iv_mul_int(r3, 3))), r1);
    if (Rpp_out) *Rpp_out = j2_add_c(j2_add(j2_scale(up->du, iv_mul_int(r3, 6)), j2_scale(up->du2, iv_mul_int(r4, 12))), iv_mul_int(r2, 2));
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

/* Exact singularity-free evaluation of F, d_z F, and (optionally) d_z^2 F in Jet2:
 *   F = R0(u)*c0 + sum_{n>=1} [ R_n(u) z^n c_n + R_n(u) zbar^n conj(c_n) ]
 *   d_z (R0(u)) = R0'(u) * zbar
 *   d_z^2 (R0(u)) = R0''(u) * zbar^2
 *   d_z (R_n(u) z^n) = (u R_n'(u) + n R_n(u)) z^{n-1}
 *   d_z (R_n(u) zbar^n) = R_n'(u) zbar^{n+1}
 *   d_z^2 (R_n(u) z^n) = (u R_1''(u) + 2 R_1'(u)) zbar   if n == 1
 *                      = (u^2 R_n''(u) + 2n u R_n'(u) + n(n-1) R_n(u)) z^{n-2}  if n >= 2
 *   d_z^2 (R_n(u) zbar^n) = R_n''(u) zbar^{n+2}
 */
static void eval_eig_j2(const EigFunc *E, Jet2 uj, const UPre2 *up, const ZPre2 *zp,
                        Jet2 val[MAX_D], Jet2 dzr[MAX_D], Jet2 dzi[MAX_D],
                        Jet2 dzzr[MAX_D], Jet2 dzzi[MAX_D]) {
    Iv z0 = iv_from_int(0);
    for (int k = 0; k < E->d; k++) {
        val[k] = j2_const(z0); dzr[k] = j2_const(z0); dzi[k] = j2_const(z0);
        if (dzzr) { dzzr[k] = j2_const(z0); dzzi[k] = j2_const(z0); }
    }
    Jet2 u2j = dzzr ? j2_mul(uj, uj) : j2_const(z0);
    Jet2 z1r, z1i, z2r, z2i;
    eval_zpow2(zp, 1, &z1r, &z1i);
    if (dzzr) eval_zpow2(zp, 2, &z2r, &z2i);

    for (int n = 0; n <= E->M_ang; n++) {
        if (!E->active_n[n]) continue;
        Jet2 R, Rp, Rpp;
        eval_rad2_derivs(E->a_rad[n], up, E->N_rad, &R, &Rp, dzzr ? &Rpp : NULL);
        if (n == 0) {
            Jet2 dr = j2_mul(Rp, z1r), di = j2_neg(j2_mul(Rp, z1i)); /* Rp * zbar */
            Jet2 ddr = dzzr ? j2_mul(Rpp, z2r) : j2_const(z0);
            Jet2 ddi = dzzr ? j2_neg(j2_mul(Rpp, z2i)) : j2_const(z0); /* Rpp * zbar^2 */
            for (int k = 0; k < E->d; k++) {
                Iv c = E->cr[0][k];
                val[k] = j2_add(val[k], j2_scale(R, c));
                dzr[k] = j2_add(dzr[k], j2_scale(dr, c));
                dzi[k] = j2_add(dzi[k], j2_scale(di, c));
                if (dzzr) {
                    dzzr[k] = j2_add(dzzr[k], j2_scale(ddr, c));
                    dzzi[k] = j2_add(dzzi[k], j2_scale(ddi, c));
                }
            }
        } else {
            Jet2 znr, zni, zm1r, zm1i, zp1r, zp1i;
            eval_zpow2(zp, n, &znr, &zni);
            eval_zpow2(zp, n - 1, &zm1r, &zm1i);
            eval_zpow2(zp, n + 1, &zp1r, &zp1i);
            Jet2 Rr2 = j2_scale_int(j2_mul(R, znr), 2);
            Jet2 Ri2 = j2_scale_int(j2_mul(R, zni), 2);
            /* Holomorphic side d_z: A = (u Rp + n R) * z^{n-1} */
            Jet2 facA = j2_add(j2_mul(uj, Rp), j2_scale_int(R, n));
            Jet2 Ar = j2_mul(facA, zm1r), Ai = j2_mul(facA, zm1i);
            /* Anti-holomorphic side d_z: B = Rp * zbar^{n+1} */
            Jet2 Br = j2_mul(Rp, zp1r), Bi = j2_neg(j2_mul(Rp, zp1i));
            /* Note: A * c + B * conj(c) = ((Ar+Br) cr - (Ai-Bi) ci) + i ((Ai+Bi) cr + (Ar-Br) ci)! */
            Jet2 S1r = j2_add(Ar, Br), S1i = j2_sub(Ai, Bi);
            Jet2 T1r = j2_add(Ai, Bi), T1i = j2_sub(Ar, Br);

            Jet2 S2r = j2_const(z0), S2i = j2_const(z0), T2r = j2_const(z0), T2i = j2_const(z0);
            if (dzzr) {
                Jet2 Cr, Ci;
                if (n == 1) {
                    Jet2 facC = j2_add(j2_mul(uj, Rpp), j2_scale_int(Rp, 2));
                    Cr = j2_mul(facC, z1r); Ci = j2_neg(j2_mul(facC, z1i)); /* * zbar */
                } else {
                    Jet2 zm2r, zm2i; eval_zpow2(zp, n - 2, &zm2r, &zm2i);
                    Jet2 facC = j2_add(j2_add(j2_mul(u2j, Rpp), j2_scale_int(j2_mul(uj, Rp), 2 * n)),
                                       j2_scale_int(R, (int64_t)n * (n - 1)));
                    Cr = j2_mul(facC, zm2r); Ci = j2_mul(facC, zm2i);
                }
                Jet2 zp2r, zp2i; eval_zpow2(zp, n + 2, &zp2r, &zp2i);
                Jet2 Dr = j2_mul(Rpp, zp2r), Di = j2_neg(j2_mul(Rpp, zp2i)); /* Rpp * zbar^{n+2} */
                S2r = j2_add(Cr, Dr); S2i = j2_sub(Ci, Di);
                T2r = j2_add(Ci, Di); T2i = j2_sub(Cr, Dr);
            }
            for (int k = 0; k < E->d; k++) {
                Iv cr = E->cr[n][k], ci = E->ci[n][k];
                val[k] = j2_add(val[k], j2_sub(j2_scale(Rr2, cr), j2_scale(Ri2, ci)));
                dzr[k] = j2_add(dzr[k], j2_sub(j2_scale(S1r, cr), j2_scale(S1i, ci)));
                dzi[k] = j2_add(dzi[k], j2_add(j2_scale(T1r, cr), j2_scale(T1i, ci)));
                if (dzzr) {
                    dzzr[k] = j2_add(dzzr[k], j2_sub(j2_scale(S2r, cr), j2_scale(S2i, ci)));
                    dzzi[k] = j2_add(dzzi[k], j2_add(j2_scale(T2r, cr), j2_scale(T2i, ci)));
                }
            }
        }
    }
}

static void eval_qd_j2(const QDFunc *Q, const ZPre2 *zp, Jet2 qr[MAX_D], Jet2 qi[MAX_D]) {
    Iv z0 = iv_from_int(0);
    for (int k = 0; k < Q->d; k++) { qr[k] = j2_const(z0); qi[k] = j2_const(z0); }
    for (int n = 0; n <= Q->N_Q; n++) {
        if (!Q->active_n[n]) continue;
        Jet2 zr, zi; eval_zpow2(zp, n, &zr, &zi);
        for (int k = 0; k < Q->d; k++) {
            qr[k] = j2_add(qr[k], j2_sub(j2_scale(zr, Q->ar[n][k]), j2_scale(zi, Q->ai[n][k])));
            qi[k] = j2_add(qi[k], j2_add(j2_scale(zr, Q->ai[n][k]), j2_scale(zi, Q->ar[n][k])));
        }
    }
}

/* Evaluate PDE polynomial Psi_0, its d_z Psi_0, AND its exact polynomial Laplacian L_Psi = (Delta_0 - lam1) Psi_0 in Jet2! */
static void eval_pde_j2(const PdeFunc *P, Jet2 uj, const ZPre2 *zp,
                        Jet2 val[MAX_D], Jet2 dzr[MAX_D], Jet2 dzi[MAX_D], Jet2 Lval[MAX_D]) {
    Iv z0 = iv_from_int(0);
    for (int c = 0; c < P->d; c++) {
        val[c] = j2_const(z0); dzr[c] = j2_const(z0); dzi[c] = j2_const(z0); Lval[c] = j2_const(z0);
    }
    Jet2 upow[MAX_NRAD + 2];
    upow[0] = j2_const(iv_from_int(1));
    for (int k = 1; k <= P->N_pde + 1; k++) upow[k] = j2_mul(upow[k - 1], uj);
    Jet2 z1r, z1i; eval_zpow2(zp, 1, &z1r, &z1i);

    for (int n = 0; n <= P->M_pde; n++) {
        if (!P->active_n[n]) continue;
        if (n == 0) {
            for (int c = 0; c < P->d; c++) {
                Jet2 v0 = j2_const(z0), vp = j2_const(z0), lv = j2_const(z0);
                for (int k = 0; k <= P->N_pde; k++) {
                    Iv ck = P->cr[0][k][c];
                    if (ck.lo == 0 && ck.hi == 0) continue;
                    v0 = j2_add(v0, j2_scale(upow[k], ck));
                    if (k >= 1) vp = j2_add(vp, j2_scale(upow[k - 1], iv_mul_int(ck, k)));
                }
                for (int m = 0; m <= P->N_pde + 1; m++) {
                    Iv lm = P->lr[0][m][c];
                    if (lm.lo != 0 || lm.hi != 0) lv = j2_add(lv, j2_scale(upow[m], lm));
                }
                val[c] = j2_add(val[c], v0);
                dzr[c] = j2_add(dzr[c], j2_mul(vp, z1r));
                dzi[c] = j2_add(dzi[c], j2_neg(j2_mul(vp, z1i)));
                Lval[c] = j2_add(Lval[c], lv);
            }
        } else {
            Jet2 znr, zni, zm1r, zm1i, zp1r, zp1i;
            eval_zpow2(zp, n, &znr, &zni);
            eval_zpow2(zp, n - 1, &zm1r, &zm1i);
            eval_zpow2(zp, n + 1, &zp1r, &zp1i);
            Jet2 znr2 = j2_scale_int(znr, 2), zni2 = j2_scale_int(zni, 2);
            for (int c = 0; c < P->d; c++) {
                Jet2 Rr = j2_const(z0), Ri = j2_const(z0), Rpr = j2_const(z0), Rpi = j2_const(z0);
                Jet2 Lr = j2_const(z0), Li = j2_const(z0);
                for (int k = 0; k <= P->N_pde; k++) {
                    Iv cr = P->cr[n][k][c], ci = P->ci[n][k][c];
                    if (cr.lo != 0 || cr.hi != 0) {
                        Rr = j2_add(Rr, j2_scale(upow[k], cr));
                        if (k >= 1) Rpr = j2_add(Rpr, j2_scale(upow[k - 1], iv_mul_int(cr, k)));
                    }
                    if (ci.lo != 0 || ci.hi != 0) {
                        Ri = j2_add(Ri, j2_scale(upow[k], ci));
                        if (k >= 1) Rpi = j2_add(Rpi, j2_scale(upow[k - 1], iv_mul_int(ci, k)));
                    }
                }
                for (int m = 0; m <= P->N_pde + 1; m++) {
                    Iv lr = P->lr[n][m][c], li = P->li[n][m][c];
                    if (lr.lo != 0 || lr.hi != 0) Lr = j2_add(Lr, j2_scale(upow[m], lr));
                    if (li.lo != 0 || li.hi != 0) Li = j2_add(Li, j2_scale(upow[m], li));
                }
                val[c]  = j2_add(val[c],  j2_sub(j2_mul(Rr, znr2), j2_mul(Ri, zni2)));
                Lval[c] = j2_add(Lval[c], j2_sub(j2_mul(Lr, znr2), j2_mul(Li, zni2)));
                /* d_z: (u Rp + n R) * z^{n-1} + conj(Rp) * zbar^{n+1}: */
                Jet2 Ar = j2_add(j2_mul(uj, Rpr), j2_scale_int(Rr, n));
                Jet2 Ai = j2_add(j2_mul(uj, Rpi), j2_scale_int(Ri, n));
                Jet2 H1r = j2_sub(j2_mul(Ar, zm1r), j2_mul(Ai, zm1i));
                Jet2 H1i = j2_add(j2_mul(Ar, zm1i), j2_mul(Ai, zm1r));
                /* conj(Rp) * zbar^{n+1} = (Rpr - i Rpi)(zp1r - i zp1i) = (Rpr*zp1r - Rpi*zp1i) - i(Rpr*zp1i + Rpi*zp1r) */
                Jet2 H2r = j2_sub(j2_mul(Rpr, zp1r), j2_mul(Rpi, zp1i));
                Jet2 H2i = j2_neg(j2_add(j2_mul(Rpr, zp1i), j2_mul(Rpi, zp1r)));
                dzr[c] = j2_add(dzr[c], j2_add(H1r, H2r));
                dzi[c] = j2_add(dzi[c], j2_add(H1i, H2i));
            }
        }
    }
}

/* Fast zero-j2_mul Horner-Taylor basis for L_Psi = (Delta_0 - lam1) Psi_0 on L_+. */
typedef struct {
    Iv u0;
    Jet2 du[3];
    Jet2 Br[MAX_M + 1][3];
    Jet2 Bi[MAX_M + 1][3];
} PdeBasis2;

static void build_pde_basis2(const UPre2 *up, const ZPre2 *zp, int max_m, PdeBasis2 *pb) {
    Iv one = iv_from_int(1);
    pb->u0 = up->u0;
    pb->du[0] = j2_const(one);
    pb->du[1] = up->du;
    pb->du[2] = up->du2;
    for (int n = 1; n <= max_m; n++) {
        Jet2 zr, zi; eval_zpow2(zp, n, &zr, &zi);
        Jet2 zr2 = j2_scale_int(zr, 2), zi2 = j2_scale_int(zi, 2);
        pb->Br[n][0] = zr2;                  pb->Bi[n][0] = zi2;
        pb->Br[n][1] = j2_mul(up->du,  zr2); pb->Bi[n][1] = j2_mul(up->du,  zi2);
        pb->Br[n][2] = j2_mul(up->du2, zr2); pb->Bi[n][2] = j2_mul(up->du2, zi2);
    }
}

static void eval_pde_L_j2_fast(const PdeFunc *P, const PdeBasis2 *pb, Jet2 Lval[MAX_D]) {
    Iv z0 = iv_from_int(0), u0 = pb->u0;
    int deg = P->N_pde + 1;
    for (int c = 0; c < P->d; c++) Lval[c] = j2_const(z0);
    for (int n = 0; n <= P->M_pde; n++) {
        if (!P->active_n[n]) continue;
        if (n == 0) {
            for (int c = 0; c < P->d; c++) {
                Iv r0 = P->lr[0][deg][c], r1 = z0, r2 = z0;
                for (int m = deg - 1; m >= 0; m--) {
                    r2 = iv_add(iv_mul(r2, u0), r1);
                    r1 = iv_add(iv_mul(r1, u0), r0);
                    r0 = iv_add(iv_mul(r0, u0), P->lr[0][m][c]);
                }
                if (r0.lo || r0.hi) Lval[c] = j2_add_c(Lval[c], r0);
                if (r1.lo || r1.hi) Lval[c] = j2_add(Lval[c], j2_scale(pb->du[1], r1));
                if (r2.lo || r2.hi) Lval[c] = j2_add(Lval[c], j2_scale(pb->du[2], r2));
            }
        } else {
            const Jet2 *Br = pb->Br[n], *Bi = pb->Bi[n];
            for (int c = 0; c < P->d; c++) {
                Iv r0 = P->lr[n][deg][c], r1 = z0, r2 = z0;
                Iv i0 = P->li[n][deg][c], i1 = z0, i2 = z0;
                for (int m = deg - 1; m >= 0; m--) {
                    r2 = iv_add(iv_mul(r2, u0), r1); r1 = iv_add(iv_mul(r1, u0), r0); r0 = iv_add(iv_mul(r0, u0), P->lr[n][m][c]);
                    i2 = iv_add(iv_mul(i2, u0), i1); i1 = iv_add(iv_mul(i1, u0), i0); i0 = iv_add(iv_mul(i0, u0), P->li[n][m][c]);
                }
                Jet2 acc = Lval[c];
                if (r0.lo || r0.hi) acc = j2_add(acc, j2_scale(Br[0], r0));
                if (r1.lo || r1.hi) acc = j2_add(acc, j2_scale(Br[1], r1));
                if (r2.lo || r2.hi) acc = j2_add(acc, j2_scale(Br[2], r2));
                if (i0.lo || i0.hi) acc = j2_sub(acc, j2_scale(Bi[0], i0));
                if (i1.lo || i1.hi) acc = j2_sub(acc, j2_scale(Bi[1], i1));
                if (i2.lo || i2.hi) acc = j2_sub(acc, j2_scale(Bi[2], i2));
                Lval[c] = acc;
            }
        }
    }
}

/* Midpoint quadrature integral of Jet2 over [s_mid - hs, s_mid + hs] x [v_mid - hv, v_mid + hv]:
 *   int f(s, v) ds dv = 4 hs hv * f_mid + (4/3) hs^3 hv * c20_box + (4/3) hs hv^3 * c02_box
 *   (Recall c20 = f_ss / 2, so int u^2 du = 2 hs^3 / 3 => 4 hs hv * (hs^2 / 3) * c20 = (4/3) hs^3 hv c20!) */
/* Mixed Lagrange remainder: |int c11(xi) u w du dw| <= |c11|_box * hs^2 hv^2; mix = [-hs^2 hv^2, hs^2 hv^2]. */
static Iv j2_quad_cell(Jet2 jm, Jet2 jb, Iv area4, Iv hs2_3, Iv hv2_3, Iv mix) {
    Iv mid_term = iv_mul(area4, jm.c00);
    Iv err_s = iv_mul(iv_mul(area4, hs2_3), jb.c20);
    Iv err_v = iv_mul(iv_mul(area4, hv2_3), jb.c02);
    Iv err_m = iv_mul(jb.c11, mix);
    return iv_add(mid_term, iv_add(iv_add(err_s, err_v), err_m));
}

/* Constants of the per-cell rule for the N x N grid on the unit square (hs = hv = 1/(2N)); shared by the quadrature
 * and by cell_rule_self_test, so the self-test exercises the code path used in the run. */
static void cell_rule_consts(int N, Iv *area4, Iv *hs2_3, Iv *hv2_3, Iv *mix) {
    Iv hs = iv_from_rat(1, 2 * N), hv = iv_from_rat(1, 2 * N);
    *hs2_3 = iv_div_int(iv_sqr(hs), 3);
    *hv2_3 = iv_div_int(iv_sqr(hv), 3);
    *area4 = iv_from_rat(1, (int64_t)N * N);
    Iv mix_abs = iv_mul(iv_sqr(hs), iv_sqr(hv));
    *mix = iv_make(-mix_abs.hi, mix_abs.hi);
}

/* Self-test of the per-cell rule (version 2).  For unit jets it compares j2_quad_cell with the exact rationals of
 * Section 3.2: c00 = 1 gives area 1/N^2; c20 = 1 gives (1/N^2) hs^2/3; c02 = 1 gives (1/N^2) hv^2/3; and c11 = 1 must give
 * an interval that contains [-hs^2 hv^2, hs^2 hv^2] and is not wider than it by more than one part in 10^6.  Removing,
 * shrinking or inflating any of the four terms fails here.  This checks that the program implements the rule; it does not
 * check the derivation of the rule. */
static int cell_rule_self_test(int N) {
    Iv z = iv_from_int(0), one = iv_from_int(1);
    Iv area4, hs2_3, hv2_3, mix;
    cell_rule_consts(N, &area4, &hs2_3, &hv2_3, &mix);
    int64_t n2 = (int64_t)N * N, h2 = 4 * n2;                 /* 1/N^2 and hs^2 = hv^2 = 1/(4N^2) */
    Iv e_area = iv_from_rat(1, n2), e_sq = iv_from_rat(1, n2 * h2 * 3), e_mix = iv_from_rat(1, h2 * h2);
    int fails = 0;
    for (int t = 0; t < 4; t++) {
        Jet2 jm = {z, z, z, z, z, z}, jb = {z, z, z, z, z, z};
        Iv want;
        if (t == 0) { jm.c00 = one; want = e_area; }
        else if (t == 1) { jb.c20 = one; want = e_sq; }
        else if (t == 2) { jb.c02 = one; want = e_sq; }
        else { jb.c11 = one; want = iv_make(-e_mix.lo, e_mix.lo); }
        Iv r = j2_quad_cell(jm, jb, area4, hs2_3, hv2_3, mix);
        i128 tol = want.hi / 1000000 + 4;                      /* one part in 10^6, plus rounding units */
        i128 wl = (t == 3) ? -e_mix.lo : want.lo, wh = (t == 3) ? e_mix.lo : want.hi;
        int ok = (r.lo <= wl) && (r.hi >= wh) && (r.lo >= wl - tol) && (r.hi <= wh + tol);
        if (!ok) fails++;
        fprintf(stderr, "CELL_RULE_SELF_TEST term %s: %s\n", t == 0 ? "c00" : t == 1 ? "c20" : t == 2 ? "c02" : "c11 (mixed)",
               ok ? "matches the exact rational" : "MISMATCH");
    }
    if (fails) { fprintf(stderr, "FATAL ERROR: per-cell rule self-test failed (%d terms)\n", fails); return 0; }
    fprintf(stderr, "CELL_RULE_SELF_TEST passed: 4 terms of the per-cell rule match the exact rationals for N = %d\n", N);
    return 1;
}

static Iv j2_box_enclose(Jet2 jm, Jet2 jb, Iv hs, Iv hv) {
    Iv U = iv_make(-hs.hi, hs.hi), V = iv_make(-hv.hi, hv.hi);
    Iv hs2 = iv_sqr(hs), hv2 = iv_sqr(hv), hsv = iv_mul(hs, hv);
    Iv U2 = iv_make(0, hs2.hi), V2 = iv_make(0, hv2.hi), UV = iv_make(-hsv.hi, hsv.hi);
    Iv r = jm.c00;
    r = iv_add(r, iv_mul(jm.c10, U)); r = iv_add(r, iv_mul(jm.c01, V));
    r = iv_add(r, iv_mul(jb.c20, U2)); r = iv_add(r, iv_mul(jb.c11, UV)); r = iv_add(r, iv_mul(jb.c02, V2));
    return r;
}

static void upd_max_hi(Iv *cur, Iv cand) {
    if (cand.hi > cur->hi) *cur = iv_make(cand.hi, cand.hi);
}
static void upd_min_lo(Iv *cur, Iv cand) {
    if (cand.lo < cur->lo) *cur = iv_make(cand.lo, cand.lo);
}

/* ========================================================================= */
/* Phase C Integrands on (s, v) in [0, 1]^2                                  */
/* ========================================================================= */

#define N_PHASEC_INTS 64
/* Layout of Phase C integrals (total 72 slots):
 *   0..7   : x1_eig_L2[0..7]
 *   8..15  : x1_eig_H1[0..7]
 *   16..21 : x1_qd_K2[0..5]
 *   22..25 : x1_I1[0..3]
 *   26..27 : x1_T1[0..1]
 *   28..40 : x1_Ires[0..12]
 *   41..42 : x3_eig_L2[0..1]
 *   43..44 : x3_eig_H1[0..1]
 *   45..47 : x3_qd_K2[0..2]
 *   48..49 : x3_I1[0..1]
 *   50     : x3_T1
 *   51..57 : x3_pde_fpsi[0..6]
 *   58..64 : x3_pde_psi_L2[0..6]
 *   65..71 : x3_pde_psi_H1[0..6]
 * (N_PHASEC_INTS is first defined as 64 and redefined below as 72.)
 */
#undef N_PHASEC_INTS
#define N_PHASEC_INTS 72

typedef struct {
    Jet2 ints[N_PHASEC_INTS];
    Jet2 x1_qd_norm2[MAX_X1_QD];
    Jet2 x1_Fphi;
    Jet2 x3_qd_norm2[MAX_X3_QD];
    Jet2 x3_Fphi;
    Jet2 x3_phi1_dz2;
    Jet2 x3_phi1_dzz2;
    Jet2 x3_pde_diff[MAX_X3_PDE][MAX_D];
    Jet2 x3_pde_val2[MAX_X3_PDE];
} PhaseCEval;

static Jet2 contract_B_j2(const SparseTensor3 *T, const Jet2 mur[MAX_D], const Jet2 mui[MAX_D],
                          const Jet2 dz1r[MAX_D], const Jet2 dz1i[MAX_D],
                          const Jet2 dz2r[MAX_D], const Jet2 dz2i[MAX_D]) {
    /* Computes sum_{a,i,j} T[a,i,j] * (-8) Re(mu_a * d_z phi1_i * d_z phi2_j)!
     * First form P_r[i][j] + i P_i[i][j] = dz1_i * dz2_j, wait: sparse T has only ~500-1500 nnz,
     * and we can precompute dz1_i * dz2_j in a d2 x d3 table (at most 14x14=196)! */
    Jet2 Pr[MAX_D][MAX_D], Pi[MAX_D][MAX_D];
    for (int i = 0; i < T->d2; i++) {
        for (int j = 0; j < T->d3; j++) {
            Pr[i][j] = j2_sub(j2_mul(dz1r[i], dz2r[j]), j2_mul(dz1i[i], dz2i[j]));
            Pi[i][j] = j2_add(j2_mul(dz1r[i], dz2i[j]), j2_mul(dz1i[i], dz2r[j]));
        }
    }
    Jet2 acc = j2_const(iv_from_int(0));
    for (int k = 0; k < T->nnz; k++) {
        int a = T->a_idx[k], i = T->i_idx[k], j = T->j_idx[k];
        /* Re((mur + i mui) * (Pr + i Pi)) = mur*Pr - mui*Pi */
        Jet2 re_prod = j2_sub(j2_mul(mur[a], Pr[i][j]), j2_mul(mui[a], Pi[i][j]));
        acc = j2_add(acc, j2_scale(re_prod, T->val[k]));
    }
    return j2_scale_int(acc, -8);
}

static void eval_phaseC_sv_j2(Jet2 sj, Jet2 vj, const CertBundle *B, const TriGeom *G, PhaseCEval *out) {
    Iv one = iv_from_int(1), z0 = iv_from_int(0);
    Jet2 msj = j2_scale(sj, G->t_pi7);
    Jet2 q2j = j2_add_c(j2_mul(msj, msj), one);
    Iv rm2 = iv_sqr(G->rm);
    Jet2 rad = j2_sqrt(j2_add_c(j2_neg(j2_scale(q2j, rm2)), one));
    Jet2 xmax = j2_div(j2_add_c(j2_neg(rad), one), j2_scale(q2j, G->rm));
    Jet2 xj = j2_mul(vj, xmax), yj = j2_mul(msj, xj);
    /* |Isom(X_14)| = 2184 triangles T_{2,3,7} tile BOTH X_14^(1) and X_14^(3)! */
    Jet2 jac_dxdy = j2_scale(j2_mul(vj, j2_mul(xmax, xmax)), iv_mul_int(G->t_pi7, 2184));

    Jet2 uj = j2_add(j2_mul(xj, xj), j2_mul(yj, yj));
    Jet2 omr2 = j2_add_c(j2_neg(uj), one);
    Jet2 omr2_sq = j2_mul(omr2, omr2);
    Jet2 omr2_3 = j2_mul(omr2_sq, omr2);
    Jet2 omr2_4 = j2_mul(omr2_sq, omr2_sq);
    Jet2 rhoj = j2_scale_int(j2_inv(omr2_sq), 4);
    Jet2 inv_rho = j2_div_int(omr2_sq, 4);
    Jet2 jac_dA = j2_mul(jac_dxdy, rhoj);

    UPre2 up = pre_u2(uj);
    ZPre2 zp = pre_z2(xj, yj, MAX_M + 2);

    /* ---- SURFACE 1: X_14^(1) ---- */
    Jet2 x1_p[MAX_X1_EIG][MAX_D], x1_dzr[MAX_X1_EIG][MAX_D], x1_dzi[MAX_X1_EIG][MAX_D];
    for (int e = 0; e < B->x1_n_eig; e++) {
        eval_eig_j2(&B->x1_eigs[e], uj, &up, &zp, x1_p[e], x1_dzr[e], x1_dzi[e], NULL, NULL);
        Jet2 s2 = j2_const(z0), g2 = j2_const(z0);
        for (int i = 0; i < B->x1_eigs[e].d; i++) {
            s2 = j2_add(s2, j2_mul(x1_p[e][i], x1_p[e][i]));
            g2 = j2_add(g2, j2_add(j2_mul(x1_dzr[e][i], x1_dzr[e][i]), j2_mul(x1_dzi[e][i], x1_dzi[e][i])));
        }
        out->ints[e] = j2_mul(s2, jac_dA);
        out->ints[8 + e] = j2_scale_int(j2_mul(g2, jac_dxdy), 4);
        if (e == 0) out->x1_Fphi = j2_div_int(s2, 12);
    }

    Jet2 x1_mur[MAX_X1_QD][MAX_D], x1_mui[MAX_X1_QD][MAX_D];
    for (int q = 0; q < B->x1_n_qd; q++) {
        Jet2 qr[MAX_D], qi[MAX_D];
        eval_qd_j2(&B->x1_qds[q], &zp, qr, qi);
        Jet2 n2 = j2_const(z0);
        for (int a = 0; a < B->x1_qds[q].d; a++) {
            /* mu = conj(q) / rho */
            x1_mur[q][a] = j2_mul(qr[a], inv_rho);
            x1_mui[q][a] = j2_neg(j2_mul(qi[a], inv_rho));
            n2 = j2_add(n2, j2_add(j2_mul(x1_mur[q][a], x1_mur[q][a]), j2_mul(x1_mui[q][a], x1_mui[q][a])));
        }
        out->ints[16 + q] = j2_mul(n2, jac_dA);
        out->x1_qd_norm2[q] = n2;
    }

    /* X1 1st-order integrals (q = 0..3): */
    for (int q = 0; q < 4; q++) {
        Jet2 cB = contract_B_j2(&B->x1_W[q], x1_mur[q], x1_mui[q], x1_dzr[0], x1_dzi[0], x1_dzr[0], x1_dzi[0]);
        out->ints[22 + q] = j2_mul(cB, jac_dxdy);
    }
    /* X1 T1 integrals (q = 4, 5): 2 * sum_a |mu_a|^2 * (4 sum_i |d_z phi1_i|^2) dxdy */
    Jet2 x1_g1_sum = j2_const(z0);
    for (int i = 0; i < 12; i++)
        x1_g1_sum = j2_add(x1_g1_sum, j2_add(j2_mul(x1_dzr[0][i], x1_dzr[0][i]), j2_mul(x1_dzi[0][i], x1_dzi[0][i])));
    x1_g1_sum = j2_scale_int(x1_g1_sum, 4);
    for (int j = 0; j < 2; j++) {
        out->ints[26 + j] = j2_scale_int(j2_mul(j2_mul(out->x1_qd_norm2[4 + j], x1_g1_sum), jac_dxdy), 2);
    }
    /* X1 primal resolvent integrals (0..12): */
    for (int r = 0; r < B->x1_n_res; r++) {
        int qi = B->x1_res_qidx[r], ei = B->x1_res_eidx[r];
        Jet2 cB = contract_B_j2(&B->x1_C[r], x1_mur[qi], x1_mui[qi], x1_dzr[0], x1_dzi[0], x1_dzr[ei], x1_dzi[ei]);
        out->ints[28 + r] = j2_mul(cB, jac_dxdy);
    }

    /* ---- SURFACE 3: X_14^(3) ---- */
    Jet2 x3_p[MAX_X3_EIG][MAX_D], x3_dzr[MAX_X3_EIG][MAX_D], x3_dzi[MAX_X3_EIG][MAX_D];
    Jet2 x3_dzzr[MAX_D], x3_dzzi[MAX_D];
    for (int e = 0; e < B->x3_n_eig; e++) {
        eval_eig_j2(&B->x3_eigs[e], uj, &up, &zp, x3_p[e], x3_dzr[e], x3_dzi[e],
                    (e == 0) ? x3_dzzr : NULL, (e == 0) ? x3_dzzi : NULL);
        Jet2 s2 = j2_const(z0), g2 = j2_const(z0);
        for (int i = 0; i < B->x3_eigs[e].d; i++) {
            s2 = j2_add(s2, j2_mul(x3_p[e][i], x3_p[e][i]));
            g2 = j2_add(g2, j2_add(j2_mul(x3_dzr[e][i], x3_dzr[e][i]), j2_mul(x3_dzi[e][i], x3_dzi[e][i])));
        }
        out->ints[41 + e] = j2_mul(s2, jac_dA);
        out->ints[43 + e] = j2_scale_int(j2_mul(g2, jac_dxdy), 4);
        if (e == 0) {
            out->x3_Fphi = j2_div_int(s2, 7);
            out->x3_phi1_dz2 = g2;
            Jet2 dd2 = j2_const(z0);
            for (int i = 0; i < 7; i++)
                dd2 = j2_add(dd2, j2_add(j2_mul(x3_dzzr[i], x3_dzzr[i]), j2_mul(x3_dzzi[i], x3_dzzi[i])));
            out->x3_phi1_dzz2 = dd2;
        }
    }

    Jet2 x3_qr[MAX_X3_QD][MAX_D], x3_qi[MAX_X3_QD][MAX_D];
    Jet2 x3_mur[MAX_X3_QD][MAX_D], x3_mui[MAX_X3_QD][MAX_D];
    for (int q = 0; q < B->x3_n_qd; q++) {
        eval_qd_j2(&B->x3_qds[q], &zp, x3_qr[q], x3_qi[q]);
        Jet2 n2 = j2_const(z0);
        for (int a = 0; a < B->x3_qds[q].d; a++) {
            x3_mur[q][a] = j2_mul(x3_qr[q][a], inv_rho);
            x3_mui[q][a] = j2_neg(j2_mul(x3_qi[q][a], inv_rho));
            n2 = j2_add(n2, j2_add(j2_mul(x3_mur[q][a], x3_mur[q][a]), j2_mul(x3_mui[q][a], x3_mui[q][a])));
        }
        out->ints[45 + q] = j2_mul(n2, jac_dA);
        out->x3_qd_norm2[q] = n2;
    }

    /* X3 1st-order isomorphism integrals (q = 0, 1): */
    for (int q = 0; q < 2; q++) {
        Jet2 cB = contract_B_j2(&B->x3_W[q], x3_mur[q], x3_mui[q], x3_dzr[0], x3_dzi[0], x3_dzr[0], x3_dzi[0]);
        out->ints[48 + q] = j2_mul(cB, jac_dxdy);
    }
    /* X3 T1 integral (q = 2, i.e., 12_3+): */
    Jet2 x3_g1_sum = j2_scale_int(out->x3_phi1_dz2, 4);
    out->ints[50] = j2_scale_int(j2_mul(j2_mul(out->x3_qd_norm2[2], x3_g1_sum), jac_dxdy), 2);

    /* X3 exact source polynomial f0_{a,i} = 0.5 Re(conj(q_a) * [(1-r^2)^4 dzz Phi_i - 2 zbar (1-r^2)^3 dz Phi_i]): */
    Jet2 cov_r[7], cov_i[7];
    Jet2 zbr = xj, zbi = j2_neg(yj);
    Jet2 fac2 = j2_scale_int(omr2_3, 2);
    for (int i = 0; i < 7; i++) {
        Jet2 t1r = j2_mul(omr2_4, x3_dzzr[i]), t1i = j2_mul(omr2_4, x3_dzzi[i]);
        Jet2 zbdzr = j2_sub(j2_mul(zbr, x3_dzr[0][i]), j2_mul(zbi, x3_dzi[0][i]));
        Jet2 zbdzi = j2_add(j2_mul(zbr, x3_dzi[0][i]), j2_mul(zbi, x3_dzr[0][i]));
        cov_r[i] = j2_sub(t1r, j2_mul(fac2, zbdzr));
        cov_i[i] = j2_sub(t1i, j2_mul(fac2, zbdzi));
    }
    /* f0_{a,i} = 0.5 * (qr_a * cov_r[i] + qi_a * cov_i[i]) (since Re((qr - i qi)(cr + i ci)) = qr*cr + qi*ci!) */
    Jet2 f0_ai[12][7];
    for (int a = 0; a < 12; a++) {
        for (int i = 0; i < 7; i++) {
            f0_ai[a][i] = j2_div_int(j2_add(j2_mul(x3_qr[2][a], cov_r[i]), j2_mul(x3_qi[2][a], cov_i[i])), 2);
        }
    }

    /* Evaluate all 7 X3 PDE channels: */
    for (int ch = 0; ch < B->x3_n_pde; ch++) {
        const PdeFunc *P = &B->x3_pdes[ch];
        const SparseTensor3 *C = &B->x3_C[ch];
        Jet2 pval[MAX_D], pdzr[MAX_D], pdzi[MAX_D], Lval[MAX_D], fe[MAX_D];
        eval_pde_j2(P, uj, &zp, pval, pdzr, pdzi, Lval);
        for (int j = 0; j < P->d; j++) fe[j] = j2_const(z0);
        for (int k = 0; k < C->nnz; k++) {
            int a = C->a_idx[k], i = C->i_idx[k], j = C->j_idx[k];
            fe[j] = j2_add(fe[j], j2_scale(f0_ai[a][i], C->val[k]));
        }
        Jet2 fp = j2_const(z0), l2 = j2_const(z0), h1 = j2_const(z0);
        for (int j = 0; j < P->d; j++) {
            fp = j2_add(fp, j2_mul(fe[j], pval[j]));
            l2 = j2_add(l2, j2_mul(pval[j], pval[j]));
            h1 = j2_add(h1, j2_add(j2_mul(pdzr[j], pdzr[j]), j2_mul(pdzi[j], pdzi[j])));
            out->x3_pde_diff[ch][j] = j2_sub(Lval[j], fe[j]);
        }
        out->ints[51 + ch] = j2_mul(fp, jac_dA);
        out->ints[58 + ch] = j2_mul(l2, jac_dA);
        out->ints[65 + ch] = j2_scale_int(j2_mul(h1, jac_dxdy), 4);
        out->x3_pde_val2[ch] = l2;
    }
}

/* ========================================================================= */
/* DETERMINISTIC MULTI-THREADED WORKERS FOR PHASE B AND PHASE C              */
/* ========================================================================= */

typedef struct {
    int active;
    Iv x1_eig_D[MAX_X1_EIG], x1_eig_gD[MAX_X1_EIG];
    Iv x1_qd_ov[MAX_X1_QD];
    Iv x3_eig_D[MAX_X3_EIG], x3_eig_gD[MAX_X3_EIG];
    Iv x3_eig0_gED, x3_eig0_hED;
    Iv x3_qd_ov[MAX_X3_QD], x3_qd2_gEov;
    Iv x3_pde_D[MAX_X3_PDE], x3_pde_gD[MAX_X3_PDE];
    Iv x3_pde_res_inf[MAX_X3_PDE];
} PhaseBRow;

typedef struct {
    int tid, nthreads, N_ov_x, N_ov_y;
    Iv x_lo_L, dx_L, dy_L, tau_out;
    const CertBundle *B;
    const TriGeom *G;
    PhaseBRow *rows;
} PhaseBTask;

static void *phaseB_worker(void *arg) {
    PhaseBTask *T = (PhaseBTask *)arg;
    const CertBundle *B = T->B;
    const TriGeom *G = T->G;
    Iv one = iv_from_int(1), z0 = iv_from_int(0);
    PdeBasis3 *pbm  = (PdeBasis3 *)malloc(sizeof(PdeBasis3));
    PdeBasis3 *pbb  = (PdeBasis3 *)malloc(sizeof(PdeBasis3));
    PdeBasis3 *rpbm = (PdeBasis3 *)malloc(sizeof(PdeBasis3));
    PdeBasis3 *rpbb = (PdeBasis3 *)malloc(sizeof(PdeBasis3));
    PdeBasis2 *pb2m = (PdeBasis2 *)malloc(sizeof(PdeBasis2));
    PdeBasis2 *pb2b = (PdeBasis2 *)malloc(sizeof(PdeBasis2));
    if (!pbm || !pbb || !rpbm || !rpbb || !pb2m || !pb2b) die("malloc failed in phaseB_worker");
    int max_mp = B->x3_pdes[0].M_pde;

    for (int ix = T->tid; ix < T->N_ov_x; ix += T->nthreads) {
        PhaseBRow *R = &T->rows[ix];
        memset(R, 0, sizeof(*R));
        Iv bx = iv_make(iv_add(T->x_lo_L, iv_mul_int(T->dx_L, ix)).lo,
                        iv_add(T->x_lo_L, iv_mul_int(T->dx_L, ix + 1)).hi);
        Iv xm = iv_div_int(iv_add(iv_make(bx.lo, bx.lo), iv_make(bx.hi, bx.hi)), 2);
        Iv hx = iv_sub(iv_make(bx.hi, bx.hi), xm);
        for (int iy = 0; iy < T->N_ov_y; iy++) {
            Iv by = iv_make(iv_mul_int(T->dy_L, iy).lo, iv_mul_int(T->dy_L, iy + 1).hi);
            Iv r2_b = iv_add(iv_sqr(bx), iv_sqr(by));
            if (r2_b.lo > T->tau_out.hi) continue;
            Iv dxb = iv_sub(bx, G->rm);
            Iv num_b = iv_add(iv_sqr(dxb), iv_sqr(by));
            Iv dr_b = iv_sub(one, iv_mul(bx, G->rm)), di_b = iv_mul(by, G->rm);
            Iv tau_m_b = iv_div(num_b, iv_add(iv_sqr(dr_b), iv_sqr(di_b)));
            if (tau_m_b.lo > T->tau_out.hi) continue;

            R->active++;
            Iv ym = iv_div_int(iv_add(iv_make(by.lo, by.lo), iv_make(by.hi, by.hi)), 2);
            Iv hy = iv_sub(iv_make(by.hi, by.hi), ym);

            Jet3 jxm = j3_var_x(xm), jym = j3_var_y(ym);
            Jet3 jxb = j3_var_x(bx), jyb = j3_var_y(by);
            Jet3 rxm, rym, rxb, ryb;
            eval_r3_j3(jxm, jym, G->rm, &rxm, &rym);
            eval_r3_j3(jxb, jyb, G->rm, &rxb, &ryb);

            Jet3 um = j3_add(j3_mul(jxm, jxm), j3_mul(jym, jym));
            Jet3 ub = j3_add(j3_mul(jxb, jxb), j3_mul(jyb, jyb));
            Jet3 rum = j3_add(j3_mul(rxm, rxm), j3_mul(rym, rym));
            Jet3 rub = j3_add(j3_mul(rxb, rxb), j3_mul(ryb, ryb));
            UPre3 upm = pre_u3(um), upb = pre_u3(ub), rupm = pre_u3(rum), rupb = pre_u3(rub);
            ZPre3 zpm = pre_z3(jxm, jym, MAX_M), zpb = pre_z3(jxb, jyb, MAX_M);
            ZPre3 rzpm = pre_z3(rxm, rym, MAX_M), rzpb = pre_z3(rxb, ryb, MAX_M);

            Jet3 j4rm, j4im, j4rb, j4ib;
            eval_jac4_j3(jxm, jym, G->rm, G->omr2_sq, &j4rm, &j4im);
            eval_jac4_j3(jxb, jyb, G->rm, G->omr2_sq, &j4rb, &j4ib);
            Jet3 om_m = j3_add_c(j3_neg(um), one), om_b = j3_add_c(j3_neg(ub), one);
            Jet3 irho_m = j3_scale(j3_mul(om_m, om_m), iv_from_rat(1, 4));
            Jet3 irho_b = j3_scale(j3_mul(om_b, om_b), iv_from_rat(1, 4));
            Iv gfac = iv_div_int(iv_sub(one, iv_make(r2_b.lo < 0 ? 0 : r2_b.lo, r2_b.hi)), 2);

            #define ACCUM_EIG_OV(E_PTR, D_VAR, GD_VAR, NEED_H, GED_VAR, HED_VAR) do { \
                Jet3 fm[MAX_D], fb[MAX_D], frm[MAX_D], frb[MAX_D]; \
                eval_eig_j3((E_PTR), &upm, &zpm, fm); \
                eval_eig_j3((E_PTR), &upb, &zpb, fb); \
                eval_eig_j3((E_PTR), &rupm, &rzpm, frm); \
                eval_eig_j3((E_PTR), &rupb, &rzpb, frb); \
                Iv d2 = z0, gd2 = z0, hd2 = z0; \
                int dd = (E_PTR)->d; \
                for (int k = 0; k < dd; k++) { \
                    Jet3 dm = j3_neg(fm[k]), db = j3_neg(fb[k]); \
                    for (int j = 0; j < dd; j++) { \
                        dm = j3_add(dm, j3_scale(frm[j], (E_PTR)->M3[k][j])); \
                        db = j3_add(db, j3_scale(frb[j], (E_PTR)->M3[k][j])); \
                    } \
                    Iv v, fx, fy, fxx, fxy, fyy; \
                    if (NEED_H) { \
                        j3_enclose_val_grad_hess(dm, db, hx, hy, &v, &fx, &fy, &fxx, &fxy, &fyy); \
                        Iv h2 = iv_add(iv_add(iv_sqr(iv_abs_max(fxx)), iv_sqr(iv_abs_max(fyy))), \
                                       iv_mul_int(iv_sqr(iv_abs_max(fxy)), 2)); \
                        hd2 = iv_add(hd2, h2); \
                    } else { \
                        j3_enclose_val_grad_hess(dm, db, hx, hy, &v, &fx, &fy, NULL, NULL, NULL); \
                    } \
                    d2 = iv_add(d2, iv_sqr(iv_abs_max(v))); \
                    gd2 = iv_add(gd2, iv_add(iv_sqr(iv_abs_max(fx)), iv_sqr(iv_abs_max(fy)))); \
                } \
                Iv dn = iv_sqrt(d2), gEn = iv_sqrt(gd2); \
                upd_max_hi(&(D_VAR), dn); \
                upd_max_hi(&(GD_VAR), iv_mul(gfac, gEn)); \
                if (NEED_H) { upd_max_hi(&(GED_VAR), gEn); upd_max_hi(&(HED_VAR), iv_sqrt(hd2)); } \
            } while (0)

            for (int e = 0; e < B->x1_n_eig; e++)
                ACCUM_EIG_OV(&B->x1_eigs[e], R->x1_eig_D[e], R->x1_eig_gD[e], 0, R->x3_eig0_gED, R->x3_eig0_hED);
            for (int e = 0; e < B->x3_n_eig; e++)
                ACCUM_EIG_OV(&B->x3_eigs[e], R->x3_eig_D[e], R->x3_eig_gD[e], (e == 0), R->x3_eig0_gED, R->x3_eig0_hED);
            #undef ACCUM_EIG_OV

            #define ACCUM_QD_OV(Q_PTR, OV_VAR, NEED_G, GOV_VAR) do { \
                Jet3 qrm[MAX_D], qim[MAX_D], qrb[MAX_D], qib[MAX_D]; \
                Jet3 qrrm[MAX_D], qirm[MAX_D], qrrb[MAX_D], qirb[MAX_D]; \
                eval_qd_j3((Q_PTR), &zpm, qrm, qim); \
                eval_qd_j3((Q_PTR), &zpb, qrb, qib); \
                eval_qd_j3((Q_PTR), &rzpm, qrrm, qirm); \
                eval_qd_j3((Q_PTR), &rzpb, qrrb, qirb); \
                int dd = (Q_PTR)->d; \
                Iv n2 = z0, gn2 = z0; \
                for (int k = 0; k < dd; k++) { \
                    Jet3 prm = j3_add(j3_mul(qrrm[k], j4rm), j3_mul(qirm[k], j4im)); \
                    Jet3 pim = j3_sub(j3_mul(qrrm[k], j4im), j3_mul(qirm[k], j4rm)); \
                    Jet3 prb = j3_add(j3_mul(qrrb[k], j4rb), j3_mul(qirb[k], j4ib)); \
                    Jet3 pib = j3_sub(j3_mul(qrrb[k], j4ib), j3_mul(qirb[k], j4rb)); \
                    Jet3 mqrm = j3_const(z0), mqim = j3_const(z0), mqrb = j3_const(z0), mqib = j3_const(z0); \
                    for (int j = 0; j < dd; j++) { \
                        Iv m = (Q_PTR)->M3[k][j]; \
                        mqrm = j3_add(mqrm, j3_scale(qrm[j], m)); mqim = j3_add(mqim, j3_scale(qim[j], m)); \
                        mqrb = j3_add(mqrb, j3_scale(qrb[j], m)); mqib = j3_add(mqib, j3_scale(qib[j], m)); \
                    } \
                    Jet3 drm = j3_mul(j3_sub(prm, mqrm), irho_m), dim = j3_mul(j3_sub(pim, mqim), irho_m); \
                    Jet3 drb = j3_mul(j3_sub(prb, mqrb), irho_b), dib = j3_mul(j3_sub(pib, mqib), irho_b); \
                    Iv vr, vi, fxr, fyr, fxi, fyi; \
                    if (NEED_G) { \
                        j3_enclose_val_grad_hess(drm, drb, hx, hy, &vr, &fxr, &fyr, NULL, NULL, NULL); \
                        j3_enclose_val_grad_hess(dim, dib, hx, hy, &vi, &fxi, &fyi, NULL, NULL, NULL); \
                        gn2 = iv_add(gn2, iv_add(iv_add(iv_sqr(iv_abs_max(fxr)), iv_sqr(iv_abs_max(fyr))), \
                                                 iv_add(iv_sqr(iv_abs_max(fxi)), iv_sqr(iv_abs_max(fyi))))); \
                    } else { \
                        j3_enclose_val_grad_hess(drm, drb, hx, hy, &vr, NULL, NULL, NULL, NULL, NULL); \
                        j3_enclose_val_grad_hess(dim, dib, hx, hy, &vi, NULL, NULL, NULL, NULL, NULL); \
                    } \
                    n2 = iv_add(n2, iv_add(iv_sqr(iv_abs_max(vr)), iv_sqr(iv_abs_max(vi)))); \
                } \
                upd_max_hi(&(OV_VAR), iv_sqrt(n2)); \
                if (NEED_G) upd_max_hi(&(GOV_VAR), iv_sqrt(gn2)); \
            } while (0)

            for (int q = 0; q < B->x1_n_qd; q++)
                ACCUM_QD_OV(&B->x1_qds[q], R->x1_qd_ov[q], 0, R->x3_qd2_gEov);
            for (int q = 0; q < B->x3_n_qd; q++)
                ACCUM_QD_OV(&B->x3_qds[q], R->x3_qd_ov[q], (q == 2), R->x3_qd2_gEov);
            #undef ACCUM_QD_OV

            /* Build shared Horner-Taylor Jet3 bases ONCE for all 7 X3 PDE channels: */
            build_pde_basis3(&upm,  &zpm,  max_mp, pbm);
            build_pde_basis3(&upb,  &zpb,  max_mp, pbb);
            build_pde_basis3(&rupm, &rzpm, max_mp, rpbm);
            build_pde_basis3(&rupb, &rzpb, max_mp, rpbb);
            for (int ch = 0; ch < B->x3_n_pde; ch++) {
                const PdeFunc *P = &B->x3_pdes[ch];
                Jet3 fm[MAX_D], fb[MAX_D], frm[MAX_D], frb[MAX_D];
                eval_pde_j3_fast(P, pbm,  fm);
                eval_pde_j3_fast(P, pbb,  fb);
                eval_pde_j3_fast(P, rpbm, frm);
                eval_pde_j3_fast(P, rpbb, frb);
                Iv d2 = z0, gd2 = z0;
                for (int k = 0; k < P->d; k++) {
                    Jet3 dm = j3_neg(fm[k]), db = j3_neg(fb[k]);
                    for (int j = 0; j < P->d; j++) {
                        dm = j3_add(dm, j3_scale(frm[j], P->M3[k][j]));
                        db = j3_add(db, j3_scale(frb[j], P->M3[k][j]));
                    }
                    Iv v, fx, fy;
                    j3_enclose_val_grad_hess(dm, db, hx, hy, &v, &fx, &fy, NULL, NULL, NULL);
                    d2 = iv_add(d2, iv_sqr(iv_abs_max(v)));
                    gd2 = iv_add(gd2, iv_add(iv_sqr(iv_abs_max(fx)), iv_sqr(iv_abs_max(fy))));
                }
                upd_max_hi(&R->x3_pde_D[ch], iv_sqrt(d2));
                upd_max_hi(&R->x3_pde_gD[ch], iv_mul(gfac, iv_sqrt(gd2)));
            }

            /* Enclose ||(Delta_0 - lam1) Psi_0 - f_0||_2 on EVERY active L_+ box via fast Jet2 Horner basis: */
            {
                Jet2 x2m = j2_var_x(xm), y2m = j2_var_y(ym);
                Jet2 x2b = j2_var_x(bx), y2b = j2_var_y(by);
                Jet2 u2m = j2_add(j2_mul(x2m, x2m), j2_mul(y2m, y2m));
                Jet2 u2b = j2_add(j2_mul(x2b, x2b), j2_mul(y2b, y2b));
                UPre2 u2pm = pre_u2(u2m), u2pb = pre_u2(u2b);
                ZPre2 z2pm = pre_z2(x2m, y2m, MAX_M + 2), z2pb = pre_z2(x2b, y2b, MAX_M + 2);
                Jet2 p_m[MAX_D], dzr_m[MAX_D], dzi_m[MAX_D], dzzr_m[MAX_D], dzzi_m[MAX_D];
                Jet2 p_b[MAX_D], dzr_b[MAX_D], dzi_b[MAX_D], dzzr_b[MAX_D], dzzi_b[MAX_D];
                eval_eig_j2(&B->x3_eigs[0], u2m, &u2pm, &z2pm, p_m, dzr_m, dzi_m, dzzr_m, dzzi_m);
                eval_eig_j2(&B->x3_eigs[0], u2b, &u2pb, &z2pb, p_b, dzr_b, dzi_b, dzzr_b, dzzi_b);
                Jet2 qr_m[MAX_D], qi_m[MAX_D], qr_b[MAX_D], qi_b[MAX_D];
                eval_qd_j2(&B->x3_qds[2], &z2pm, qr_m, qi_m);
                eval_qd_j2(&B->x3_qds[2], &z2pb, qr_b, qi_b);

                Jet2 om2m = j2_add_c(j2_neg(u2m), one), om2b = j2_add_c(j2_neg(u2b), one);
                Jet2 om2m2 = j2_mul(om2m, om2m), om2b2 = j2_mul(om2b, om2b);
                Jet2 om2m3 = j2_mul(om2m2, om2m), om2b3 = j2_mul(om2b2, om2b);
                Jet2 om2m4 = j2_mul(om2m2, om2m2), om2b4 = j2_mul(om2b2, om2b2);
                Jet2 f2m = j2_scale_int(om2m3, 2), f2b = j2_scale_int(om2b3, 2);
                Jet2 zbrm = x2m, zbim = j2_neg(y2m), zbrb = x2b, zbib = j2_neg(y2b);
                Jet2 covrm[7], covim[7], covrb[7], covib[7];
                for (int i = 0; i < 7; i++) {
                    covrm[i] = j2_sub(j2_mul(om2m4, dzzr_m[i]),
                                      j2_mul(f2m, j2_sub(j2_mul(zbrm, dzr_m[i]), j2_mul(zbim, dzi_m[i]))));
                    covim[i] = j2_sub(j2_mul(om2m4, dzzi_m[i]),
                                      j2_mul(f2m, j2_add(j2_mul(zbrm, dzi_m[i]), j2_mul(zbim, dzr_m[i]))));
                    covrb[i] = j2_sub(j2_mul(om2b4, dzzr_b[i]),
                                      j2_mul(f2b, j2_sub(j2_mul(zbrb, dzr_b[i]), j2_mul(zbib, dzi_b[i]))));
                    covib[i] = j2_sub(j2_mul(om2b4, dzzi_b[i]),
                                      j2_mul(f2b, j2_add(j2_mul(zbrb, dzi_b[i]), j2_mul(zbib, dzr_b[i]))));
                }
                Jet2 f0m[12][7], f0b[12][7];
                for (int a = 0; a < 12; a++) {
                    for (int i = 0; i < 7; i++) {
                        f0m[a][i] = j2_div_int(j2_add(j2_mul(qr_m[a], covrm[i]), j2_mul(qi_m[a], covim[i])), 2);
                        f0b[a][i] = j2_div_int(j2_add(j2_mul(qr_b[a], covrb[i]), j2_mul(qi_b[a], covib[i])), 2);
                    }
                }
                build_pde_basis2(&u2pm, &z2pm, max_mp, pb2m);
                build_pde_basis2(&u2pb, &z2pb, max_mp, pb2b);
                for (int ch = 0; ch < B->x3_n_pde; ch++) {
                    const PdeFunc *P = &B->x3_pdes[ch];
                    const SparseTensor3 *C = &B->x3_C[ch];
                    Jet2 Lm[MAX_D], Lb[MAX_D], fem[MAX_D], feb[MAX_D];
                    eval_pde_L_j2_fast(P, pb2m, Lm);
                    eval_pde_L_j2_fast(P, pb2b, Lb);
                    for (int j = 0; j < P->d; j++) { fem[j] = j2_const(z0); feb[j] = j2_const(z0); }
                    for (int k = 0; k < C->nnz; k++) {
                        int a = C->a_idx[k], i = C->i_idx[k], j = C->j_idx[k];
                        fem[j] = j2_add(fem[j], j2_scale(f0m[a][i], C->val[k]));
                        feb[j] = j2_add(feb[j], j2_scale(f0b[a][i], C->val[k]));
                    }
                    Iv r2_sum = z0;
                    for (int j = 0; j < P->d; j++) {
                        Jet2 dm = j2_sub(Lm[j], fem[j]), db = j2_sub(Lb[j], feb[j]);
                        Iv dj = j2_box_enclose(dm, db, hx, hy);
                        r2_sum = iv_add(r2_sum, iv_sqr(iv_abs_max(dj)));
                    }
                    upd_max_hi(&R->x3_pde_res_inf[ch], iv_sqrt(r2_sum));
                }
            }
        }
    }
    free(pbm); free(pbb); free(rpbm); free(rpbb); free(pb2m); free(pb2b);
    return NULL;
}

typedef struct {
    Iv totals[N_PHASEC_INTS];
    Iv x1_qd_Linf[MAX_X1_QD], x3_qd_Linf[MAX_X3_QD];
    Iv x1_Fphi_dev, x3_Fphi_dev;
    Iv x3_phi1_dz_inf, x3_phi1_dzz_inf;
    Iv x3_pde_res_inf[MAX_X3_PDE], x3_pde_val_inf[MAX_X3_PDE];
    int has_sample[4];
    Iv sample_vals[4][6];
} PhaseCRow;

typedef struct {
    int tid, nthreads, N_quad;
    int sample_sv[4][2];
    const CertBundle *B;
    const TriGeom *G;
    PhaseCRow *rows;
} PhaseCTask;

static void *phaseC_worker(void *arg) {
    PhaseCTask *T = (PhaseCTask *)arg;
    const CertBundle *B = T->B;
    const TriGeom *G = T->G;
    PhaseCEval *ev_m = (PhaseCEval *)malloc(sizeof(PhaseCEval));
    PhaseCEval *ev_b = (PhaseCEval *)malloc(sizeof(PhaseCEval));
    if (!ev_m || !ev_b) die("malloc failed in phaseC_worker");

    for (int is = T->tid; is < T->N_quad; is += T->nthreads) {
        PhaseCRow *R = &T->rows[is];
        memset(R, 0, sizeof(*R));
        Iv s_lo = iv_from_rat(is, T->N_quad), s_hi = iv_from_rat(is + 1, T->N_quad);
        Iv s_iv = iv_make(s_lo.lo, s_hi.hi);
        Iv sm = iv_from_rat(2 * is + 1, 2 * T->N_quad);
        Iv hs = iv_from_rat(1, 2 * T->N_quad);
        for (int iv_i = 0; iv_i < T->N_quad; iv_i++) {
            Iv v_lo = iv_from_rat(iv_i, T->N_quad), v_hi = iv_from_rat(iv_i + 1, T->N_quad);
            Iv v_iv = iv_make(v_lo.lo, v_hi.hi);
            Iv vm = iv_from_rat(2 * iv_i + 1, 2 * T->N_quad);
            Iv hv = iv_from_rat(1, 2 * T->N_quad);
            Iv area4, hs2_3, hv2_3, mix;
            cell_rule_consts(T->N_quad, &area4, &hs2_3, &hv2_3, &mix);

            eval_phaseC_sv_j2(j2_var_x(sm), j2_var_y(vm), B, G, ev_m);
            eval_phaseC_sv_j2(j2_var_x(s_iv), j2_var_y(v_iv), B, G, ev_b);

            for (int k = 0; k < N_PHASEC_INTS; k++)
                R->totals[k] = iv_add(R->totals[k], j2_quad_cell(ev_m->ints[k], ev_b->ints[k], area4, hs2_3, hv2_3, mix));

            for (int q = 0; q < B->x1_n_qd; q++) {
                Iv r = j2_box_enclose(ev_m->x1_qd_norm2[q], ev_b->x1_qd_norm2[q], hs, hv);
                if (r.hi > 0) upd_max_hi(&R->x1_qd_Linf[q], iv_sqrt(iv_make(0, r.hi)));
            }
            {
                Iv f_enc = j2_box_enclose(ev_m->x1_Fphi, ev_b->x1_Fphi, hs, hv);
                upd_max_hi(&R->x1_Fphi_dev, iv_abs_max(iv_sub(f_enc, G->inv_52pi)));
            }
            for (int q = 0; q < B->x3_n_qd; q++) {
                Iv r = j2_box_enclose(ev_m->x3_qd_norm2[q], ev_b->x3_qd_norm2[q], hs, hv);
                if (r.hi > 0) upd_max_hi(&R->x3_qd_Linf[q], iv_sqrt(iv_make(0, r.hi)));
            }
            {
                Iv f_enc = j2_box_enclose(ev_m->x3_Fphi, ev_b->x3_Fphi, hs, hv);
                upd_max_hi(&R->x3_Fphi_dev, iv_abs_max(iv_sub(f_enc, G->inv_52pi)));
                Iv dz2 = j2_box_enclose(ev_m->x3_phi1_dz2, ev_b->x3_phi1_dz2, hs, hv);
                if (dz2.hi > 0) upd_max_hi(&R->x3_phi1_dz_inf, iv_sqrt(iv_make(0, dz2.hi)));
                Iv dzz2 = j2_box_enclose(ev_m->x3_phi1_dzz2, ev_b->x3_phi1_dzz2, hs, hv);
                if (dzz2.hi > 0) upd_max_hi(&R->x3_phi1_dzz_inf, iv_sqrt(iv_make(0, dzz2.hi)));
            }
            for (int c = 0; c < B->x3_n_pde; c++) {
                Iv r2_sum = iv_from_int(0);
                for (int j = 0; j < B->x3_pdes[c].d; j++) {
                    Iv dj = j2_box_enclose(ev_m->x3_pde_diff[c][j], ev_b->x3_pde_diff[c][j], hs, hv);
                    r2_sum = iv_add(r2_sum, iv_sqr(iv_abs_max(dj)));
                }
                upd_max_hi(&R->x3_pde_res_inf[c], iv_sqrt(r2_sum));
                Iv v2 = j2_box_enclose(ev_m->x3_pde_val2[c], ev_b->x3_pde_val2[c], hs, hv);
                if (v2.hi > 0) upd_max_hi(&R->x3_pde_val_inf[c], iv_sqrt(iv_make(0, v2.hi)));
            }
            for (int sp = 0; sp < 4; sp++) {
                if (is == T->sample_sv[sp][0] && iv_i == T->sample_sv[sp][1]) {
                    R->has_sample[sp] = 1;
                    R->sample_vals[sp][0] = ev_m->ints[0].c00;
                    R->sample_vals[sp][1] = ev_m->ints[22].c00;
                    R->sample_vals[sp][2] = ev_m->ints[28].c00;
                    R->sample_vals[sp][3] = ev_m->ints[41].c00;
                    R->sample_vals[sp][4] = ev_m->ints[48].c00;
                    R->sample_vals[sp][5] = ev_m->ints[51].c00;
                }
            }
        }
    }
    free(ev_m); free(ev_b);
    return NULL;
}

/* ========================================================================= */
/* MAIN                                                                      */
/* ========================================================================= */

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--self-test") == 0) return cell_rule_self_test(36) && cell_rule_self_test(6) ? 0 : 3;
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <cert_txt> [N_pou] [N_ov_x] [N_ov_y] [N_quad]\n", argv[0]);
        return 1;
    }
    int N_pou  = (argc >= 3) ? atoi(argv[2]) : 80;
    int N_ov_x = (argc >= 4) ? atoi(argv[3]) : 160;
    int N_ov_y = (argc >= 5) ? atoi(argv[4]) : 190;
    int N_quad = (argc >= 6) ? atoi(argv[5]) : 36;
    if (!cell_rule_self_test(N_quad)) die("per-cell rule self-test failed");

    FILE *fp = fopen(argv[1], "r");
    if (!fp) die("cannot open input cert_txt file");

    expect_tag(fp, "HURWITZ14_CERT_V1");
    Iv inv_52pi = read_iv_pair(fp);

    TriGeom G;
    init_geom(&G, inv_52pi);

    static CertBundle B;
    expect_tag(fp, "SURFACE_X1");
    B.x1_n_eig = read_int(fp);
    B.x1_n_qd  = read_int(fp);
    B.x1_n_res = read_int(fp);
    if (B.x1_n_eig != 8 || B.x1_n_qd != 6 || B.x1_n_res != 13) die("unexpected X1 counts");
    for (int e = 0; e < B.x1_n_eig; e++) read_eig(fp, &B.x1_eigs[e]);
    for (int q = 0; q < B.x1_n_qd; q++)  read_qd(fp, &B.x1_qds[q]);
    for (int q = 0; q < 4; q++)          read_tensor3(fp, &B.x1_W[q]);
    for (int r = 0; r < B.x1_n_res; r++) {
        B.x1_res_qidx[r] = read_int(fp);
        B.x1_res_eidx[r] = read_int(fp);
        read_tensor3(fp, &B.x1_C[r]);
    }

    expect_tag(fp, "SURFACE_X3");
    B.x3_n_eig = read_int(fp);
    B.x3_n_qd  = read_int(fp);
    B.x3_n_pde = read_int(fp);
    if (B.x3_n_eig != 2 || B.x3_n_qd != 3 || B.x3_n_pde != 7) die("unexpected X3 counts");
    for (int e = 0; e < B.x3_n_eig; e++) read_eig(fp, &B.x3_eigs[e]);
    for (int q = 0; q < B.x3_n_qd; q++)  read_qd(fp, &B.x3_qds[q]);
    for (int q = 0; q < 2; q++)          read_tensor3(fp, &B.x3_W[q]);
    for (int c = 0; c < B.x3_n_pde; c++) read_tensor3(fp, &B.x3_C[c]);
    for (int c = 0; c < B.x3_n_pde; c++) read_pde(fp, &B.x3_pdes[c], B.x3_eigs[0].lam);
    expect_tag(fp, "END_CERT");
    fclose(fp);

    Iv one = iv_from_int(1), z0 = iv_from_int(0);
    Iv tau_in = iv_from_rat(10, 100), tau_out = iv_from_rat(14, 100);

    /* ===================================================================== */
    /* PHASE A: 3-Chart Partition of Unity on T_{2,3,7}                      */
    /* ===================================================================== */
    Iv max_tau0 = z0, min_tau_other = iv_from_int(10);
    Iv sum_grad0_chi = z0, sum_lap0_chi = z0, sum_gradE_chi = z0, sum_hessE_chi = z0;
    Iv mwx[7], mwy[7];
    for (int k = 0; k < 7; k++) { mwx[k] = iv_mul(G.rm, G.cs7[k]); mwy[k] = iv_mul(G.rm, G.sn7[k]); }

    for (int is = 0; is < N_pou; is++) {
        Iv s_iv = iv_make(iv_from_rat(is, N_pou).lo, iv_from_rat(is + 1, N_pou).hi);
        Iv m_iv = iv_mul(s_iv, G.t_pi7);
        Iv q2 = iv_add(one, iv_sqr(m_iv));
        Iv rad = iv_sqrt(iv_sub(one, iv_mul(iv_sqr(G.rm), q2)));
        Iv xm = iv_div(iv_sub(one, rad), iv_mul(G.rm, q2));
        for (int iv_i = 0; iv_i < N_pou; iv_i++) {
            Iv v_iv = iv_make(iv_from_rat(iv_i, N_pou).lo, iv_from_rat(iv_i + 1, N_pou).hi);
            Iv x_iv = iv_mul(v_iv, xm), y_iv = iv_mul(m_iv, x_iv);
            Jet2 jx = j2_var_x(x_iv), jy = j2_var_y(y_iv);
            Iv r2 = iv_add(iv_sqr(x_iv), iv_sqr(y_iv));
            upd_max_hi(&max_tau0, r2);
            for (int k = 2; k < 7; k++) {
                Jet2 tk = tau_j2(jx, jy, mwx[k], mwy[k]);
                upd_min_lo(&min_tau_other, tk.c00);
            }
            Jet2 psi1 = psi_quintic_j2(tau_j2(jx, jy, mwx[0], mwy[0]), tau_in, tau_out);
            Jet2 psi2 = psi_quintic_j2(tau_j2(jx, jy, mwx[1], mwy[1]), tau_in, tau_out);
            Jet2 denom = j2_add_c(j2_add(psi1, psi2), one);
            Jet2 chi[2];
            chi[0] = j2_div(psi1, denom);
            chi[1] = j2_div(psi2, denom);
            Iv fac_g = iv_div_int(iv_sub(one, r2), 2);
            Iv fac_l = iv_sqr(fac_g);
            Iv sg0 = z0, sl0 = z0, sge = z0, she = z0;
            for (int j = 0; j < 2; j++) {
                Iv gx = iv_abs_max(chi[j].c10), gy = iv_abs_max(chi[j].c01);
                Iv gE = iv_sqrt(iv_add(iv_sqr(gx), iv_sqr(gy)));
                Iv lapE = iv_abs_max(iv_mul_int(iv_add(chi[j].c20, chi[j].c02), 2));
                Iv fxx = iv_abs_max(iv_mul_int(chi[j].c20, 2));
                Iv fxy = iv_abs_max(chi[j].c11);
                Iv fyy = iv_abs_max(iv_mul_int(chi[j].c02, 2));
                Iv hE = iv_sqrt(iv_add(iv_add(iv_sqr(fxx), iv_sqr(fyy)), iv_mul_int(iv_sqr(fxy), 2)));
                sge = iv_add(sge, gE);
                sg0 = iv_add(sg0, iv_mul(fac_g, gE));
                sl0 = iv_add(sl0, iv_mul(fac_l, lapE));
                she = iv_add(she, hE);
            }
            upd_max_hi(&sum_grad0_chi, sg0);
            upd_max_hi(&sum_lap0_chi,  sl0);
            upd_max_hi(&sum_gradE_chi, sge);
            upd_max_hi(&sum_hessE_chi, she);
        }
    }
    if (max_tau0.hi >= tau_in.lo) die("Phase A: max_tau0 >= tau_in");
    if (min_tau_other.lo <= tau_out.hi) die("Phase A: min_tau_other <= tau_out");

    /* ===================================================================== */
    /* PHASE B: Single Half-Lens L_+ Jet3 Overlap Bounds                     */
    /* ===================================================================== */
    Iv r_out = iv_sqrt(tau_out);
    Iv x_lo_L = iv_sub(G.rm, r_out);
    /* Wait: on L_+ = B(0, r_out) cap B(m0, r_out) cap {y >= 0}, x in [x_min, r_out], y in [0, y_max]:
     * Hyperbolic distance tau(z, rm) <= tau_out => on real axis, (rm - x)/(1 - rm x) <= r_out => x >= (rm - r_out)/(1 - rm r_out)! */
    x_lo_L = iv_div(iv_sub(G.rm, r_out), iv_sub(one, iv_mul(G.rm, r_out)));
    Iv x_hi_L = r_out;
    /* Max y on L_+ occurs at the circle intersection x = rm / (1 + sqrt(1 - rm^2))? Conservatively y_hi = r_out! */
    /* Better: at x = tanh(a/2) = r_M, |r_M + i y|^2 = tau_out => y_max = sqrt(tau_out - r_M^2)! Wait: check symmetry!
     * Since tau(z, 0) = |z|^2 <= 0.14 and tau(z, rm) <= 0.14, on the perpendicular bisector Re(z) = r_M? No, geodesic bisector
     * bends slightly left of r_M, so x_min < r_M, and max y is strictly <= r_out. Use [x_lo_L, r_out] x [0, r_out],
     * skipping any box wholly outside either disk! (Exact same rigorous enclosure!) */
    Iv dx_L = iv_div_int(iv_sub(x_hi_L, x_lo_L), N_ov_x);
    Iv dy_L = iv_div_int(r_out, N_ov_y);

    Iv x1_eig_D[MAX_X1_EIG], x1_eig_gD[MAX_X1_EIG];
    Iv x1_qd_ov[MAX_X1_QD];
    Iv x3_eig_D[MAX_X3_EIG], x3_eig_gD[MAX_X3_EIG];
    Iv x3_eig0_gED = z0, x3_eig0_hED = z0;
    Iv x3_qd_ov[MAX_X3_QD], x3_qd2_gEov = z0;
    Iv x3_pde_D[MAX_X3_PDE], x3_pde_gD[MAX_X3_PDE];
    Iv x3_pde_res_inf[MAX_X3_PDE], x3_pde_val_inf[MAX_X3_PDE];
    for (int i = 0; i < MAX_X1_EIG; i++) { x1_eig_D[i] = z0; x1_eig_gD[i] = z0; }
    for (int i = 0; i < MAX_X1_QD; i++)  { x1_qd_ov[i] = z0; }
    for (int i = 0; i < MAX_X3_EIG; i++) { x3_eig_D[i] = z0; x3_eig_gD[i] = z0; }
    for (int i = 0; i < MAX_X3_QD; i++)  { x3_qd_ov[i] = z0; }
    for (int i = 0; i < MAX_X3_PDE; i++) { x3_pde_D[i] = z0; x3_pde_gD[i] = z0; x3_pde_res_inf[i] = z0; x3_pde_val_inf[i] = z0; }

    int active_L_boxes = 0;
    {
        int nt = (N_ov_x < NUM_THREADS) ? N_ov_x : NUM_THREADS;
        PhaseBRow *brows = (PhaseBRow *)calloc((size_t)N_ov_x, sizeof(PhaseBRow));
        if (!brows) die("calloc failed for PhaseBRow");
        pthread_t th[NUM_THREADS];
        PhaseBTask tasks[NUM_THREADS];
        for (int t = 0; t < nt; t++) {
            tasks[t].tid = t; tasks[t].nthreads = nt;
            tasks[t].N_ov_x = N_ov_x; tasks[t].N_ov_y = N_ov_y;
            tasks[t].x_lo_L = x_lo_L; tasks[t].dx_L = dx_L; tasks[t].dy_L = dy_L;
            tasks[t].tau_out = tau_out; tasks[t].B = &B; tasks[t].G = &G;
            tasks[t].rows = brows;
            if (pthread_create(&th[t], NULL, phaseB_worker, &tasks[t]) != 0) die("pthread_create B failed");
        }
        for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
        for (int ix = 0; ix < N_ov_x; ix++) {
            active_L_boxes += brows[ix].active;
            for (int e = 0; e < B.x1_n_eig; e++) {
                upd_max_hi(&x1_eig_D[e], brows[ix].x1_eig_D[e]);
                upd_max_hi(&x1_eig_gD[e], brows[ix].x1_eig_gD[e]);
            }
            for (int q = 0; q < B.x1_n_qd; q++) upd_max_hi(&x1_qd_ov[q], brows[ix].x1_qd_ov[q]);
            for (int e = 0; e < B.x3_n_eig; e++) {
                upd_max_hi(&x3_eig_D[e], brows[ix].x3_eig_D[e]);
                upd_max_hi(&x3_eig_gD[e], brows[ix].x3_eig_gD[e]);
            }
            upd_max_hi(&x3_eig0_gED, brows[ix].x3_eig0_gED);
            upd_max_hi(&x3_eig0_hED, brows[ix].x3_eig0_hED);
            for (int q = 0; q < B.x3_n_qd; q++) upd_max_hi(&x3_qd_ov[q], brows[ix].x3_qd_ov[q]);
            upd_max_hi(&x3_qd2_gEov, brows[ix].x3_qd2_gEov);
            for (int ch = 0; ch < B.x3_n_pde; ch++) {
                upd_max_hi(&x3_pde_D[ch], brows[ix].x3_pde_D[ch]);
                upd_max_hi(&x3_pde_gD[ch], brows[ix].x3_pde_gD[ch]);
                upd_max_hi(&x3_pde_res_inf[ch], brows[ix].x3_pde_res_inf[ch]);
            }
        }
        free(brows);
    }

    /* ===================================================================== */
    /* PHASE C: Jet2 Midpoint Quadrature + Pointwise Enclosures on T_{2,3,7} */
    /* ===================================================================== */
    Iv totals[N_PHASEC_INTS];
    for (int k = 0; k < N_PHASEC_INTS; k++) totals[k] = z0;
    Iv x1_qd_Linf[MAX_X1_QD], x3_qd_Linf[MAX_X3_QD];
    for (int q = 0; q < MAX_X1_QD; q++) x1_qd_Linf[q] = z0;
    for (int q = 0; q < MAX_X3_QD; q++) x3_qd_Linf[q] = z0;
    Iv x1_Fphi_dev = z0, x3_Fphi_dev = z0;
    Iv x3_phi1_dz_inf = z0, x3_phi1_dzz_inf = z0;

    /* Sample midpoint evaluations for independent Python mpmath.iv cross-check: */
    int sample_sv[4][2] = {{N_quad / 4, N_quad / 4}, {N_quad / 4, (3 * N_quad) / 4},
                           {(3 * N_quad) / 4, N_quad / 4}, {(3 * N_quad) / 4, (3 * N_quad) / 4}};
    Iv sample_vals[4][6]; /* 6 key integrands at 4 sample midpoints */
    for (int s = 0; s < 4; s++) for (int k = 0; k < 6; k++) sample_vals[s][k] = z0;

    {
        int nt = (N_quad < NUM_THREADS) ? N_quad : NUM_THREADS;
        PhaseCRow *crows = (PhaseCRow *)calloc((size_t)N_quad, sizeof(PhaseCRow));
        if (!crows) die("calloc failed for PhaseCRow");
        pthread_t th[NUM_THREADS];
        PhaseCTask tasks[NUM_THREADS];
        for (int t = 0; t < nt; t++) {
            tasks[t].tid = t; tasks[t].nthreads = nt; tasks[t].N_quad = N_quad;
            memcpy(tasks[t].sample_sv, sample_sv, sizeof(sample_sv));
            tasks[t].B = &B; tasks[t].G = &G; tasks[t].rows = crows;
            if (pthread_create(&th[t], NULL, phaseC_worker, &tasks[t]) != 0) die("pthread_create C failed");
        }
        for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
        for (int is = 0; is < N_quad; is++) {
            for (int k = 0; k < N_PHASEC_INTS; k++)
                totals[k] = iv_add(totals[k], crows[is].totals[k]);
            for (int q = 0; q < B.x1_n_qd; q++) upd_max_hi(&x1_qd_Linf[q], crows[is].x1_qd_Linf[q]);
            upd_max_hi(&x1_Fphi_dev, crows[is].x1_Fphi_dev);
            for (int q = 0; q < B.x3_n_qd; q++) upd_max_hi(&x3_qd_Linf[q], crows[is].x3_qd_Linf[q]);
            upd_max_hi(&x3_Fphi_dev, crows[is].x3_Fphi_dev);
            upd_max_hi(&x3_phi1_dz_inf, crows[is].x3_phi1_dz_inf);
            upd_max_hi(&x3_phi1_dzz_inf, crows[is].x3_phi1_dzz_inf);
            for (int c = 0; c < B.x3_n_pde; c++) {
                upd_max_hi(&x3_pde_res_inf[c], crows[is].x3_pde_res_inf[c]);
                upd_max_hi(&x3_pde_val_inf[c], crows[is].x3_pde_val_inf[c]);
            }
            for (int sp = 0; sp < 4; sp++) {
                if (crows[is].has_sample[sp]) {
                    for (int k = 0; k < 6; k++) sample_vals[sp][k] = crows[is].sample_vals[sp][k];
                }
            }
        }
        free(crows);
    }

    /* ===================================================================== */
    /* JSON OUTPUT (Exact Scaled __int128 Intervals)                         */
    /* ===================================================================== */
    printf("{\n");
    printf("  \"shift\": %d,\n", SHIFT);
    printf("  \"N_pou\": %d, \"N_ov_x\": %d, \"N_ov_y\": %d, \"N_quad\": %d, \"active_L_boxes\": %d,\n",
           N_pou, N_ov_x, N_ov_y, N_quad, active_L_boxes);
    print_iv_json("eta", G.eta, 1);
    print_iv_json("rm", G.rm, 1);
    print_iv_json("max_tau0", max_tau0, 1);
    print_iv_json("min_tau_other", min_tau_other, 1);
    print_iv_json("sum_grad0_chi", sum_grad0_chi, 1);
    print_iv_json("sum_lap0_chi", sum_lap0_chi, 1);
    print_iv_json("sum_gradE_chi", sum_gradE_chi, 1);
    print_iv_json("sum_hessE_chi", sum_hessE_chi, 1);

    print_iv_arr_json("x1_eig_D", x1_eig_D, B.x1_n_eig, 1);
    print_iv_arr_json("x1_eig_gD", x1_eig_gD, B.x1_n_eig, 1);
    print_iv_arr_json("x1_qd_ov", x1_qd_ov, B.x1_n_qd, 1);
    print_iv_arr_json("x1_qd_Linf", x1_qd_Linf, B.x1_n_qd, 1);
    print_iv_json("x1_Fphi_dev", x1_Fphi_dev, 1);

    print_iv_arr_json("x3_eig_D", x3_eig_D, B.x3_n_eig, 1);
    print_iv_arr_json("x3_eig_gD", x3_eig_gD, B.x3_n_eig, 1);
    print_iv_json("x3_eig0_gED", x3_eig0_gED, 1);
    print_iv_json("x3_eig0_hED", x3_eig0_hED, 1);
    print_iv_arr_json("x3_qd_ov", x3_qd_ov, B.x3_n_qd, 1);
    print_iv_json("x3_qd2_gEov", x3_qd2_gEov, 1);
    print_iv_arr_json("x3_qd_Linf", x3_qd_Linf, B.x3_n_qd, 1);
    print_iv_json("x3_Fphi_dev", x3_Fphi_dev, 1);
    print_iv_json("x3_phi1_dz_inf", x3_phi1_dz_inf, 1);
    print_iv_json("x3_phi1_dzz_inf", x3_phi1_dzz_inf, 1);
    print_iv_arr_json("x3_pde_D", x3_pde_D, B.x3_n_pde, 1);
    print_iv_arr_json("x3_pde_gD", x3_pde_gD, B.x3_n_pde, 1);
    print_iv_arr_json("x3_pde_res_inf", x3_pde_res_inf, B.x3_n_pde, 1);
    print_iv_arr_json("x3_pde_val_inf", x3_pde_val_inf, B.x3_n_pde, 1);

    print_iv_arr_json("totals", totals, N_PHASEC_INTS, 1);
    printf("  \"samples\": [\n");
    for (int s = 0; s < 4; s++) {
        printf("    {\"is\": %d, \"iv\": %d, \"vals\": [", sample_sv[s][0], sample_sv[s][1]);
        for (int k = 0; k < 6; k++) {
            printf("[\""); print_i128(sample_vals[s][k].lo); printf("\", \""); print_i128(sample_vals[s][k].hi);
            printf("\"]%s", (k + 1 < 6) ? ", " : "");
        }
        printf("]}%s\n", (s + 1 < 4) ? "," : "");
    }
    printf("  ]\n}\n");
    return 0;
}
