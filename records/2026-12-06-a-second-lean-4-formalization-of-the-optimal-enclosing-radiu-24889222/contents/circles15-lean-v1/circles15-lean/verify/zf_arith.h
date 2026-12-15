/*
 * zf_arith.h — Pure-integer (zero-FP, zero-libm) C99 / C++17 header-only library
 * for exact 128-bit / 256-bit arithmetic, strictly outward-rounded rational
 * interval arithmetic, Q60/Q30 outward formatting, and domain-conservation assertions.
 *
 * Compiles cleanly with:
 *   cc  -std=c99   -Wall -Wextra -Werror -fsanitize=address,undefined
 *   c++ -std=c++17 -Wall -Wextra -Werror -fsanitize=address,undefined
 *
 * Override ZF_SHIFT (default 56, valid range [1, 62]) before including if needed.
 * Define ZF_NO_SHORT_NAMES before including to suppress short type aliases
 * (i128, u128, u256, Iv).
 */
#ifndef ENGINE_KIT_ZF_ARITH_H
#define ENGINE_KIT_ZF_ARITH_H

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#ifdef __cplusplus
extern "C" {
#endif

__extension__ typedef __int128 zf_i128;
__extension__ typedef unsigned __int128 zf_u128;

typedef struct {
    zf_u128 lo;
    zf_u128 hi;
} zf_u256;

typedef struct {
    zf_i128 lo;
    zf_i128 hi;
} zf_iv;

#ifndef ZF_NO_SHORT_NAMES
typedef zf_i128 i128;
typedef zf_u128 u128;
typedef zf_u256 u256;
typedef zf_iv Iv;
#endif

#ifndef ZF_SHIFT
#define ZF_SHIFT 56U
#endif

#define ZF_SCALE_U128    ((zf_u128)1U << (ZF_SHIFT))
#define ZF_SCALE         ((zf_i128)ZF_SCALE_U128)
#define ZF_MAX_SAFE_U128 ((zf_u128)1U << 118U)
#define ZF_MAX_SAFE_I128 ((zf_i128)ZF_MAX_SAFE_U128)
#define ZF_I128_MAX_U128 ((((zf_u128)1U) << 127U) - (zf_u128)1U)
#define ZF_I128_MAX      ((zf_i128)ZF_I128_MAX_U128)
#define ZF_I128_MIN      (-(ZF_I128_MAX) - (zf_i128)1)
#define ZF_U128_MAX      (~(zf_u128)0U)

#define ZF_Q30_SHIFT 30U
#define ZF_Q30_ONE   (1ULL << ZF_Q30_SHIFT)
#define ZF_Q30_MASK  (ZF_Q30_ONE - 1ULL)

/* ============================================================================
 * Failure / Assertion Macros (never compiled out by NDEBUG)
 * ============================================================================ */

static inline void zf_die_at(const char *file, int line, const char *msg) {
    fprintf(stderr, "ZEROFLOAT ASSERTION FAILED [%s:%d]: %s\n", file, line, msg);
    exit(1);
}

#define ZF_DIE(msg) zf_die_at(__FILE__, __LINE__, (msg))

#define ZF_ASSERT(cond, msg) \
    do { \
        if (!(cond)) { \
            zf_die_at(__FILE__, __LINE__, (msg)); \
        } \
    } while (0)

/* ============================================================================
 * Exact 256-bit Unsigned Integer Arithmetic (u256)
 * ============================================================================ */

static inline zf_u256 u256_make(zf_u128 hi, zf_u128 lo) {
    zf_u256 r;
    r.lo = lo;
    r.hi = hi;
    return r;
}

static inline zf_u256 u256_zero(void) {
    return u256_make((zf_u128)0U, (zf_u128)0U);
}

static inline zf_u256 u256_from_u64(uint64_t x) {
    return u256_make((zf_u128)0U, (zf_u128)x);
}

static inline zf_u256 u256_from_u128(zf_u128 x) {
    return u256_make((zf_u128)0U, x);
}

static inline int u256_is_zero(zf_u256 a) {
    return (a.lo == 0U) && (a.hi == 0U);
}

static inline int u256_eq(zf_u256 a, zf_u256 b) {
    return (a.lo == b.lo) && (a.hi == b.hi);
}

static inline int u256_cmp(zf_u256 a, zf_u256 b) {
    if (a.hi != b.hi) return (a.hi < b.hi) ? -1 : 1;
    if (a.lo != b.lo) return (a.lo < b.lo) ? -1 : 1;
    return 0;
}

static inline zf_u256 u256_add(zf_u256 a, zf_u256 b) {
    zf_u128 lo = a.lo + b.lo;
    zf_u128 carry = (lo < a.lo) ? (zf_u128)1U : (zf_u128)0U;
    zf_u128 hi = a.hi + b.hi + carry;
    return u256_make(hi, lo);
}

static inline zf_u256 u256_add_checked(zf_u256 a, zf_u256 b) {
    zf_u128 lo = a.lo + b.lo;
    zf_u128 carry = (lo < a.lo) ? (zf_u128)1U : (zf_u128)0U;
    ZF_ASSERT(a.hi <= ZF_U128_MAX - b.hi, "u256 addition overflow");
    zf_u128 hi1 = a.hi + b.hi;
    ZF_ASSERT(hi1 <= ZF_U128_MAX - carry, "u256 addition carry overflow");
    return u256_make(hi1 + carry, lo);
}

static inline zf_u256 u256_sub(zf_u256 a, zf_u256 b) {
    ZF_ASSERT(u256_cmp(a, b) >= 0, "u256 subtraction underflow");
    zf_u128 borrow = (a.lo < b.lo) ? (zf_u128)1U : (zf_u128)0U;
    zf_u128 lo = a.lo - b.lo;
    zf_u128 hi = a.hi - b.hi - borrow;
    return u256_make(hi, lo);
}

static inline zf_u256 u256_shl(zf_u256 a, unsigned int k) {
    if (k == 0U) return a;
    if (k >= 256U) return u256_zero();
    if (k >= 128U) {
        return u256_make(a.lo << (k - 128U), (zf_u128)0U);
    }
    zf_u128 hi = (a.hi << k) | (a.lo >> (128U - k));
    zf_u128 lo = a.lo << k;
    return u256_make(hi, lo);
}

static inline zf_u256 u256_shr(zf_u256 a, unsigned int k) {
    if (k == 0U) return a;
    if (k >= 256U) return u256_zero();
    if (k >= 128U) {
        return u256_make((zf_u128)0U, a.hi >> (k - 128U));
    }
    zf_u128 lo = (a.lo >> k) | (a.hi << (128U - k));
    zf_u128 hi = a.hi >> k;
    return u256_make(hi, lo);
}

static inline zf_u256 u128_mul_u256(zf_u128 a, zf_u128 b) {
    uint64_t a0 = (uint64_t)a;
    uint64_t a1 = (uint64_t)(a >> 64U);
    uint64_t b0 = (uint64_t)b;
    uint64_t b1 = (uint64_t)(b >> 64U);

    zf_u128 p00 = (zf_u128)a0 * (zf_u128)b0;
    zf_u128 p01 = (zf_u128)a0 * (zf_u128)b1;
    zf_u128 p10 = (zf_u128)a1 * (zf_u128)b0;
    zf_u128 p11 = (zf_u128)a1 * (zf_u128)b1;

    zf_u128 mid = (p00 >> 64U) + (zf_u128)(uint64_t)p01 + (zf_u128)(uint64_t)p10;
    zf_u128 lo = ((zf_u128)(uint64_t)p00) | (mid << 64U);
    zf_u128 hi = p11 + (p01 >> 64U) + (p10 >> 64U) + (mid >> 64U);
    return u256_make(hi, lo);
}

static inline zf_u256 u256_mul_u64(zf_u256 a, uint64_t b) {
    zf_u256 lo_prod = u128_mul_u256(a.lo, (zf_u128)b);
    zf_u256 hi_prod = u128_mul_u256(a.hi, (zf_u128)b);
    ZF_ASSERT(hi_prod.hi == 0U, "u256_mul_u64 overflow");
    ZF_ASSERT(hi_prod.lo <= ZF_U128_MAX - lo_prod.hi, "u256_mul_u64 carry overflow");
    return u256_make(hi_prod.lo + lo_prod.hi, lo_prod.lo);
}

static inline zf_u256 u256_mul(zf_u256 a, zf_u256 b) {
    if (a.hi != 0U && b.hi != 0U) {
        ZF_DIE("u256_mul overflow (both hi limbs nonzero)");
    }
    zf_u256 p_ll = u128_mul_u256(a.lo, b.lo);
    zf_u256 p_hl = u128_mul_u256(a.hi, b.lo);
    zf_u256 p_lh = u128_mul_u256(a.lo, b.hi);
    ZF_ASSERT(p_hl.hi == 0U && p_lh.hi == 0U, "u256_mul cross-term overflow");
    ZF_ASSERT(p_hl.lo <= ZF_U128_MAX - p_lh.lo, "u256_mul cross-sum overflow");
    zf_u128 cross = p_hl.lo + p_lh.lo;
    ZF_ASSERT(cross <= ZF_U128_MAX - p_ll.hi, "u256_mul high-limb overflow");
    return u256_make(p_ll.hi + cross, p_ll.lo);
}

static inline void u256_div_u128(zf_u128 num_hi, zf_u128 num_lo, zf_u128 den,
                                 zf_u128 *out_q, zf_u128 *out_rem) {
    ZF_ASSERT(den != 0U, "u256_div_u128 division by zero");
    ZF_ASSERT(num_hi < den, "u256_div_u128 quotient overflow");
    zf_u128 rem = num_hi;
    zf_u128 q = 0U;
    for (int bit = 127; bit >= 0; --bit) {
        int carry = (int)(rem >> 127U);
        rem = (rem << 1U) | ((num_lo >> (unsigned int)bit) & (zf_u128)1U);
        q <<= 1U;
        if (carry || rem >= den) {
            rem -= den;
            q |= (zf_u128)1U;
        }
    }
    if (out_q) *out_q = q;
    if (out_rem) *out_rem = rem;
}

static inline void u256_divmod(zf_u256 num, zf_u256 den,
                               zf_u256 *out_q, zf_u256 *out_r) {
    ZF_ASSERT(!u256_is_zero(den), "u256_divmod division by zero");
    if (u256_cmp(num, den) < 0) {
        if (out_q) *out_q = u256_zero();
        if (out_r) *out_r = num;
        return;
    }
    if (den.hi == 0U && num.hi < den.lo) {
        zf_u128 q = 0U, r = 0U;
        u256_div_u128(num.hi, num.lo, den.lo, &q, &r);
        if (out_q) *out_q = u256_from_u128(q);
        if (out_r) *out_r = u256_from_u128(r);
        return;
    }
    zf_u256 q = u256_zero();
    zf_u256 rem = u256_zero();
    for (int bit = 255; bit >= 0; --bit) {
        zf_u128 nbit;
        if (bit >= 128) {
            nbit = (num.hi >> (unsigned int)(bit - 128)) & (zf_u128)1U;
        } else {
            nbit = (num.lo >> (unsigned int)bit) & (zf_u128)1U;
        }
        int carry = (int)(rem.hi >> 127U);
        rem = u256_shl(rem, 1U);
        rem.lo |= nbit;
        q = u256_shl(q, 1U);
        if (carry || u256_cmp(rem, den) >= 0) {
            /* carry == 1 means rem + 2^256 >= den; subtract wrapping */
            zf_u128 borrow = (rem.lo < den.lo) ? (zf_u128)1U : (zf_u128)0U;
            rem.lo -= den.lo;
            rem.hi = rem.hi - den.hi - borrow;
            q.lo |= (zf_u128)1U;
        }
    }
    if (out_q) *out_q = q;
    if (out_r) *out_r = rem;
}

/* Exact greatest zf_u128 r such that r*r <= x (for any 256-bit x). */
static inline zf_u128 u256_isqrt(zf_u256 x) {
    if (u256_is_zero(x)) return (zf_u128)0U;
    zf_u128 lo = 0U;
    zf_u128 hi = ZF_U128_MAX;
    while (lo < hi) {
        zf_u128 diff = hi - lo;
        zf_u128 mid = lo + (diff >> 1U) + (diff & (zf_u128)1U);
        zf_u256 sq = u128_mul_u256(mid, mid);
        if (u256_cmp(sq, x) <= 0) {
            lo = mid;
        } else {
            hi = mid - (zf_u128)1U;
        }
    }
    /* Post-condition verification */
    ZF_ASSERT(u256_cmp(u128_mul_u256(lo, lo), x) <= 0, "u256_isqrt lower invariant failed");
    if (lo < ZF_U128_MAX) {
        ZF_ASSERT(u256_cmp(u128_mul_u256(lo + (zf_u128)1U, lo + (zf_u128)1U), x) > 0,
                  "u256_isqrt upper invariant failed");
    }
    return lo;
}

/* ============================================================================
 * Overflow-Safe __int128 / u128 Helpers
 * ============================================================================ */

static inline zf_u128 zf_i128_abs_u128(zf_i128 x) {
    if (x >= 0) return (zf_u128)x;
    return ((zf_u128)(-(x + 1))) + (zf_u128)1U;
}

static inline zf_i128 zf_i128_from_signed_u128(zf_u128 mag, int neg) {
    if (!neg) {
        ZF_ASSERT(mag <= ZF_I128_MAX_U128, "i128 positive overflow");
        return (zf_i128)mag;
    }
    if (mag == 0U) return (zf_i128)0;
    if (mag == ZF_I128_MAX_U128 + (zf_u128)1U) {
        return ZF_I128_MIN;
    }
    ZF_ASSERT(mag <= ZF_I128_MAX_U128, "i128 negative overflow");
    return -(zf_i128)mag;
}

static inline zf_i128 zf_i128_add_checked(zf_i128 a, zf_i128 b) {
    if (b > 0) {
        ZF_ASSERT(a <= ZF_I128_MAX - b, "i128 add overflow");
    } else if (b < 0) {
        ZF_ASSERT(a >= ZF_I128_MIN - b, "i128 add underflow");
    }
    return a + b;
}

static inline zf_i128 zf_i128_sub_checked(zf_i128 a, zf_i128 b) {
    if (b < 0) {
        ZF_ASSERT(a <= ZF_I128_MAX + b, "i128 sub overflow");
    } else if (b > 0) {
        ZF_ASSERT(a >= ZF_I128_MIN + b, "i128 sub underflow");
    }
    return a - b;
}

static inline zf_i128 zf_i128_mul_checked(zf_i128 a, zf_i128 b) {
    if (a == 0 || b == 0) return (zf_i128)0;
    int neg = ((a < 0) ^ (b < 0));
    zf_u256 prod = u128_mul_u256(zf_i128_abs_u128(a), zf_i128_abs_u128(b));
    ZF_ASSERT(prod.hi == 0U, "i128 mul overflow");
    return zf_i128_from_signed_u128(prod.lo, neg);
}

static inline zf_i128 zf_floor_div_i128(zf_i128 a, zf_i128 b) {
    ZF_ASSERT(b != 0, "zf_floor_div_i128 division by zero");
    if (a == 0) return (zf_i128)0;
    int neg = ((a < 0) ^ (b < 0));
    zf_u128 ua = zf_i128_abs_u128(a);
    zf_u128 ub = zf_i128_abs_u128(b);
    zf_u128 q = ua / ub;
    zf_u128 r = ua % ub;
    if (!neg) {
        return zf_i128_from_signed_u128(q, 0);
    }
    if (r != 0U) {
        ZF_ASSERT(q < ZF_U128_MAX, "zf_floor_div_i128 carry overflow");
        q += (zf_u128)1U;
    }
    return zf_i128_from_signed_u128(q, 1);
}

static inline zf_i128 zf_ceil_div_i128(zf_i128 a, zf_i128 b) {
    ZF_ASSERT(b != 0, "zf_ceil_div_i128 division by zero");
    if (a == 0) return (zf_i128)0;
    int neg = ((a < 0) ^ (b < 0));
    zf_u128 ua = zf_i128_abs_u128(a);
    zf_u128 ub = zf_i128_abs_u128(b);
    zf_u128 q = ua / ub;
    zf_u128 r = ua % ub;
    if (!neg) {
        if (r != 0U) {
            ZF_ASSERT(q < ZF_U128_MAX, "zf_ceil_div_i128 carry overflow");
            q += (zf_u128)1U;
        }
        return zf_i128_from_signed_u128(q, 0);
    }
    return zf_i128_from_signed_u128(q, 1);
}

static inline uint64_t zf_isqrt_u128_floor(zf_u128 x) {
    if (x == 0U) return 0ULL;
    zf_u128 r = u256_isqrt(u256_from_u128(x));
    ZF_ASSERT(r <= (zf_u128)UINT64_MAX, "zf_isqrt_u128_floor range error");
    return (uint64_t)r;
}

static inline zf_u128 zf_isqrt_u128_ceil(zf_u128 x) {
    if (x == 0U) return (zf_u128)0U;
    zf_u128 r = u256_isqrt(u256_from_u128(x));
    if (r * r < x) {
        r += (zf_u128)1U;
    }
    ZF_ASSERT(u256_cmp(u128_mul_u256(r, r), u256_from_u128(x)) >= 0,
              "zf_isqrt_u128_ceil invariant failed");
    return r;
}

static inline zf_i128 zf_parse_i128(const char *s) {
    ZF_ASSERT(s != NULL, "zf_parse_i128 null pointer");
    while (*s == ' ' || *s == '\t' || *s == '\n' || *s == '\r') ++s;
    int neg = 0;
    if (*s == '-') {
        neg = 1;
        ++s;
    } else if (*s == '+') {
        ++s;
    }
    ZF_ASSERT(*s >= '0' && *s <= '9', "zf_parse_i128 expected digit");
    zf_u128 acc = 0U;
    while (*s >= '0' && *s <= '9') {
        zf_u128 digit = (zf_u128)(unsigned char)(*s - '0');
        ZF_ASSERT(acc <= (ZF_U128_MAX - digit) / (zf_u128)10U, "zf_parse_i128 u128 overflow");
        acc = acc * (zf_u128)10U + digit;
        ++s;
    }
    ZF_ASSERT(*s != '.' && *s != 'e' && *s != 'E', "zf_parse_i128 rejected decimal/exponent token");
    return zf_i128_from_signed_u128(acc, neg);
}

static inline void zf_format_i128(zf_i128 x, char *buf, size_t bufsz) {
    ZF_ASSERT(buf != NULL && bufsz >= 2U, "zf_format_i128 buffer too small");
    char rev[48];
    size_t len = 0U;
    int neg = (x < 0);
    zf_u128 u = zf_i128_abs_u128(x);
    if (u == 0U) {
        rev[len++] = '0';
    } else {
        while (u > 0U) {
            rev[len++] = (char)('0' + (int)(u % (zf_u128)10U));
            u /= (zf_u128)10U;
        }
    }
    size_t needed = len + (neg ? 1U : 0U) + 1U;
    ZF_ASSERT(bufsz >= needed, "zf_format_i128 buffer overflow");
    size_t pos = 0U;
    if (neg) buf[pos++] = '-';
    while (len > 0U) {
        buf[pos++] = rev[--len];
    }
    buf[pos] = '\0';
}

static inline void zf_format_u256(zf_u256 x, char *buf, size_t bufsz) {
    ZF_ASSERT(buf != NULL && bufsz >= 2U, "zf_format_u256 buffer too small");
    char rev[96];
    size_t len = 0U;
    if (u256_is_zero(x)) {
        rev[len++] = '0';
    } else {
        zf_u256 ten = u256_from_u64(10ULL);
        while (!u256_is_zero(x)) {
            zf_u256 q, r;
            u256_divmod(x, ten, &q, &r);
            rev[len++] = (char)('0' + (int)r.lo);
            x = q;
        }
    }
    ZF_ASSERT(bufsz >= len + 1U, "zf_format_u256 buffer overflow");
    size_t pos = 0U;
    while (len > 0U) {
        buf[pos++] = rev[--len];
    }
    buf[pos] = '\0';
}

/* ============================================================================
 * Outward-Rounded Fixed-Point Interval Arithmetic (Scale 2^ZF_SHIFT)
 * ============================================================================ */

static inline void zf_check_range(zf_i128 x) {
    ZF_ASSERT(zf_i128_abs_u128(x) <= ZF_MAX_SAFE_U128, "i128 fixed-point range overflow");
}

static inline zf_iv iv_make(zf_i128 lo, zf_i128 hi) {
    ZF_ASSERT(lo <= hi, "inverted interval lo > hi");
    zf_check_range(lo);
    zf_check_range(hi);
    zf_iv r;
    r.lo = lo;
    r.hi = hi;
    return r;
}

static inline zf_iv iv_from_int(int64_t n) {
    int neg = (n < 0);
    zf_u128 mag = neg ? ((zf_u128)(uint64_t)(-(n + 1)) + (zf_u128)1U) : (zf_u128)(uint64_t)n;
    ZF_ASSERT(mag <= (ZF_MAX_SAFE_U128 >> ZF_SHIFT), "iv_from_int overflow");
    zf_u128 scaled = mag << ZF_SHIFT;
    zf_i128 v = zf_i128_from_signed_u128(scaled, neg);
    return iv_make(v, v);
}

static inline void zf_mul_scale_bounds(zf_i128 a, zf_i128 b,
                                       zf_i128 *out_fl, zf_i128 *out_cl) {
    if (a == 0 || b == 0) {
        *out_fl = 0;
        *out_cl = 0;
        return;
    }
    int neg = ((a < 0) ^ (b < 0));
    zf_u256 prod = u128_mul_u256(zf_i128_abs_u128(a), zf_i128_abs_u128(b));
    zf_u256 q256 = u256_shr(prod, ZF_SHIFT);
    ZF_ASSERT(q256.hi == 0U && q256.lo <= ZF_MAX_SAFE_U128, "iv_mul scaled overflow");
    zf_u128 q = q256.lo;
    zf_u128 mask = ZF_SCALE_U128 - (zf_u128)1U;
    int has_rem = ((prod.lo & mask) != 0U);
    zf_u128 q_up = q + (has_rem ? (zf_u128)1U : (zf_u128)0U);
    ZF_ASSERT(q_up <= ZF_MAX_SAFE_U128, "iv_mul ceiling overflow");
    if (!neg) {
        *out_fl = (zf_i128)q;
        *out_cl = (zf_i128)q_up;
    } else {
        *out_cl = -(zf_i128)q;
        *out_fl = -(zf_i128)q_up;
    }
}

static inline void zf_div_scale_bounds(zf_i128 a, zf_i128 b,
                                       zf_i128 *out_fl, zf_i128 *out_cl) {
    ZF_ASSERT(b != 0, "zf_div_scale_bounds division by zero");
    if (a == 0) {
        *out_fl = 0;
        *out_cl = 0;
        return;
    }
    int neg = ((a < 0) ^ (b < 0));
    zf_u128 ua = zf_i128_abs_u128(a);
    zf_u128 ub = zf_i128_abs_u128(b);
    zf_u256 num = u256_shl(u256_from_u128(ua), ZF_SHIFT);
    zf_u128 q = 0U;
    int has_rem = 0;
    if (num.hi < ub) {
        zf_u128 rem = 0U;
        u256_div_u128(num.hi, num.lo, ub, &q, &rem);
        has_rem = (rem != 0U);
    } else {
        zf_u256 q256, r256;
        u256_divmod(num, u256_from_u128(ub), &q256, &r256);
        ZF_ASSERT(q256.hi == 0U, "zf_div_scale_bounds quotient overflow");
        q = q256.lo;
        has_rem = !u256_is_zero(r256);
    }
    zf_u128 q_up = q + (has_rem ? (zf_u128)1U : (zf_u128)0U);
    ZF_ASSERT(q_up <= ZF_MAX_SAFE_U128, "zf_div_scale_bounds range overflow");
    if (!neg) {
        *out_fl = (zf_i128)q;
        *out_cl = (zf_i128)q_up;
    } else {
        *out_cl = -(zf_i128)q;
        *out_fl = -(zf_i128)q_up;
    }
}

static inline zf_iv iv_from_rat_i128(zf_i128 p, zf_i128 q) {
    ZF_ASSERT(q != 0, "iv_from_rat_i128 zero denominator");
    zf_i128 fl = 0, cl = 0;
    zf_div_scale_bounds(p, q, &fl, &cl);
    return iv_make(fl, cl);
}

static inline zf_iv iv_from_rat(int64_t p, int64_t q) {
    return iv_from_rat_i128((zf_i128)p, (zf_i128)q);
}

static inline zf_iv iv_add(zf_iv a, zf_iv b) {
    return iv_make(zf_i128_add_checked(a.lo, b.lo), zf_i128_add_checked(a.hi, b.hi));
}

static inline zf_iv iv_sub(zf_iv a, zf_iv b) {
    return iv_make(zf_i128_sub_checked(a.lo, b.hi), zf_i128_sub_checked(a.hi, b.lo));
}

static inline zf_iv iv_neg(zf_iv a) {
    return iv_make(-a.hi, -a.lo);
}

static inline zf_iv iv_hull(zf_iv a, zf_iv b) {
    return iv_make(a.lo < b.lo ? a.lo : b.lo, a.hi > b.hi ? a.hi : b.hi);
}

static inline zf_iv iv_abs(zf_iv a) {
    if (a.lo >= 0) return a;
    if (a.hi <= 0) return iv_neg(a);
    zf_i128 u = -a.lo;
    zf_i128 v = a.hi;
    return iv_make((zf_i128)0, u > v ? u : v);
}

static inline zf_iv iv_mul_int(zf_iv a, int64_t n) {
    zf_i128 p0 = zf_i128_mul_checked(a.lo, (zf_i128)n);
    zf_i128 p1 = zf_i128_mul_checked(a.hi, (zf_i128)n);
    return (n >= 0) ? iv_make(p0, p1) : iv_make(p1, p0);
}

static inline zf_iv iv_div_int(zf_iv a, int64_t n) {
    ZF_ASSERT(n != 0, "iv_div_int division by zero");
    if (n < 0) {
        a = iv_neg(a);
        zf_i128 dn = zf_i128_from_signed_u128(zf_i128_abs_u128((zf_i128)n), 0);
        return iv_make(zf_floor_div_i128(a.lo, dn), zf_ceil_div_i128(a.hi, dn));
    }
    return iv_make(zf_floor_div_i128(a.lo, (zf_i128)n), zf_ceil_div_i128(a.hi, (zf_i128)n));
}

static inline zf_iv iv_mul(zf_iv a, zf_iv b) {
    zf_i128 fl[4], cl[4];
    zf_mul_scale_bounds(a.lo, b.lo, &fl[0], &cl[0]);
    zf_mul_scale_bounds(a.lo, b.hi, &fl[1], &cl[1]);
    zf_mul_scale_bounds(a.hi, b.lo, &fl[2], &cl[2]);
    zf_mul_scale_bounds(a.hi, b.hi, &fl[3], &cl[3]);
    zf_i128 lo = fl[0], hi = cl[0];
    for (int k = 1; k < 4; ++k) {
        if (fl[k] < lo) lo = fl[k];
        if (cl[k] > hi) hi = cl[k];
    }
    return iv_make(lo, hi);
}

static inline zf_iv iv_div(zf_iv a, zf_iv b) {
    ZF_ASSERT(!(b.lo <= 0 && b.hi >= 0), "iv_div divisor straddles zero");
    zf_i128 fl[4], cl[4];
    zf_div_scale_bounds(a.lo, b.lo, &fl[0], &cl[0]);
    zf_div_scale_bounds(a.lo, b.hi, &fl[1], &cl[1]);
    zf_div_scale_bounds(a.hi, b.lo, &fl[2], &cl[2]);
    zf_div_scale_bounds(a.hi, b.hi, &fl[3], &cl[3]);
    zf_i128 lo = fl[0], hi = cl[0];
    for (int k = 1; k < 4; ++k) {
        if (fl[k] < lo) lo = fl[k];
        if (cl[k] > hi) hi = cl[k];
    }
    return iv_make(lo, hi);
}

static inline zf_iv iv_inv(zf_iv b) {
    return iv_div(iv_from_int(1), b);
}

static inline zf_iv iv_sqr(zf_iv a) {
    if (a.lo <= 0 && a.hi >= 0) {
        zf_u128 u = zf_i128_abs_u128(a.lo);
        zf_u128 v = zf_i128_abs_u128(a.hi);
        zf_i128 m = (zf_i128)(u > v ? u : v);
        zf_i128 fl = 0, cl = 0;
        zf_mul_scale_bounds(m, m, &fl, &cl);
        return iv_make((zf_i128)0, cl);
    }
    return iv_mul(a, a);
}

static inline zf_iv iv_sqrt(zf_iv a) {
    ZF_ASSERT(a.lo >= 0, "iv_sqrt of negative interval");
    zf_u256 n_lo = u256_shl(u256_from_u128((zf_u128)a.lo), ZF_SHIFT);
    zf_u256 n_hi = u256_shl(u256_from_u128((zf_u128)a.hi), ZF_SHIFT);
    zf_u128 r_lo = u256_isqrt(n_lo);
    zf_u128 r_hi = u256_isqrt(n_hi);
    if (u256_cmp(u128_mul_u256(r_hi, r_hi), n_hi) < 0) {
        ZF_ASSERT(r_hi < ZF_U128_MAX, "iv_sqrt ceiling overflow");
        r_hi += (zf_u128)1U;
    }
    ZF_ASSERT(r_lo <= ZF_MAX_SAFE_U128 && r_hi <= ZF_MAX_SAFE_U128, "iv_sqrt range overflow");
    return iv_make((zf_i128)r_lo, (zf_i128)r_hi);
}

static inline int iv_contains_zero(zf_iv a) { return (a.lo <= 0) && (a.hi >= 0); }
static inline int iv_lt(zf_iv a, zf_iv b) { return a.hi < b.lo; }
static inline int iv_le(zf_iv a, zf_iv b) { return a.hi <= b.lo; }
static inline int iv_gt(zf_iv a, zf_iv b) { return a.lo > b.hi; }
static inline int iv_ge(zf_iv a, zf_iv b) { return a.lo >= b.hi; }

/* ============================================================================
 * Strictly Outward-Rounded Q60 & Q30 Fixed-Point Formatting & Trig Helpers
 * ============================================================================ */

static inline void zf_format_scaled_u256_dec9(zf_u256 scaled_1e9, char *buf, size_t bufsz) {
    zf_u256 billion = u256_from_u64(1000000000ULL);
    zf_u256 whole_256, frac_256;
    u256_divmod(scaled_1e9, billion, &whole_256, &frac_256);
    char wbuf[96];
    zf_format_u256(whole_256, wbuf, sizeof(wbuf));
    int n = snprintf(buf, bufsz, "%s.%09llu", wbuf, (unsigned long long)(uint64_t)frac_256.lo);
    ZF_ASSERT(n > 0 && (size_t)n < bufsz, "zf_format_scaled_u256_dec9 buffer too small");
}

/* Format nonnegative Q60 value rounded strictly DOWN (for certified lower bounds). */
static inline void format_q60_floor(zf_u128 v_q60, char *buf, size_t bufsz) {
    zf_u256 prod = u256_mul_u64(u256_from_u128(v_q60), 1000000000ULL);
    zf_u256 scaled = u256_shr(prod, 60U);
    zf_format_scaled_u256_dec9(scaled, buf, bufsz);
}

/* Format nonnegative Q60 value rounded strictly UP (for certified upper bounds). */
static inline void format_q60_ceil(zf_u128 v_q60, char *buf, size_t bufsz) {
    zf_u256 prod = u256_mul_u64(u256_from_u128(v_q60), 1000000000ULL);
    zf_u256 mask = u256_from_u128((((zf_u128)1U) << 60U) - (zf_u128)1U);
    zf_u256 scaled = u256_shr(u256_add_checked(prod, mask), 60U);
    zf_format_scaled_u256_dec9(scaled, buf, bufsz);
}

static inline void format_q60_signed_floor(zf_i128 v_q60, char *buf, size_t bufsz) {
    if (v_q60 >= 0) {
        format_q60_floor((zf_u128)v_q60, buf, bufsz);
        return;
    }
    char tmp[128];
    format_q60_ceil(zf_i128_abs_u128(v_q60), tmp, sizeof(tmp));
    int n = snprintf(buf, bufsz, "-%s", tmp);
    ZF_ASSERT(n > 0 && (size_t)n < bufsz, "format_q60_signed_floor buffer too small");
}

static inline void format_q60_signed_ceil(zf_i128 v_q60, char *buf, size_t bufsz) {
    if (v_q60 >= 0) {
        format_q60_ceil((zf_u128)v_q60, buf, bufsz);
        return;
    }
    zf_u256 prod = u256_mul_u64(u256_from_u128(zf_i128_abs_u128(v_q60)), 1000000000ULL);
    zf_u256 scaled = u256_shr(prod, 60U);
    if (u256_is_zero(scaled)) {
        int n = snprintf(buf, bufsz, "0.000000000");
        ZF_ASSERT(n > 0 && (size_t)n < bufsz, "format_q60_signed_ceil buffer too small");
        return;
    }
    char tmp[128];
    zf_format_scaled_u256_dec9(scaled, tmp, sizeof(tmp));
    int n = snprintf(buf, bufsz, "-%s", tmp);
    ZF_ASSERT(n > 0 && (size_t)n < bufsz, "format_q60_signed_ceil buffer too small");
}

static inline void format_q30_floor(uint64_t v_q30, char *buf, size_t bufsz) {
    zf_u128 scaled = ((zf_u128)v_q30 * (zf_u128)1000000000ULL) >> ZF_Q30_SHIFT;
    uint64_t whole = (uint64_t)(scaled / (zf_u128)1000000000ULL);
    uint64_t frac = (uint64_t)(scaled % (zf_u128)1000000000ULL);
    int n = snprintf(buf, bufsz, "%llu.%09llu",
                     (unsigned long long)whole, (unsigned long long)frac);
    ZF_ASSERT(n > 0 && (size_t)n < bufsz, "format_q30_floor buffer too small");
}

static inline void format_q30_ceil(uint64_t v_q30, char *buf, size_t bufsz) {
    zf_u128 scaled = (((zf_u128)v_q30 * (zf_u128)1000000000ULL) + (zf_u128)ZF_Q30_MASK) >> ZF_Q30_SHIFT;
    uint64_t whole = (uint64_t)(scaled / (zf_u128)1000000000ULL);
    uint64_t frac = (uint64_t)(scaled % (zf_u128)1000000000ULL);
    int n = snprintf(buf, bufsz, "%llu.%09llu",
                     (unsigned long long)whole, (unsigned long long)frac);
    ZF_ASSERT(n > 0 && (size_t)n < bufsz, "format_q30_ceil buffer too small");
}

/* Q30 outward-rounded primitives (shared with spherical/Haar certifiers) */
static inline uint64_t zf_q30_mul_lo(uint64_t a, uint64_t b) {
    zf_u128 q = ((zf_u128)a * (zf_u128)b) >> ZF_Q30_SHIFT;
    ZF_ASSERT(q <= (zf_u128)UINT64_MAX, "zf_q30_mul_lo overflow");
    return (uint64_t)q;
}

static inline uint64_t zf_q30_mul_hi(uint64_t a, uint64_t b) {
    zf_u128 q = (((zf_u128)a * (zf_u128)b) + (zf_u128)ZF_Q30_MASK) >> ZF_Q30_SHIFT;
    ZF_ASSERT(q <= (zf_u128)UINT64_MAX, "zf_q30_mul_hi overflow");
    return (uint64_t)q;
}

static inline uint64_t zf_q30_div_lo(uint64_t a, uint64_t b) {
    ZF_ASSERT(b != 0ULL, "zf_q30_div_lo division by zero");
    zf_u128 q = ((zf_u128)a << ZF_Q30_SHIFT) / (zf_u128)b;
    ZF_ASSERT(q <= (zf_u128)UINT64_MAX, "zf_q30_div_lo overflow");
    return (uint64_t)q;
}

static inline uint64_t zf_q30_div_hi(uint64_t a, uint64_t b) {
    ZF_ASSERT(b != 0ULL, "zf_q30_div_hi division by zero");
    zf_u128 q = (((zf_u128)a << ZF_Q30_SHIFT) + (zf_u128)b - (zf_u128)1U) / (zf_u128)b;
    ZF_ASSERT(q <= (zf_u128)UINT64_MAX, "zf_q30_div_hi overflow");
    return (uint64_t)q;
}

static inline uint64_t zf_q30_sqrt_lo(uint64_t a) {
    return zf_isqrt_u128_floor((zf_u128)a << ZF_Q30_SHIFT);
}

static inline uint64_t zf_q30_sqrt_hi(uint64_t a) {
    zf_u128 n = (zf_u128)a << ZF_Q30_SHIFT;
    zf_u128 r = zf_isqrt_u128_ceil(n);
    ZF_ASSERT(r <= (zf_u128)UINT64_MAX, "zf_q30_sqrt_hi overflow");
    return (uint64_t)r;
}

static inline uint64_t zf_q30_rat_lo(uint64_t num, uint64_t den) {
    return zf_q30_div_lo(num, den);
}

static inline uint64_t zf_q30_rat_hi(uint64_t num, uint64_t den) {
    return zf_q30_div_hi(num, den);
}

/* Alternating Machin series for pi in Q30 via internal Q60 accumulation. */
static inline void zf_machin_pi_q30(uint64_t *pi_lo_out, uint64_t *pi_hi_out) {
    const zf_u128 s60 = ((zf_u128)1U) << 60U;
    zf_u128 p5 = 5U, a5_lo = 0U, a5_hi = 0U;
    zf_i128 s5_lo = 0, s5_hi = 0;
    for (int k = 0; k <= 15; ++k) {
        zf_u128 denom = (zf_u128)(2 * k + 1) * p5;
        zf_u128 t_lo = s60 / denom;
        zf_u128 t_hi = (s60 + denom - (zf_u128)1U) / denom;
        if ((k & 1) == 0) {
            s5_lo += (zf_i128)t_lo;
            s5_hi += (zf_i128)t_hi;
        } else {
            s5_lo -= (zf_i128)t_hi;
            s5_hi -= (zf_i128)t_lo;
        }
        if (k == 14) a5_hi = (zf_u128)s5_hi;
        if (k == 15) a5_lo = (zf_u128)s5_lo;
        if (k < 15) p5 *= (zf_u128)25U;
    }

    zf_u128 p239 = 239U, a239_lo = 0U, a239_hi = 0U;
    zf_i128 s239_lo = 0, s239_hi = 0;
    for (int k = 0; k <= 5; ++k) {
        zf_u128 denom = (zf_u128)(2 * k + 1) * p239;
        zf_u128 t_lo = s60 / denom;
        zf_u128 t_hi = (s60 + denom - (zf_u128)1U) / denom;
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

    zf_u128 pi60_lo = (zf_u128)16U * a5_lo - (zf_u128)4U * a239_hi;
    zf_u128 pi60_hi = (zf_u128)16U * a5_hi - (zf_u128)4U * a239_lo;
    if (pi_lo_out) *pi_lo_out = (uint64_t)(pi60_lo >> ZF_Q30_SHIFT);
    if (pi_hi_out) *pi_hi_out = (uint64_t)((pi60_hi + (zf_u128)ZF_Q30_MASK) >> ZF_Q30_SHIFT);
}

/* Certified lower bound on cosine(x) for 0 <= x <= 1 (x_hi at scale Q30). */
static inline uint64_t zf_cos_q30_lo(uint64_t x_hi) {
    ZF_ASSERT(x_hi <= ZF_Q30_ONE, "zf_cos_q30_lo argument out of [0, 1]");
    uint64_t x2_lo = zf_q30_mul_lo(x_hi, x_hi);
    uint64_t x2_hi = zf_q30_mul_hi(x_hi, x_hi);
    uint64_t x4_lo = zf_q30_mul_lo(x2_lo, x2_lo);
    uint64_t x4_hi = zf_q30_mul_hi(x2_hi, x2_hi);
    uint64_t x6_hi = zf_q30_mul_hi(x4_hi, x2_hi);
    uint64_t x8_lo = zf_q30_mul_lo(x4_lo, x4_lo);
    uint64_t x10_hi = zf_q30_mul_hi(zf_q30_mul_hi(x4_hi, x4_hi), x2_hi);

    uint64_t t2_hi = (x2_hi + 1ULL) / 2ULL;
    uint64_t t4_lo = x4_lo / 24ULL;
    uint64_t t6_hi = (x6_hi + 719ULL) / 720ULL;
    uint64_t t8_lo = x8_lo / 40320ULL;
    uint64_t t10_hi = (x10_hi + 3628799ULL) / 3628800ULL;

    zf_i128 val = (zf_i128)ZF_Q30_ONE - (zf_i128)t2_hi + (zf_i128)t4_lo
                  - (zf_i128)t6_hi + (zf_i128)t8_lo - (zf_i128)t10_hi;
    return (val > 0) ? (uint64_t)val : 0ULL;
}

/* Certified upper bound on cosine(x) for 0 <= x <= 1 (x_lo at scale Q30). */
static inline uint64_t zf_cos_q30_hi(uint64_t x_lo) {
    ZF_ASSERT(x_lo <= ZF_Q30_ONE, "zf_cos_q30_hi argument out of [0, 1]");
    uint64_t x2_lo = zf_q30_mul_lo(x_lo, x_lo);
    uint64_t x2_hi = zf_q30_mul_hi(x_lo, x_lo);
    uint64_t x4_lo = zf_q30_mul_lo(x2_lo, x2_lo);
    uint64_t x4_hi = zf_q30_mul_hi(x2_hi, x2_hi);
    uint64_t x6_lo = zf_q30_mul_lo(x4_lo, x2_lo);
    uint64_t x8_hi = zf_q30_mul_hi(x4_hi, x4_hi);

    uint64_t t2_lo = x2_lo / 2ULL;
    uint64_t t4_hi = (x4_hi + 23ULL) / 24ULL;
    uint64_t t6_lo = x6_lo / 720ULL;
    uint64_t t8_hi = (x8_hi + 40319ULL) / 40320ULL;

    zf_i128 val = (zf_i128)ZF_Q30_ONE - (zf_i128)t2_lo + (zf_i128)t4_hi
                  - (zf_i128)t6_lo + (zf_i128)t8_hi;
    if (val < 0) return 0ULL;
    if (val > (zf_i128)ZF_Q30_ONE) return ZF_Q30_ONE;
    return (uint64_t)val;
}

/* Certified lower bound on arccos(t) = arcsin(sqrt(1 - t^2)) for t in [0, 1] at Q30. */
static inline uint64_t zf_acos_q30_lo(uint64_t t_hi) {
    if (t_hi >= ZF_Q30_ONE) return 0ULL;
    uint64_t t2_hi = zf_q30_mul_hi(t_hi, t_hi);
    if (t2_hi >= ZF_Q30_ONE) return 0ULL;
    uint64_t y_lo = zf_q30_sqrt_lo(ZF_Q30_ONE - t2_hi);
    uint64_t y2 = zf_q30_mul_lo(y_lo, y_lo);
    uint64_t y3 = zf_q30_mul_lo(y_lo, y2);
    uint64_t y5 = zf_q30_mul_lo(y3, y2);
    uint64_t y7 = zf_q30_mul_lo(y5, y2);
    uint64_t y9 = zf_q30_mul_lo(y7, y2);
    uint64_t y11 = zf_q30_mul_lo(y9, y2);

    zf_u128 acc = (zf_u128)y_lo
                  + (zf_u128)y3 / (zf_u128)6U
                  + ((zf_u128)3U * (zf_u128)y5) / (zf_u128)40U
                  + ((zf_u128)5U * (zf_u128)y7) / (zf_u128)112U
                  + ((zf_u128)35U * (zf_u128)y9) / (zf_u128)1152U
                  + ((zf_u128)63U * (zf_u128)y11) / (zf_u128)2816U;
    return (uint64_t)acc;
}

/* ============================================================================
 * Domain-Conservation Assertions & Partition Trackers
 * ============================================================================ */

static inline void zf_domain_check_u256(zf_u256 covered, zf_u256 expected, const char *label) {
    if (!u256_eq(covered, expected)) {
        char b_cov[96], b_exp[96];
        zf_format_u256(covered, b_cov, sizeof(b_cov));
        zf_format_u256(expected, b_exp, sizeof(b_exp));
        fprintf(stderr, "DOMAIN CONSERVATION FAILED (%s): covered=%s expected=%s\n",
                label ? label : "unnamed", b_cov, b_exp);
        exit(1);
    }
}

static inline void zf_domain_check_u128(zf_u128 covered, zf_u128 expected, const char *label) {
    if (covered != expected) {
        char b_cov[96], b_exp[96];
        zf_format_u256(u256_from_u128(covered), b_cov, sizeof(b_cov));
        zf_format_u256(u256_from_u128(expected), b_exp, sizeof(b_exp));
        fprintf(stderr, "DOMAIN CONSERVATION FAILED (%s): covered=%s expected=%s\n",
                label ? label : "unnamed", b_cov, b_exp);
        exit(1);
    }
}

static inline zf_u256 zf_box_volume_u256(const uint64_t *sides, int dim) {
    ZF_ASSERT(dim >= 0, "zf_box_volume_u256 negative dim");
    zf_u256 vol = u256_from_u64(1ULL);
    for (int i = 0; i < dim; ++i) {
        vol = u256_mul_u64(vol, sides[i]);
    }
    return vol;
}

typedef struct {
    zf_i128 start;
    zf_i128 target;
    zf_i128 cursor;
    zf_u256 covered;
    uint64_t steps;
} zf_part_t;

static inline zf_part_t zf_part_init(zf_i128 lo, zf_i128 hi) {
    ZF_ASSERT(lo < hi, "zf_part_init requires lo < hi");
    zf_part_t p;
    p.start = lo;
    p.target = hi;
    p.cursor = lo;
    p.covered = u256_zero();
    p.steps = 0ULL;
    return p;
}

static inline void zf_part_step(zf_part_t *p, zf_i128 seg_lo, zf_i128 seg_hi) {
    ZF_ASSERT(p != NULL, "zf_part_step null tracker");
    ZF_ASSERT(seg_lo == p->cursor, "zf_part_step non-contiguous segment");
    ZF_ASSERT(seg_hi > seg_lo, "zf_part_step empty or inverted segment");
    ZF_ASSERT(seg_hi <= p->target, "zf_part_step overshot target");
    zf_u128 width = zf_i128_abs_u128(zf_i128_sub_checked(seg_hi, seg_lo));
    p->covered = u256_add_checked(p->covered, u256_from_u128(width));
    p->cursor = seg_hi;
    p->steps += 1ULL;
}

static inline void zf_part_finish(const zf_part_t *p, const char *label) {
    ZF_ASSERT(p != NULL, "zf_part_finish null tracker");
    ZF_ASSERT(p->cursor == p->target, "zf_part_finish incomplete partition");
    zf_u128 expected = zf_i128_abs_u128(zf_i128_sub_checked(p->target, p->start));
    zf_domain_check_u256(p->covered, u256_from_u128(expected), label);
}

#ifdef __cplusplus
}
#endif

#endif /* ENGINE_KIT_ZF_ARITH_H */
