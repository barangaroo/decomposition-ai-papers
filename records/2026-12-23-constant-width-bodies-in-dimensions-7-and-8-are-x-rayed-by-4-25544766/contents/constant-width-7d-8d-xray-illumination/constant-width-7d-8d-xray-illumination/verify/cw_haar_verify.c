/*
 * cw_haar_verify.c — General-d (>= 4) pure-integer (zero-float, zero-libm) C99
 * Haar-charging & Spherical Jung spectral block-determinant certifier for
 * constant-width X-ray and illumination bounds X(W_d) <= k, I(W_d) <= 2k.
 *
 * Built on the integer-arithmetic header zf_arith.h (`#include "zf_arith.h"`).
 * Features (v3):
 *   - Exact group-invariance verification & fundamental-chamber Weyl symmetry
 *     quotienting (B_d/C_d, D_d, E_6, prod_bc, prod_d1, sign, T_h/I_h, dihedral)
 *     with exact u256 weighted domain-volume conservation.
 *   - Tight two-tier spherical-cap Cauchy-Schwarz & exact convex-cone vertex
 *     B&B pruning bounds with strictly outward integer rounding.
 *   - Uniform, geometric, adaptive, and custom-knot non-uniform multi-radius
 *     Haar charging with contiguous zf_part_t partition verification.
 *   - Deterministic pthreads sharding (--threads N) with fixed-order u128/u256
 *     reduction guaranteeing bit-for-bit identical output for threads=1..64.
 *
 * Compiles cleanly with:
 *   cc -std=c99 -O3 -pthread -Wall -Wextra -Werror -I../core/zerofloat_c/include cw_haar_verify.c -o cw_haar_verify
 *   cc -std=c99 -O1 -g -pthread -Wall -Wextra -Werror -fsanitize=address,undefined -I../core/zerofloat_c/include cw_haar_verify.c -o cw_haar_verify_san
 */

#include "zf_arith.h"
#include <pthread.h>
#include <string.h>

/* Certified Q30 constants (self-checked in cw_verify_constants at startup) */
#define CW_PI_LO     3373259426ULL   /* floor(pi * 2^30) */
#define CW_PI_HI     3373259427ULL   /* ceil(pi * 2^30)  */
#define CW_SQRT2_LO  1518500249ULL   /* floor(sqrt(2) * 2^30) */
#define CW_SQRT2_HI  1518500250ULL   /* ceil(sqrt(2) * 2^30)  */
#define CW_SQRT3_LO  1859775393ULL   /* floor(sqrt(3) * 2^30) */
#define CW_SQRT3_HI  1859775394ULL   /* ceil(sqrt(3) * 2^30)  */
#define CW_SQRT5_LO  2400959708ULL   /* floor(sqrt(5) * 2^30) */
#define CW_SQRT5_HI  2400959709ULL   /* ceil(sqrt(5) * 2^30)  */

#define CW_HIST_BINS   65536U
#define CW_BIN_SHIFT   14U
#define CW_MAX_DIM     10U
#define CW_MAX_VERTS   512U
#define CW_MAX_LINES   256U
#define CW_MAX_THREADS 64U
#define CW_MAX_BANDS   128U
#define CW_COORD_BITS  20U
#define CW_GRID_HALF   (1LL << CW_COORD_BITS)

typedef enum {
    CW_BAND_UNIFORM  = 0,
    CW_BAND_GEOM     = 1,
    CW_BAND_ADAPTIVE = 2
} cw_band_mode_t;

typedef enum {
    CW_SYM_NONE    = 0,
    CW_SYM_SIGN    = 1,
    CW_SYM_BC      = 2,
    CW_SYM_D       = 3,
    CW_SYM_E6      = 4,
    CW_SYM_PROD_BC = 5,
    CW_SYM_PROD_D1 = 6,
    CW_SYM_E8      = 7
} cw_arb_sym_t;

typedef enum {
    CW_S2_SYM_NONE     = 0,
    CW_S2_SYM_DIHEDRAL = 1,
    CW_S2_SYM_SIGN     = 2,
    CW_S2_SYM_TH       = 3,
    CW_S2_SYM_BC       = 4
} cw_s2_sym_t;

static const uint64_t CW_BINOM[10][10] = {
    {1ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL},
    {1ULL, 1ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL},
    {1ULL, 2ULL, 1ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL},
    {1ULL, 3ULL, 3ULL, 1ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL},
    {1ULL, 4ULL, 6ULL, 4ULL, 1ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL},
    {1ULL, 5ULL, 10ULL, 10ULL, 5ULL, 1ULL, 0ULL, 0ULL, 0ULL, 0ULL},
    {1ULL, 6ULL, 15ULL, 20ULL, 15ULL, 6ULL, 1ULL, 0ULL, 0ULL, 0ULL},
    {1ULL, 7ULL, 21ULL, 35ULL, 35ULL, 21ULL, 7ULL, 1ULL, 0ULL, 0ULL},
    {1ULL, 8ULL, 28ULL, 56ULL, 70ULL, 56ULL, 28ULL, 8ULL, 1ULL, 0ULL},
    {1ULL, 9ULL, 36ULL, 84ULL, 126ULL, 126ULL, 84ULL, 36ULL, 9ULL, 1ULL}
};

static void cw_die(const char *msg) {
    fprintf(stderr, "CERTIFIER FAILURE: %s\n", msg);
    exit(1);
}

static uint64_t cw_parse_u64(const char *s) {
    i128 v = zf_parse_i128(s);
    ZF_ASSERT(v >= 0 && (u128)v <= (u128)UINT64_MAX, "expected unsigned 64-bit integer");
    return (uint64_t)v;
}

static int64_t cw_parse_i64(const char *s) {
    i128 v = zf_parse_i128(s);
    ZF_ASSERT(v >= (i128)INT64_MIN && v <= (i128)INT64_MAX, "expected signed 64-bit integer");
    return (int64_t)v;
}

static cw_band_mode_t cw_parse_band_mode(const char *s) {
    if (strcmp(s, "uniform") == 0) return CW_BAND_UNIFORM;
    if (strcmp(s, "geom") == 0) return CW_BAND_GEOM;
    if (strcmp(s, "adaptive") == 0) return CW_BAND_ADAPTIVE;
    cw_die("unknown --band-mode (expected: uniform, geom, adaptive)");
    return CW_BAND_UNIFORM;
}

static const char *cw_band_mode_name(cw_band_mode_t m) {
    if (m == CW_BAND_GEOM) return "geom";
    if (m == CW_BAND_ADAPTIVE) return "adaptive";
    return "uniform";
}

static cw_arb_sym_t cw_parse_arb_sym(const char *s) {
    if (strcmp(s, "none") == 0) return CW_SYM_NONE;
    if (strcmp(s, "sign") == 0) return CW_SYM_SIGN;
    if (strcmp(s, "bc") == 0) return CW_SYM_BC;
    if (strcmp(s, "d") == 0) return CW_SYM_D;
    if (strcmp(s, "e6") == 0) return CW_SYM_E6;
    if (strcmp(s, "prod_bc") == 0) return CW_SYM_PROD_BC;
    if (strcmp(s, "prod_d1") == 0) return CW_SYM_PROD_D1;
    if (strcmp(s, "e8") == 0) return CW_SYM_E8;
    cw_die("unknown --symmetry (expected: none, sign, bc, d, e6, e8, prod_bc, prod_d1)");
    return CW_SYM_NONE;
}

static const char *cw_arb_sym_name(cw_arb_sym_t sym) {
    switch (sym) {
        case CW_SYM_SIGN:    return "sign";
        case CW_SYM_BC:      return "bc";
        case CW_SYM_D:       return "d";
        case CW_SYM_E6:      return "e6";
        case CW_SYM_E8:      return "e8";
        case CW_SYM_PROD_BC: return "prod_bc";
        case CW_SYM_PROD_D1: return "prod_d1";
        default:             return "none";
    }
}

static cw_s2_sym_t cw_parse_s2_sym(const char *s) {
    if (strcmp(s, "none") == 0) return CW_S2_SYM_NONE;
    if (strcmp(s, "dihedral") == 0) return CW_S2_SYM_DIHEDRAL;
    if (strcmp(s, "sign") == 0) return CW_S2_SYM_SIGN;
    if (strcmp(s, "th") == 0 || strcmp(s, "ih") == 0) return CW_S2_SYM_TH;
    if (strcmp(s, "bc") == 0) return CW_S2_SYM_BC;
    cw_die("unknown S^2 symmetry (expected: none, dihedral, sign, th, ih, bc)");
    return CW_S2_SYM_NONE;
}

static const char *cw_s2_sym_name(cw_s2_sym_t sym) {
    switch (sym) {
        case CW_S2_SYM_DIHEDRAL: return "dihedral";
        case CW_S2_SYM_SIGN:     return "sign";
        case CW_S2_SYM_TH:       return "th";
        case CW_S2_SYM_BC:       return "bc";
        default:                 return "none";
    }
}

static uint32_t cw_parse_knots(const char *csv, uint64_t *out, uint32_t max_knots) {
    ZF_ASSERT(csv != NULL && csv[0] != '\0', "empty --band-knots string");
    uint32_t count = 0U;
    const char *p = csv;
    while (*p != '\0') {
        const char *comma = strchr(p, ',');
        char tok[64];
        size_t len = comma ? (size_t)(comma - p) : strlen(p);
        ZF_ASSERT(len > 0U && len < sizeof(tok), "invalid token length in --band-knots");
        memcpy(tok, p, len);
        tok[len] = '\0';
        ZF_ASSERT(count < max_knots, "too many knots in --band-knots");
        out[count++] = cw_parse_u64(tok);
        if (!comma) break;
        p = comma + 1;
        ZF_ASSERT(*p != '\0', "trailing comma in --band-knots");
    }
    ZF_ASSERT(count >= 2U, "--band-knots requires at least 2 knots (start and end)");
    return count;
}

/* ============================================================================
 * Stage 0: Self-Verify Fundamental Q30 Constants, Trig & Enclosure Primitives
 * ============================================================================ */

static void cw_verify_constants(void) {
    uint64_t m_pi_lo = 0ULL, m_pi_hi = 0ULL;
    zf_machin_pi_q30(&m_pi_lo, &m_pi_hi);
    if (CW_PI_LO > m_pi_lo || CW_PI_HI < m_pi_hi || CW_PI_LO >= CW_PI_HI) {
        cw_die("CW_PI_LO / CW_PI_HI failed Machin series self-check");
    }

    u128 q2 = (u128)ZF_Q30_ONE * (u128)ZF_Q30_ONE;
    if ((u128)CW_SQRT2_LO * CW_SQRT2_LO > (u128)2U * q2 ||
        (u128)CW_SQRT2_HI * CW_SQRT2_HI <= (u128)2U * q2) {
        cw_die("CW_SQRT2_LO / CW_SQRT2_HI failed exact square check");
    }
    if ((u128)CW_SQRT3_LO * CW_SQRT3_LO > (u128)3U * q2 ||
        (u128)CW_SQRT3_HI * CW_SQRT3_HI <= (u128)3U * q2) {
        cw_die("CW_SQRT3_LO / CW_SQRT3_HI failed exact square check");
    }
    if ((u128)CW_SQRT5_LO * CW_SQRT5_LO > (u128)5U * q2 ||
        (u128)CW_SQRT5_HI * CW_SQRT5_HI <= (u128)5U * q2) {
        cw_die("CW_SQRT5_LO / CW_SQRT5_HI failed exact square check");
    }

    /* Check cos(pi/7) satisfies minimal polynomial 8 c^3 - 4 c^2 - 4 c + 1 = 0 */
    uint64_t pi7_lo = CW_PI_LO / 7ULL;
    uint64_t pi7_hi = (CW_PI_HI + 6ULL) / 7ULL;
    uint64_t c7_lo = zf_cos_q30_lo(pi7_hi);
    uint64_t c7_hi = zf_cos_q30_hi(pi7_lo);
    i128 Q128 = (i128)ZF_Q30_ONE;
    i128 cL = (i128)c7_lo;
    i128 cH = (i128)c7_hi;
    i128 pL = 8 * cL * cL * cL - 4 * cL * cL * Q128 - 4 * cL * Q128 * Q128 + Q128 * Q128 * Q128;
    i128 pH = 8 * cH * cH * cH - 4 * cH * cH * Q128 - 4 * cH * Q128 * Q128 + Q128 * Q128 * Q128;
    if (!(pL <= 0 && pH >= 0)) {
        cw_die("cos(pi/7) enclosure failed minimal polynomial sign-change check");
    }

    /* Sanity-check zf_acos_q30_lo at cos(pi/8) <= pi/8 */
    uint64_t c2_sq_hi = (2ULL * ZF_Q30_ONE + CW_SQRT2_HI + 3ULL) / 4ULL;
    uint64_t c2_hi = zf_q30_sqrt_hi(c2_sq_hi);
    uint64_t ac_at_c2 = zf_acos_q30_lo(c2_hi);
    if (ac_at_c2 > (CW_PI_HI + 7ULL) / 8ULL) {
        cw_die("zf_acos_q30_lo(cos(pi/8)) exceeded pi/8");
    }

    /* Self-check Pascal triangle sum_q C(r, q) == 2^r for all r in [0, 9] */
    for (uint32_t r = 0U; r <= 9U; ++r) {
        uint64_t s = 0ULL;
        for (uint32_t q = 0U; q <= r; ++q) {
            s += CW_BINOM[r][q];
        }
        ZF_ASSERT(s == (1ULL << r), "Pascal triangle row sum mismatch");
    }
}

/* Certified lower bound on cos^2(theta + alpha) in Q60 given:
 *   c2_lo_q60 <= cos^2(theta) * 2^60  (theta in [0, pi/2])
 *   rho2 >= ||x - m||^2, R2_min <= ||x||^2  (with <x, m> >= 0 so sin^2(alpha) <= rho2 / R2_min).
 */
static u128 cw_cap_enclosure_lo_q60(u128 c2_lo_q60, u128 rho2, u128 R2_min) {
    const u128 q60_one = ((u128)1U << 60U);
    if (c2_lo_q60 == 0U || R2_min == 0U || rho2 >= R2_min) return 0U;
    if (c2_lo_q60 > q60_one) c2_lo_q60 = q60_one;

    /* sin_a_sq_hi = ceil(rho2 * 2^60 / R2_min) */
    u256 num_a = u256_shl(u256_from_u128(rho2), 60U);
    u256 q_a, r_a;
    u256_divmod(num_a, u256_from_u128(R2_min), &q_a, &r_a);
    if (!u256_is_zero(r_a)) q_a = u256_add_checked(q_a, u256_from_u64(1ULL));
    if (q_a.hi != 0U || q_a.lo >= q60_one) return 0U;
    u128 sin_a_sq_hi = q_a.lo;

    uint64_t sa_hi = (uint64_t)zf_isqrt_u128_ceil(sin_a_sq_hi);
    uint64_t ca_lo = zf_isqrt_u128_floor(q60_one - sin_a_sq_hi);
    uint64_t ct_lo = zf_isqrt_u128_floor(c2_lo_q60);
    uint64_t st_hi = (uint64_t)zf_isqrt_u128_ceil(q60_one - c2_lo_q60);

    u128 pos_term = (u128)ct_lo * (u128)ca_lo;
    u128 neg_term = (u128)st_hi * (u128)sa_hi;
    if (pos_term <= neg_term) return 0U;

    uint64_t c_sum_lo = (uint64_t)((pos_term - neg_term) >> ZF_Q30_SHIFT);
    return (u128)c_sum_lo * (u128)c_sum_lo;
}

static void cw_self_check_enclosure(void) {
    /* Analytic verification on 2D box: face x0 = 4, x1 in [0, 2], line v = (1, 0).
     * Midpoint m = (4, 1) -> c2_mid = 16/17.
     * Half-width h = 1 -> rho2 = 1, R2_min = 16 -> sin^2(alpha) <= 1/16.
     * Exact minimum over box is at corner (4, 2): cos^2 = 16 / 20 = 4/5 = 0.8.
     * Rigorous cap enclosure MUST satisfy cap_lo <= 4/5 * 2^60 and > 0!
     */
    const u128 q60_one = ((u128)1U << 60U);
    u128 c2_mid_lo = (q60_one * (u128)16U) / (u128)17U;
    u128 cap_lo = cw_cap_enclosure_lo_q60(c2_mid_lo, (u128)1U, (u128)16U);
    u128 exact_min = (q60_one * (u128)4U) / (u128)5U;
    if (cap_lo == 0U || cap_lo > exact_min) {
        cw_die("CAP ENCLOSURE SELF-CHECK FAILED: bound exceeded exact corner minimum");
    }
    /* Second check: theta = pi/4 (c2 = 1/2), sin^2(alpha) = 1/4 (alpha = pi/6).
     * Exact cos^2(pi/4 + pi/6) = cos^2(5pi/12) = (2 - sqrt(3))/4 < 0.067.
     */
    u128 cap_lo2 = cw_cap_enclosure_lo_q60(q60_one / (u128)2U, (u128)1U, (u128)4U);
    u128 upper_check = (q60_one * (u128)67U) / (u128)1000U;
    if (cap_lo2 == 0U || cap_lo2 > upper_check) {
        cw_die("CAP ENCLOSURE SELF-CHECK FAILED: angle-addition bound invalid");
    }
}

/* Regular m2-gon on S^1 (m2 lines -> 2*m2 antipodal points, half-gap pi/(2*m2)). */
static void cw_s1_mgon_params(uint32_t m2, uint64_t *c2_sq_lo_out,
                              uint64_t *c2_sq_hi_out, uint64_t *c2_lo_out) {
    uint64_t lo = 0ULL, hi = 0ULL;
    if (m2 == 3U) {
        lo = zf_q30_rat_lo(3ULL, 4ULL);
        hi = zf_q30_rat_hi(3ULL, 4ULL);
    } else if (m2 == 4U) {
        lo = (2ULL * ZF_Q30_ONE + CW_SQRT2_LO) / 4ULL;
        hi = (2ULL * ZF_Q30_ONE + CW_SQRT2_HI + 3ULL) / 4ULL;
        uint64_t lhs_lo = 2ULL * lo - ZF_Q30_ONE;
        uint64_t lhs_hi = 2ULL * hi - ZF_Q30_ONE;
        if (lhs_lo > CW_SQRT2_HI / 2ULL + 1ULL || lhs_hi < CW_SQRT2_LO / 2ULL) {
            cw_die("c_2^2 = (2+sqrt(2))/4 failed double-angle consistency check");
        }
    } else if (m2 == 5U) {
        lo = (5ULL * ZF_Q30_ONE + CW_SQRT5_LO) / 8ULL;
        hi = (5ULL * ZF_Q30_ONE + CW_SQRT5_HI + 7ULL) / 8ULL;
    } else if (m2 == 6U) {
        lo = (2ULL * ZF_Q30_ONE + CW_SQRT3_LO) / 4ULL;
        hi = (2ULL * ZF_Q30_ONE + CW_SQRT3_HI + 3ULL) / 4ULL;
    } else {
        cw_die("unsupported S^1 m2-gon line count (supported: 3, 4, 5, 6)");
    }
    *c2_sq_lo_out = lo;
    *c2_sq_hi_out = hi;
    *c2_lo_out = zf_q30_sqrt_lo(lo);
}

/* Exact UPPER bound on F_{S^1}(t) = max(0, 1 - (2*m2 / pi) * arccos(t)) in Q30. */
static uint64_t cw_F_S1_hi(uint64_t t_hi, uint64_t c2_lo, uint32_t m2) {
    if (t_hi <= c2_lo) return 0ULL;
    if (t_hi >= ZF_Q30_ONE) return ZF_Q30_ONE;
    uint64_t ac_lo = zf_acos_q30_lo(t_hi);
    uint64_t ratio_lo = (uint64_t)((((u128)(2U * m2) * (u128)ac_lo) << ZF_Q30_SHIFT) / (u128)CW_PI_HI);
    if (ratio_lo >= ZF_Q30_ONE) return 0ULL;
    return ZF_Q30_ONE - ratio_lo;
}

/* ============================================================================
 * General-d (>= 4) Spherical Jung Volume Bound 2 V_CB^(d)(s) in Pure Q60
 * ============================================================================ */

static u128 cw_two_V_CB_5_exact_q60(uint64_t s_num, uint64_t s_den) {
    if (8ULL * s_num <= 3ULL * s_den || 5ULL * s_num > 2ULL * s_den) {
        cw_die("s outside (3/8, 2/5] in cw_two_V_CB_5_exact_q60");
    }
    if (s_den > 1000000ULL) {
        cw_die("s_den > 10^6 in cw_two_V_CB_5_exact_q60");
    }
    u128 a_n = (u128)(s_den - s_num);
    u128 b_n = (u128)(s_den - 2ULL * s_num);
    u128 c_n = (u128)(8ULL * s_num - 3ULL * s_den);
    u128 den3 = (u128)s_den * (u128)s_den * (u128)s_den;

    u128 abc_q60 = ((a_n * b_n * c_n) << 60U) / den3;
    uint64_t sqrt_abc_q30 = zf_isqrt_u128_floor(abc_q60);
    uint64_t b_lo_q30 = zf_q30_rat_lo((uint64_t)b_n, s_den);
    u128 rad_q60 = (u128)b_lo_q30 * (u128)sqrt_abc_q30;

    u128 pi_hi2 = (u128)CW_PI_HI * (u128)CW_PI_HI;
    u128 den_c = (u128)128U * pi_hi2;
    u128 num_c = ((u128)25U * (u128)CW_SQRT5_LO) << 86U;
    u128 C_q56 = num_c / den_c;
    return (C_q56 * rad_q60) >> 56U;
}

static u128 cw_two_V_CB_general_lo_q60(uint32_t d, uint64_t s_num, uint64_t s_den) {
    if (d < 4U || d > 12U) cw_die("dimension d out of supported range [4, 12]");
    if (s_den == 0ULL || s_den > 10000000ULL) cw_die("s_den out of range (0, 10^7]");
    if ((u128)(2U * (d - 1U)) * (u128)s_num <= (u128)(d - 2U) * (u128)s_den) {
        cw_die("s <= s_zvol^(d) = (d-2)/(2(d-1)) in cw_two_V_CB_general_lo_q60");
    }
    if ((u128)(2U * d) * (u128)s_num > (u128)(d - 1U) * (u128)s_den) {
        cw_die("s > s_max^(d) = (d-1)/(2d) in cw_two_V_CB_general_lo_q60");
    }

    uint32_t m = d / 2U;
    uint64_t num_int = 1ULL;
    uint64_t den_int = 1ULL;
    uint64_t rad_c_q30 = 0ULL;

    if ((d & 1U) == 0U) {
        for (uint32_t i = 0U; i < m; ++i) num_int *= (uint64_t)d;
        for (uint32_t i = 2U; i < m; ++i) num_int *= (uint64_t)i;
        for (uint32_t i = 2U; i <= 2U * m - 1U; ++i) den_int *= (uint64_t)i;
        den_int <<= m;
        rad_c_q30 = CW_SQRT2_LO;
    } else {
        for (uint32_t i = 0U; i < m; ++i) num_int *= (uint64_t)d;
        for (uint32_t i = 2U; i <= m; ++i) den_int *= (uint64_t)i;
        den_int <<= (3U * m);
        rad_c_q30 = zf_isqrt_u128_floor((u128)d << 60U);
    }

    u256 c_num = u256_shl(u128_mul_u256((u128)num_int, (u128)rad_c_q30), 50U);
    u256 c_q80, rem_unused;
    u256_divmod(c_num, u256_from_u64(den_int), &c_q80, &rem_unused);
    u256 pi_hi_256 = u256_from_u64(CW_PI_HI);
    for (uint32_t i = 0U; i < m; ++i) {
        u256 shifted = u256_shl(c_q80, 30U);
        u256_divmod(shifted, pi_hi_256, &c_q80, &rem_unused);
    }
    u256 c_q60_256 = u256_shr(c_q80, 20U);
    ZF_ASSERT(c_q60_256.hi == 0U, "C_q60 overflowed u128");
    u128 C_q60 = c_q60_256.lo;

    u128 a_n = (u128)(s_den - s_num);
    u128 b_n = (u128)(s_den - 2ULL * s_num);
    u128 c_n = (u128)(2U * (d - 1U)) * (u128)s_num - (u128)(d - 2U) * (u128)s_den;

    uint32_t q_exp = (d - 2U) / 2U;
    uint32_t r_exp = (d - 2U) & 1U;

    u256 rad_in_q120;
    if (r_exp == 0U) {
        u256 num_ac = u256_shl(u128_mul_u256(a_n, c_n), 120U);
        u256 den2 = u128_mul_u256((u128)s_den, (u128)s_den);
        u256_divmod(num_ac, den2, &rad_in_q120, &rem_unused);
    } else {
        u256 ab = u128_mul_u256(a_n, b_n);
        ZF_ASSERT(ab.hi == 0U, "a_n * b_n overflow");
        u256 abc = u128_mul_u256(ab.lo, c_n);
        u256 num_abc = u256_shl(abc, 120U);
        u256 den2 = u128_mul_u256((u128)s_den, (u128)s_den);
        ZF_ASSERT(den2.hi == 0U, "s_den^2 overflow");
        u256 den3 = u128_mul_u256(den2.lo, (u128)s_den);
        u256_divmod(num_abc, den3, &rad_in_q120, &rem_unused);
    }
    u128 rad_q60 = u256_isqrt(rad_in_q120);

    u256 b_q60_256;
    u256_divmod(u256_shl(u256_from_u128(b_n), 60U), u256_from_u64(s_den), &b_q60_256, &rem_unused);
    ZF_ASSERT(b_q60_256.hi == 0U, "b_q60 overflow");
    u128 b_q60 = b_q60_256.lo;

    for (uint32_t i = 0U; i < q_exp; ++i) {
        u256 prod = u128_mul_u256(rad_q60, b_q60);
        u256 sh = u256_shr(prod, 60U);
        ZF_ASSERT(sh.hi == 0U, "rad_q60 power overflow");
        rad_q60 = sh.lo;
    }

    u256 final_256 = u256_shr(u128_mul_u256(C_q60, rad_q60), 60U);
    ZF_ASSERT(final_256.hi == 0U, "2 V_CB^(d) overflowed u128");
    return final_256.lo;
}

static u128 cw_two_V_CB_lo_q60(uint32_t d, uint64_t s_num, uint64_t s_den, uint64_t v_div) {
    ZF_ASSERT(v_div >= 1ULL, "v_div must be >= 1");
    u128 val;
    if (d == 5U && s_den <= 1000000ULL) {
        val = cw_two_V_CB_5_exact_q60(s_num, s_den);
    } else {
        val = cw_two_V_CB_general_lo_q60(d, s_num, s_den);
    }
    return val / (u128)v_div;
}

static u128 cw_two_over_sphere_area_hi_q60(uint32_t d) {
    ZF_ASSERT(d >= 3U && d <= CW_MAX_DIM, "sphere area bound dim out of [3, 10]");
    uint32_t m = d / 2U;
    uint64_t num_int = 1ULL;
    uint64_t den_int = 1ULL;
    if ((d & 1U) == 0U) {
        for (uint32_t i = 2U; i < m; ++i) num_int *= (uint64_t)i;
    } else {
        for (uint32_t i = 2U; i <= 2U * m; ++i) num_int *= (uint64_t)i;
        for (uint32_t i = 2U; i <= m; ++i) den_int *= (uint64_t)i;
        den_int <<= (2U * m);
    }
    u256 val = u256_shl(u256_from_u64(num_int), 80U);
    u256 q, r;
    u256_divmod(val, u256_from_u64(den_int), &q, &r);
    if (!u256_is_zero(r)) q = u256_add_checked(q, u256_from_u64(1ULL));
    u256 pi_lo_256 = u256_from_u64(CW_PI_LO);
    for (uint32_t i = 0U; i < m; ++i) {
        u256 sh = u256_shl(q, 30U);
        u256_divmod(sh, pi_lo_256, &q, &r);
        if (!u256_is_zero(r)) q = u256_add_checked(q, u256_from_u64(1ULL));
    }
    u256 mask20 = u256_from_u64((1ULL << 20U) - 1ULL);
    u256 res = u256_shr(u256_add_checked(q, mask20), 20U);
    ZF_ASSERT(res.hi == 0U, "2/sigma_{d-1} overflowed u128");
    return res.lo;
}

/* ============================================================================
 * Shared Non-Uniform Multi-Radius Haar Band Builder & Exact Verifier
 * ============================================================================ */

typedef struct {
    uint64_t lo_n;
    uint64_t hi_n;
    u128 P_hi;
    u128 V_lo;
    uint64_t act;
} cw_band_t;

typedef u128 (*cw_pcap_eval_fn)(uint64_t hi_n, uint64_t s_den, const void *ctx, uint64_t *act_out);

/* Compare exact band ratios: returns > 0 if a.P_hi / a.V_lo > b.P_hi / b.V_lo */
static int cw_band_ratio_cmp(const cw_band_t *a, const cw_band_t *b) {
    if (a->V_lo == 0U && b->V_lo == 0U) return 0;
    if (a->V_lo == 0U) return 1;
    if (b->V_lo == 0U) return -1;
    u256 lhs = u128_mul_u256(a->P_hi, b->V_lo);
    u256 rhs = u128_mul_u256(b->P_hi, a->V_lo);
    return u256_cmp(lhs, rhs);
}

static uint32_t cw_build_haar_bands(uint32_t dim, uint64_t s0_ticks, uint64_t s_max_ticks,
                                    uint64_t s_den, uint64_t v_div, uint32_t nbands,
                                    cw_band_mode_t band_mode,
                                    const uint64_t *custom_knots, uint32_t n_custom_knots,
                                    cw_pcap_eval_fn pcap_fn, const void *pcap_ctx,
                                    cw_band_t *bands_out) {
    ZF_ASSERT(s0_ticks < s_max_ticks, "invalid band domain s0 >= s_max");
    uint64_t span = s_max_ticks - s0_ticks;
    uint32_t nb = 0U;

    if (n_custom_knots >= 2U) {
        ZF_ASSERT(n_custom_knots - 1U <= CW_MAX_BANDS, "custom knot count exceeds CW_MAX_BANDS");
        /* Deliberately pass custom knots straight into bands_out; zf_part_t verifies exactness! */
        nb = n_custom_knots - 1U;
        for (uint32_t b = 0U; b < nb; ++b) {
            bands_out[b].lo_n = custom_knots[b];
            bands_out[b].hi_n = custom_knots[b + 1U];
            bands_out[b].act = 0ULL;
            if (bands_out[b].lo_n < bands_out[b].hi_n && bands_out[b].lo_n >= s0_ticks &&
                bands_out[b].hi_n <= s_max_ticks) {
                bands_out[b].P_hi = pcap_fn(bands_out[b].hi_n, s_den, pcap_ctx, &bands_out[b].act);
                bands_out[b].V_lo = cw_two_V_CB_lo_q60(dim, bands_out[b].lo_n, s_den, v_div);
            } else {
                bands_out[b].P_hi = 0U;
                bands_out[b].V_lo = 0U;
            }
        }
        return nb;
    }

    uint32_t eff_nb = nbands;
    if (eff_nb < 1U) eff_nb = 1U;
    if (eff_nb > CW_MAX_BANDS) eff_nb = CW_MAX_BANDS;
    if (span < (uint64_t)eff_nb) eff_nb = (uint32_t)span;

    if (band_mode == CW_BAND_UNIFORM) {
        nb = eff_nb;
        for (uint32_t b = 0U; b < nb; ++b) {
            uint64_t lo_n = s0_ticks + (span * (uint64_t)b) / (uint64_t)nb;
            uint64_t hi_n = s0_ticks + (span * (uint64_t)(b + 1U)) / (uint64_t)nb;
            bands_out[b].lo_n = lo_n;
            bands_out[b].hi_n = hi_n;
            bands_out[b].act = 0ULL;
            bands_out[b].P_hi = pcap_fn(hi_n, s_den, pcap_ctx, &bands_out[b].act);
            bands_out[b].V_lo = cw_two_V_CB_lo_q60(dim, lo_n, s_den, v_div);
        }
        return nb;
    }

    if (band_mode == CW_BAND_GEOM) {
        /* Non-uniform quadratic knot spacing clustered near s0 where 2 V_CB^(d) is steepest */
        uint64_t prev = s0_ticks;
        uint64_t nb2 = (uint64_t)eff_nb * (uint64_t)eff_nb;
        for (uint32_t b = 0U; b < eff_nb; ++b) {
            uint64_t next;
            if (b + 1U == eff_nb) {
                next = s_max_ticks;
            } else {
                uint64_t b1 = (uint64_t)(b + 1U);
                next = s0_ticks + (span * b1 * b1) / nb2;
                if (next <= prev) next = prev + 1ULL;
                uint64_t max_allowed = s_max_ticks - (uint64_t)(eff_nb - 1U - b);
                if (next > max_allowed) next = max_allowed;
            }
            bands_out[nb].lo_n = prev;
            bands_out[nb].hi_n = next;
            bands_out[nb].act = 0ULL;
            bands_out[nb].P_hi = pcap_fn(next, s_den, pcap_ctx, &bands_out[nb].act);
            bands_out[nb].V_lo = cw_two_V_CB_lo_q60(dim, prev, s_den, v_div);
            nb++;
            prev = next;
            if (prev >= s_max_ticks) break;
        }
        return nb;
    }

    /* CW_BAND_ADAPTIVE: greedy pure-integer bisection of worst ratio band up to eff_nb bands */
    uint32_t init_n = (eff_nb < 4U) ? eff_nb : 4U;
    for (uint32_t b = 0U; b < init_n; ++b) {
        uint64_t lo_n = s0_ticks + (span * (uint64_t)b) / (uint64_t)init_n;
        uint64_t hi_n = s0_ticks + (span * (uint64_t)(b + 1U)) / (uint64_t)init_n;
        bands_out[b].lo_n = lo_n;
        bands_out[b].hi_n = hi_n;
        bands_out[b].act = 0ULL;
        bands_out[b].P_hi = pcap_fn(hi_n, s_den, pcap_ctx, &bands_out[b].act);
        bands_out[b].V_lo = cw_two_V_CB_lo_q60(dim, lo_n, s_den, v_div);
    }
    nb = init_n;

    while (nb < eff_nb) {
        int worst_idx = -1;
        for (uint32_t b = 0U; b < nb; ++b) {
            if (bands_out[b].hi_n - bands_out[b].lo_n < 2ULL) continue;
            if (worst_idx < 0 || cw_band_ratio_cmp(&bands_out[b], &bands_out[worst_idx]) > 0) {
                worst_idx = (int)b;
            }
        }
        if (worst_idx < 0) break;

        uint32_t idx = (uint32_t)worst_idx;
        uint64_t lo_n = bands_out[idx].lo_n;
        uint64_t hi_n = bands_out[idx].hi_n;
        uint64_t mid_n = lo_n + (hi_n - lo_n) / 2ULL;
        ZF_ASSERT(mid_n > lo_n && mid_n < hi_n, "adaptive band midpoint invalid");

        /* Shift right to keep bands strictly contiguous and sorted */
        for (uint32_t b = nb; b > idx + 1U; --b) {
            bands_out[b] = bands_out[b - 1U];
        }
        nb++;

        bands_out[idx].lo_n = lo_n;
        bands_out[idx].hi_n = mid_n;
        bands_out[idx].act = 0ULL;
        bands_out[idx].P_hi = pcap_fn(mid_n, s_den, pcap_ctx, &bands_out[idx].act);
        bands_out[idx].V_lo = cw_two_V_CB_lo_q60(dim, lo_n, s_den, v_div);

        bands_out[idx + 1U].lo_n = mid_n;
        bands_out[idx + 1U].hi_n = hi_n;
        bands_out[idx + 1U].act = 0ULL;
        bands_out[idx + 1U].P_hi = pcap_fn(hi_n, s_den, pcap_ctx, &bands_out[idx + 1U].act);
        bands_out[idx + 1U].V_lo = cw_two_V_CB_lo_q60(dim, mid_n, s_den, v_div);
    }
    return nb;
}

/* ============================================================================
 * Mode 1: Exact DISC-023 D_7d (+) S^1 Product Certifier (with pthreads)
 * ============================================================================ */

typedef struct {
    uint32_t j_start;
    uint32_t j_end;
    uint32_t n_alpha;
    uint64_t z1_lo;
    uint64_t z1_hi;
    const uint64_t *cos_phi_U;
    const uint64_t *cos_rem_U;
    const uint64_t *zL_arr;
    const uint64_t *zU_arr;
    const uint64_t *r1_sin_lo;
    uint64_t *hist;
    uint64_t c1_lb;
    u128 cell_count;
} cw_d7d_worker_t;

static void *cw_d7d_worker_fn(void *arg) {
    cw_d7d_worker_t *w = (cw_d7d_worker_t *)arg;
    const uint32_t n_alpha = w->n_alpha;
    const uint64_t z1_lo = w->z1_lo;
    const uint64_t z1_hi = w->z1_hi;
    const uint64_t *cos_phi_U = w->cos_phi_U;
    const uint64_t *cos_rem_U = w->cos_rem_U;
    const uint64_t *zL_arr = w->zL_arr;
    const uint64_t *zU_arr = w->zU_arr;
    const uint64_t *r1_sin_lo = w->r1_sin_lo;
    uint64_t *hist = w->hist;

    uint64_t c1_lb = ZF_Q30_ONE;
    u128 cell_count = 0U;

    for (uint32_t j = w->j_start; j < w->j_end; ++j) {
        uint64_t f1 = zL_arr[j];
        uint64_t z1_zL_lo = zf_q30_mul_lo(z1_lo, zL_arr[j]);
        uint64_t z1_zU_hi = zf_q30_mul_hi(z1_hi, zU_arr[j]);
        uint64_t rs = r1_sin_lo[j];

        for (uint32_t i = 0U; i < n_alpha; ++i) {
            uint64_t f2 = zf_q30_mul_lo(rs, cos_phi_U[i]) + z1_zL_lo;
            uint64_t t3 = zf_q30_mul_lo(rs, cos_rem_U[i]);
            uint64_t f3 = (t3 > z1_zU_hi) ? (t3 - z1_zU_hi) : 0ULL;

            uint64_t g = f1;
            if (f2 > g) g = f2;
            if (f3 > g) g = f3;
            if (g > ZF_Q30_ONE) g = ZF_Q30_ONE;

            if (g < c1_lb) c1_lb = g;

            uint32_t bin = (g >= ZF_Q30_ONE) ? CW_HIST_BINS : (uint32_t)(g >> CW_BIN_SHIFT);
            hist[bin]++;
            cell_count++;
        }
    }

    w->c1_lb = c1_lb;
    w->cell_count = cell_count;
    return NULL;
}

static uint64_t cw_certify_d7d_grid(uint64_t z1_num, uint64_t z1_den,
                                    uint32_t n_alpha, uint32_t n_z,
                                    uint32_t n_threads,
                                    uint64_t *pref_out, uint64_t *total_cells_out) {
    ZF_ASSERT(z1_den > 0ULL && z1_num < z1_den, "invalid z1 = z1_num / z1_den");
    uint64_t r1_sq_num = z1_den * z1_den - z1_num * z1_num;
    uint64_t r1_sq_den = z1_den * z1_den;
    ZF_ASSERT(z1_num * z1_num + r1_sq_num == r1_sq_den, "z_1^2 + r_1^2 != 1");

    u128 q2 = (u128)ZF_Q30_ONE * (u128)ZF_Q30_ONE;
    u256 r1_scaled_num = u128_mul_u256((u128)r1_sq_num, q2);
    u256 r1_q60_256, r1_rem;
    u256_divmod(r1_scaled_num, u256_from_u64(r1_sq_den), &r1_q60_256, &r1_rem);
    uint64_t r1_lo = (uint64_t)u256_isqrt(r1_q60_256);
    uint64_t r1_hi = r1_lo + 1ULL;
    u256 lhs_lo = u128_mul_u256((u128)r1_sq_den, (u128)r1_lo * (u128)r1_lo);
    u256 lhs_hi = u128_mul_u256((u128)r1_sq_den, (u128)r1_hi * (u128)r1_hi);
    if (u256_cmp(lhs_lo, r1_scaled_num) > 0 || u256_cmp(lhs_hi, r1_scaled_num) <= 0) {
        cw_die("r1_lo / r1_hi failed exact square check");
    }

    uint64_t z1_lo = zf_q30_rat_lo(z1_num, z1_den);
    uint64_t z1_hi = zf_q30_rat_hi(z1_num, z1_den);

    uint64_t *cos_phi_U = (uint64_t *)calloc(n_alpha, sizeof(uint64_t));
    uint64_t *cos_rem_U = (uint64_t *)calloc(n_alpha, sizeof(uint64_t));
    uint64_t *zL_arr = (uint64_t *)calloc(n_z, sizeof(uint64_t));
    uint64_t *zU_arr = (uint64_t *)calloc(n_z, sizeof(uint64_t));
    uint64_t *r1_sin_lo = (uint64_t *)calloc(n_z, sizeof(uint64_t));
    uint64_t *hist = (uint64_t *)calloc(CW_HIST_BINS + 1U, sizeof(uint64_t));
    ZF_ASSERT(cos_phi_U && cos_rem_U && zL_arr && zU_arr && r1_sin_lo && hist, "OOM in D_7d grid");

    for (uint32_t i = 0U; i < n_alpha; ++i) {
        uint64_t phi_U_hi = (uint64_t)((((u128)(i + 1U) * (u128)CW_PI_HI) + (u128)(7U * n_alpha - 1U))
                                       / (u128)(7U * n_alpha));
        uint64_t rem_U_hi = (uint64_t)((((u128)(n_alpha - i) * (u128)CW_PI_HI) + (u128)(7U * n_alpha - 1U))
                                       / (u128)(7U * n_alpha));
        cos_phi_U[i] = zf_cos_q30_lo(phi_U_hi);
        cos_rem_U[i] = zf_cos_q30_lo(rem_U_hi);
    }

    for (uint32_t j = 0U; j < n_z; ++j) {
        uint64_t zL = zf_q30_rat_lo((uint64_t)j, (uint64_t)n_z);
        uint64_t zU = zf_q30_rat_hi((uint64_t)(j + 1U), (uint64_t)n_z);
        if (zU > ZF_Q30_ONE) zU = ZF_Q30_ONE;
        zL_arr[j] = zL;
        zU_arr[j] = zU;

        uint64_t zU2_hi = zf_q30_mul_hi(zU, zU);
        uint64_t s_lo = (zU2_hi >= ZF_Q30_ONE) ? 0ULL : zf_q30_sqrt_lo(ZF_Q30_ONE - zU2_hi);
        r1_sin_lo[j] = zf_q30_mul_lo(r1_lo, s_lo);
    }

    uint32_t eff_t = n_threads;
    if (eff_t < 1U) eff_t = 1U;
    if (eff_t > CW_MAX_THREADS) eff_t = CW_MAX_THREADS;
    if (eff_t > n_z) eff_t = n_z;

    uint64_t c1_lb = ZF_Q30_ONE;
    u128 cell_count = 0U;

    if (eff_t == 1U) {
        cw_d7d_worker_t w;
        memset(&w, 0, sizeof(w));
        w.j_start = 0U;
        w.j_end = n_z;
        w.n_alpha = n_alpha;
        w.z1_lo = z1_lo;
        w.z1_hi = z1_hi;
        w.cos_phi_U = cos_phi_U;
        w.cos_rem_U = cos_rem_U;
        w.zL_arr = zL_arr;
        w.zU_arr = zU_arr;
        w.r1_sin_lo = r1_sin_lo;
        w.hist = hist;
        cw_d7d_worker_fn(&w);
        c1_lb = w.c1_lb;
        cell_count = w.cell_count;
    } else {
        cw_d7d_worker_t workers[CW_MAX_THREADS];
        pthread_t tids[CW_MAX_THREADS];
        for (uint32_t t = 0U; t < eff_t; ++t) {
            memset(&workers[t], 0, sizeof(workers[t]));
            workers[t].j_start = (uint32_t)(((uint64_t)n_z * (uint64_t)t) / (uint64_t)eff_t);
            workers[t].j_end = (uint32_t)(((uint64_t)n_z * (uint64_t)(t + 1U)) / (uint64_t)eff_t);
            workers[t].n_alpha = n_alpha;
            workers[t].z1_lo = z1_lo;
            workers[t].z1_hi = z1_hi;
            workers[t].cos_phi_U = cos_phi_U;
            workers[t].cos_rem_U = cos_rem_U;
            workers[t].zL_arr = zL_arr;
            workers[t].zU_arr = zU_arr;
            workers[t].r1_sin_lo = r1_sin_lo;
            workers[t].hist = (uint64_t *)calloc(CW_HIST_BINS + 1U, sizeof(uint64_t));
            ZF_ASSERT(workers[t].hist != NULL, "OOM allocating per-thread D_7d histogram");
            int rc = pthread_create(&tids[t], NULL, cw_d7d_worker_fn, &workers[t]);
            ZF_ASSERT(rc == 0, "pthread_create failed in cw_certify_d7d_grid");
        }
        for (uint32_t t = 0U; t < eff_t; ++t) {
            int rc = pthread_join(tids[t], NULL);
            ZF_ASSERT(rc == 0, "pthread_join failed in cw_certify_d7d_grid");
        }
        /* Fixed ascending worker-order exact integer reduction */
        for (uint32_t t = 0U; t < eff_t; ++t) {
            if (workers[t].c1_lb < c1_lb) c1_lb = workers[t].c1_lb;
            cell_count += workers[t].cell_count;
            for (uint32_t b = 0U; b <= CW_HIST_BINS; ++b) {
                hist[b] += workers[t].hist[b];
            }
            free(workers[t].hist);
        }
    }

    u128 expected_cells = (u128)n_alpha * (u128)n_z;
    zf_domain_check_u128(cell_count, expected_cells, "D_7d_2D_grid");

    u128 acc = 0U;
    for (uint32_t b = 0U; b <= CW_HIST_BINS; ++b) {
        acc += hist[b];
        pref_out[b] = (uint64_t)acc;
    }
    zf_domain_check_u128(acc, expected_cells, "D_7d_histogram_prefix");

    free(cos_phi_U);
    free(cos_rem_U);
    free(zL_arr);
    free(zU_arr);
    free(r1_sin_lo);
    free(hist);

    *total_cells_out = (uint64_t)expected_cells;
    return c1_lb;
}

static u128 cw_P_cap_S4_hist_hi_q60(uint64_t s_num, uint64_t s_den,
                                    uint64_t c2_lo, uint32_t m2,
                                    uint32_t m_a, const uint64_t *pref,
                                    uint64_t total_cells,
                                    uint64_t *active_cells_out) {
    uint64_t s_hi = zf_q30_rat_hi(s_num, s_den);
    u128 sum_q60 = 0U;
    uint64_t active = 0ULL;
    zf_part_t a_part = zf_part_init((i128)0, (i128)m_a);
    u128 ma3 = (u128)m_a * (u128)m_a * (u128)m_a;

    for (uint32_t k = 0U; k < m_a; ++k) {
        zf_part_step(&a_part, (i128)k, (i128)(k + 1U));

        uint64_t f1_hi;
        if (k == m_a - 1U) {
            f1_hi = ZF_Q30_ONE;
        } else {
            uint64_t one_minus_aU_lo = zf_q30_rat_lo((uint64_t)(m_a - (k + 1U)), (uint64_t)m_a);
            if (s_hi >= one_minus_aU_lo) {
                f1_hi = ZF_Q30_ONE;
            } else {
                uint64_t arg1_sq_hi = zf_q30_div_hi(s_hi, one_minus_aU_lo);
                uint64_t arg1_hi = zf_q30_sqrt_hi(arg1_sq_hi);
                f1_hi = cw_F_S1_hi(arg1_hi, c2_lo, m2);
            }
        }
        if (f1_hi == 0ULL) continue;

        uint64_t pref_cnt;
        if (k == 0U) {
            pref_cnt = total_cells;
        } else {
            uint64_t aL_lo = zf_q30_rat_lo((uint64_t)k, (uint64_t)m_a);
            if (s_hi >= aL_lo) {
                pref_cnt = total_cells;
            } else {
                uint64_t arg2_sq_hi = zf_q30_div_hi(s_hi, aL_lo);
                uint64_t arg2_hi = zf_q30_sqrt_hi(arg2_sq_hi);
                uint32_t bin = (arg2_hi >= ZF_Q30_ONE) ? CW_HIST_BINS : (uint32_t)(arg2_hi >> CW_BIN_SHIFT);
                pref_cnt = pref[bin];
            }
        }
        if (pref_cnt == 0ULL) continue;

        active++;

        u128 k1 = (u128)(k + 1U);
        u128 k0 = (u128)k;
        u128 u3_q60 = (((k1 * k1 * k1) << 60U) + ma3 - (u128)1U) / ma3;
        u128 l3_q60 = ((k0 * k0 * k0) << 60U) / ma3;

        uint64_t aU32_hi = (uint64_t)zf_isqrt_u128_ceil(u3_q60);
        uint64_t aL32_lo = zf_isqrt_u128_floor(l3_q60);
        ZF_ASSERT(aU32_hi >= aL32_lo, "a^(3/2) monotonicity violated");
        uint64_t da_weight_hi = aU32_hi - aL32_lo;

        u128 num = (u128)da_weight_hi * (u128)f1_hi * (u128)pref_cnt;
        u128 contrib_q60 = (num + (u128)total_cells - (u128)1U) / (u128)total_cells;
        sum_q60 += contrib_q60;
    }

    zf_part_finish(&a_part, "a_domain_0_1");
    if (active_cells_out) *active_cells_out = active;
    return sum_q60;
}

typedef struct {
    uint64_t c2_lo;
    uint32_t m2;
    uint32_t m_a;
    const uint64_t *pref;
    uint64_t total_cells;
} cw_disc023_band_ctx_t;

static u128 cw_disc023_pcap_cb(uint64_t hi_n, uint64_t s_den, const void *ctx_v, uint64_t *act_out) {
    const cw_disc023_band_ctx_t *ctx = (const cw_disc023_band_ctx_t *)ctx_v;
    return cw_P_cap_S4_hist_hi_q60(hi_n, s_den, ctx->c2_lo, ctx->m2, ctx->m_a,
                                   ctx->pref, ctx->total_cells, act_out);
}

static int cw_run_disc023(uint64_t z1_num, uint64_t z1_den, uint32_t s1_lines,
                          uint32_t n_alpha, uint32_t n_z, uint32_t m_a,
                          uint32_t nbands, uint64_t v_div, uint32_t n_threads,
                          cw_band_mode_t band_mode,
                          const uint64_t *custom_knots, uint32_t n_custom_knots,
                          int probe_mode) {
    printf("=== 5D Constant-Width Pure-Integer Certifier (zf_arith.h) ===\n");
    printf("Config: L_%u = L_8^(3)(D_7d, z_1 = %llu/%llu) (+) L_%u^(2)\n",
           8U + s1_lines, (unsigned long long)z1_num, (unsigned long long)z1_den, s1_lines);
    printf("Grid: N_ALPHA=%u, N_Z=%u (%llu cells), HIST_BINS=%u, M_A=%u\n\n",
           n_alpha, n_z, (unsigned long long)n_alpha * (unsigned long long)n_z, CW_HIST_BINS, m_a);

    cw_verify_constants();
    cw_self_check_enclosure();

    uint64_t c2_sq_lo = 0ULL, c2_sq_hi = 0ULL, c2_lo = 0ULL;
    cw_s1_mgon_params(s1_lines, &c2_sq_lo, &c2_sq_hi, &c2_lo);

    char b1[64], b2[64];
    format_q30_floor(c2_sq_lo, b1, sizeof(b1));
    format_q30_floor(c2_lo, b2, sizeof(b2));
    printf("[Stage 0] PASS: all constants self-verified (PI, SQRT2, SQRT3, SQRT5, cos(pi/7), c_2).\n");
    printf("          c_2^2 >= %s,  c_2 >= %s\n\n", b1, b2);

    uint64_t *pref = (uint64_t *)calloc(CW_HIST_BINS + 1U, sizeof(uint64_t));
    ZF_ASSERT(pref != NULL, "OOM allocating histogram prefix");
    uint64_t total_cells = 0ULL;
    uint64_t c1_lb = cw_certify_d7d_grid(z1_num, z1_den, n_alpha, n_z, n_threads, pref, &total_cells);
    uint64_t c1_sq_lo = zf_q30_mul_lo(c1_lb, c1_lb);

    u128 s0_num = (u128)c1_sq_lo * (u128)c2_sq_lo;
    u128 s0_den = (u128)c1_sq_lo + (u128)c2_sq_lo;
    uint64_t s0_lb = (uint64_t)(s0_num / s0_den);

    uint64_t s0_den_rat = 100000ULL;
    uint64_t s0_num_rat = (uint64_t)(((u128)s0_lb * (u128)s0_den_rat) >> ZF_Q30_SHIFT);
    if (zf_q30_rat_hi(s0_num_rat, s0_den_rat) > s0_lb) {
        if (s0_num_rat == 0ULL) {
            free(pref);
            cw_die("s0_num_rat underflow");
        }
        s0_num_rat--;
    }
    if (zf_q30_rat_hi(s0_num_rat, s0_den_rat) > s0_lb) {
        free(pref);
        cw_die("s0 rational floor check failed");
    }

    format_q30_floor(c1_lb, b1, sizeof(b1));
    format_q30_floor(s0_lb, b2, sizeof(b2));
    printf("[Stage 1] PASS: D_7d 2D domain conserved (%llu/%llu cells).\n",
           (unsigned long long)total_cells,
           (unsigned long long)n_alpha * (unsigned long long)n_z);
    printf("          c_1 >= %s,  s_0 >= %s >= %llu/%llu\n",
           b1, b2, (unsigned long long)s0_num_rat, (unsigned long long)s0_den_rat);

    if (8ULL * s0_num_rat <= 3ULL * s0_den_rat) {
        free(pref);
        if (probe_mode) {
            printf("STATUS: OBSTRUCTED_ZERO_VOL (s_0_rat=%llu/%llu <= 3/8)\n",
                   (unsigned long long)s0_num_rat, (unsigned long long)s0_den_rat);
            return 0;
        }
        cw_die("s_0_lb failed to exceed 3/8 — B_0(W) = empty NOT proved!");
    }
    printf("          => B_0(W) = EMPTY unconditionally for every 5D constant-width body!\n\n");

    uint64_t active_oneshot = 0ULL;
    u128 P_oneshot = cw_P_cap_S4_hist_hi_q60(2ULL, 5ULL, c2_lo, s1_lines, m_a, pref, total_cells, &active_oneshot);
    u128 V_oneshot = cw_two_V_CB_lo_q60(5U, s0_num_rat, s0_den_rat, v_div);

    char bp[64], bv[64];
    format_q60_ceil(P_oneshot, bp, sizeof(bp));
    format_q60_floor(V_oneshot, bv, sizeof(bv));
    printf("[Stage 2A] One-shot global check on [%llu/%llu, 2/5]:\n",
           (unsigned long long)s0_num_rat, (unsigned long long)s0_den_rat);
    printf("           P_cap_hi(2/5)     = %s  (active a-cells: %llu/%u)\n",
           bp, (unsigned long long)active_oneshot, m_a);
    printf("           2 V_CB_lo(s_0_lb) = %s\n", bv);

    uint64_t ratio_oneshot_bp = (V_oneshot > 0U)
        ? (uint64_t)((P_oneshot * 10000ULL + V_oneshot - (u128)1U) / V_oneshot)
        : 999999ULL;
    if (P_oneshot >= V_oneshot) {
        if (!probe_mode) {
            free(pref);
            cw_die("Stage 2A one-shot inequality P_cap_hi(2/5) < 2 V_CB_lo(s_0_lb) FAILED!");
        }
        printf("           ONE-SHOT RATIO: %llu.%04llu (>= 1.0000, checking bands)\n\n",
               (unsigned long long)(ratio_oneshot_bp / 10000ULL),
               (unsigned long long)(ratio_oneshot_bp % 10000ULL));
    } else {
        printf("           PASS (ONE-SHOT!): ratio P/V <= %llu.%04llu (< 1.0000)\n\n",
               (unsigned long long)(ratio_oneshot_bp / 10000ULL),
               (unsigned long long)(ratio_oneshot_bp % 10000ULL));
    }

    const uint64_t S_MAX_NUM = 40000ULL;
    ZF_ASSERT(S_MAX_NUM * 5ULL == 2ULL * s0_den_rat, "S_MAX_NUM != 2/5");

    cw_disc023_band_ctx_t bctx;
    bctx.c2_lo = c2_lo;
    bctx.m2 = s1_lines;
    bctx.m_a = m_a;
    bctx.pref = pref;
    bctx.total_cells = total_cells;

    cw_band_t bands[CW_MAX_BANDS];
    uint32_t eff_nb = cw_build_haar_bands(5U, s0_num_rat, S_MAX_NUM, s0_den_rat, v_div, nbands,
                                          band_mode, custom_knots, n_custom_knots,
                                          cw_disc023_pcap_cb, &bctx, bands);

    zf_part_t s_part = zf_part_init((i128)s0_num_rat, (i128)S_MAX_NUM);
    uint64_t worst_ratio_bp = 0ULL;
    int all_bands_ok = 1;

    if (band_mode == CW_BAND_UNIFORM && n_custom_knots == 0U) {
        printf("[Stage 2B] %u-band contiguous refinement on [%llu/%llu, %llu/%llu]:\n",
               eff_nb, (unsigned long long)s0_num_rat, (unsigned long long)s0_den_rat,
               (unsigned long long)S_MAX_NUM, (unsigned long long)s0_den_rat);
    } else {
        printf("[Stage 2B] %u-band (%s) contiguous refinement on [%llu/%llu, %llu/%llu]:\n",
               eff_nb, (n_custom_knots > 0U) ? "custom" : cw_band_mode_name(band_mode),
               (unsigned long long)s0_num_rat, (unsigned long long)s0_den_rat,
               (unsigned long long)S_MAX_NUM, (unsigned long long)s0_den_rat);
    }

    for (uint32_t b = 0U; b < eff_nb; ++b) {
        uint64_t lo_n = bands[b].lo_n;
        uint64_t hi_n = bands[b].hi_n;
        zf_part_step(&s_part, (i128)lo_n, (i128)hi_n);

        u128 P_hi = bands[b].P_hi;
        u128 V_lo = bands[b].V_lo;
        uint64_t act = bands[b].act;

        uint64_t r_bp = (V_lo > 0U)
            ? (uint64_t)((P_hi * 10000ULL + V_lo - (u128)1U) / V_lo)
            : 999999ULL;
        if (r_bp > worst_ratio_bp) worst_ratio_bp = r_bp;

        format_q60_ceil(P_hi, bp, sizeof(bp));
        format_q60_floor(V_lo, bv, sizeof(bv));
        printf("  Band %2u [%5llu, %5llu]/100000: P_hi=%s %s V_lo=%s (ratio<=%llu.%04llu, act=%llu)\n",
               b + 1U, (unsigned long long)lo_n, (unsigned long long)hi_n,
               bp, (P_hi < V_lo) ? "<" : ">=", bv,
               (unsigned long long)(r_bp / 10000ULL),
               (unsigned long long)(r_bp % 10000ULL),
               (unsigned long long)act);

        if (P_hi >= V_lo) {
            all_bands_ok = 0;
            if (!probe_mode) {
                free(pref);
                cw_die("Stage 2B band inequality P_cap_hi(s_U) < 2 V_CB_lo(s_L) FAILED!");
            }
        }
    }

    zf_part_finish(&s_part, "s_domain_s0_to_2_5");
    free(pref);

    printf("\n=== ALL STAGES %s ===\n", all_bands_ok ? "PASSED" : "PROBED");
    printf("Worst %u-band ratio P_cap_hi(s_U) / 2 V_CB_lo(s_L) <= %llu.%04llu\n",
           eff_nb,
           (unsigned long long)(worst_ratio_bp / 10000ULL),
           (unsigned long long)(worst_ratio_bp % 10000ULL));
    printf("STATUS: %s\n", all_bands_ok ? "CERTIFIED" : "BAND_RATIO_GE_1");
    return all_bands_ok || probe_mode ? 0 : 1;
}

/* ============================================================================
 * Pure-Integer Line Set Loader & Exact Orthogonal Group Invariance Verifier
 * ============================================================================ */

typedef struct {
    uint32_t d;
    uint32_t k;
    int64_t v[CW_MAX_LINES][CW_MAX_DIM];
    u128 norm_sq[CW_MAX_LINES];
} cw_lineset_t;

static void cw_load_lineset(const char *path, cw_lineset_t *ls) {
    memset(ls, 0, sizeof(*ls));
    FILE *fp = fopen(path, "r");
    if (!fp) cw_die("failed to open line set file");

    char tok[128];
    int got_header = 0;
    uint32_t line_idx = 0U;
    uint32_t col_idx = 0U;

    while (fscanf(fp, "%127s", tok) == 1) {
        if (tok[0] == '#') {
            int ch;
            while ((ch = fgetc(fp)) != EOF && ch != '\n') {}
            continue;
        }
        if (!got_header) {
            ls->d = (uint32_t)cw_parse_u64(tok);
            if (fscanf(fp, "%127s", tok) != 1) {
                fclose(fp);
                cw_die("unexpected EOF reading line count k");
            }
            ls->k = (uint32_t)cw_parse_u64(tok);
            ZF_ASSERT(ls->d >= 3U && ls->d <= CW_MAX_DIM, "line set dimension out of [3, 10]");
            ZF_ASSERT(ls->k >= ls->d && ls->k <= CW_MAX_LINES, "line count k out of [d, 256]");
            got_header = 1;
            continue;
        }
        ZF_ASSERT(line_idx < ls->k, "excess tokens in line set file");
        int64_t val = cw_parse_i64(tok);
        ZF_ASSERT(val >= -1000000LL && val <= 1000000LL, "line vector entry out of [-10^6, 10^6]");
        ls->v[line_idx][col_idx] = val;
        col_idx++;
        if (col_idx == ls->d) {
            u128 n2 = 0U;
            for (uint32_t c = 0U; c < ls->d; ++c) {
                i128 x = (i128)ls->v[line_idx][c];
                n2 += (u128)(x * x);
            }
            ZF_ASSERT(n2 > 0U, "zero vector in line set");
            ls->norm_sq[line_idx] = n2;
            line_idx++;
            col_idx = 0U;
        }
    }
    fclose(fp);
    ZF_ASSERT(got_header && line_idx == ls->k && col_idx == 0U, "incomplete line set file");
}

/* Verify exact projective invariance of line set `ls` under a signed permutation
 * (g(v))_c = sgn[c] * v[perm[c]]. Two nonzero vectors a, b represent the same line
 * iff <a, b>^2 == ||a||^2 ||b||^2 (exact Cauchy-Schwarz equality in u256).
 */
static void cw_check_gen_invariance(const cw_lineset_t *ls,
                                    const uint32_t perm[CW_MAX_DIM],
                                    const int8_t sgn[CW_MAX_DIM],
                                    const char *gen_label) {
    const uint32_t d = ls->d;
    uint32_t seen = 0U;
    for (uint32_t c = 0U; c < d; ++c) {
        ZF_ASSERT(perm[c] < d, "invalid permutation index in symmetry generator");
        ZF_ASSERT(sgn[c] == 1 || sgn[c] == -1, "invalid sign in symmetry generator");
        seen |= (1U << perm[c]);
    }
    ZF_ASSERT(seen == ((1U << d) - 1U), "non-bijective permutation in symmetry generator");

    for (uint32_t i = 0U; i < ls->k; ++i) {
        int64_t w[CW_MAX_DIM];
        u128 wn2 = 0U;
        for (uint32_t c = 0U; c < d; ++c) {
            w[c] = (int64_t)sgn[c] * ls->v[i][perm[c]];
            wn2 += (u128)((i128)w[c] * (i128)w[c]);
        }
        ZF_ASSERT(wn2 == ls->norm_sq[i], "orthogonal generator did not preserve vector norm");

        int matched = 0;
        for (uint32_t j = 0U; j < ls->k; ++j) {
            i128 dot = 0;
            for (uint32_t c = 0U; c < d; ++c) {
                dot += (i128)w[c] * (i128)ls->v[j][c];
            }
            u128 ad = zf_i128_abs_u128(dot);
            u256 lhs = u128_mul_u256(ad, ad);
            u256 rhs = u128_mul_u256(wn2, ls->norm_sq[j]);
            if (u256_eq(lhs, rhs)) {
                matched = 1;
                break;
            }
        }
        if (!matched) {
            fprintf(stderr, "SYMMETRY CHECK FAILED (%s): line %u image not present in line set\n",
                    gen_label ? gen_label : "generator", i);
            exit(1);
        }
    }
}

static void cw_check_swap_gen(const cw_lineset_t *ls, uint32_t a, uint32_t b, const char *label) {
    uint32_t perm[CW_MAX_DIM];
    int8_t sgn[CW_MAX_DIM];
    for (uint32_t c = 0U; c < ls->d; ++c) {
        perm[c] = c;
        sgn[c] = 1;
    }
    perm[a] = b;
    perm[b] = a;
    cw_check_gen_invariance(ls, perm, sgn, label);
}

static void cw_check_flip1_gen(const cw_lineset_t *ls, uint32_t a, const char *label) {
    uint32_t perm[CW_MAX_DIM];
    int8_t sgn[CW_MAX_DIM];
    for (uint32_t c = 0U; c < ls->d; ++c) {
        perm[c] = c;
        sgn[c] = 1;
    }
    sgn[a] = -1;
    cw_check_gen_invariance(ls, perm, sgn, label);
}

static void cw_check_flip2_gen(const cw_lineset_t *ls, uint32_t a, uint32_t b, const char *label) {
    uint32_t perm[CW_MAX_DIM];
    int8_t sgn[CW_MAX_DIM];
    for (uint32_t c = 0U; c < ls->d; ++c) {
        perm[c] = c;
        sgn[c] = 1;
    }
    sgn[a] = -1;
    sgn[b] = -1;
    cw_check_gen_invariance(ls, perm, sgn, label);
}

static void cw_verify_s2_symmetry(const cw_lineset_t *ls, cw_s2_sym_t sym) {
    ZF_ASSERT(ls->d == 3U, "S^2 symmetry check requires d == 3");
    if (sym == CW_S2_SYM_NONE) return;
    if (sym == CW_S2_SYM_DIHEDRAL) {
        cw_check_flip1_gen(ls, 1U, "S2_dihedral_flip_y");
        return;
    }
    if (sym == CW_S2_SYM_SIGN) {
        cw_check_flip1_gen(ls, 0U, "S2_sign_flip_x");
        cw_check_flip1_gen(ls, 1U, "S2_sign_flip_y");
        cw_check_flip1_gen(ls, 2U, "S2_sign_flip_z");
        return;
    }
    if (sym == CW_S2_SYM_TH) {
        uint32_t cyc[CW_MAX_DIM] = {1U, 2U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U};
        int8_t pos[CW_MAX_DIM] = {1, 1, 1, 1, 1, 1, 1, 1, 1, 1};
        cw_check_gen_invariance(ls, cyc, pos, "S2_Th_cyclic_shift");
        cw_check_flip1_gen(ls, 0U, "S2_Th_flip_x");
        cw_check_flip1_gen(ls, 1U, "S2_Th_flip_y");
        cw_check_flip1_gen(ls, 2U, "S2_Th_flip_z");
        return;
    }
    if (sym == CW_S2_SYM_BC) {
        cw_check_swap_gen(ls, 0U, 1U, "S2_Bc_swap_01");
        cw_check_swap_gen(ls, 1U, 2U, "S2_Bc_swap_12");
        cw_check_flip1_gen(ls, 0U, "S2_Bc_flip_0");
        return;
    }
}

/* Exact u256 check of E_8 half-spinor reflection R_r(v) = v - (1/4)(sum_j v_j) * (1,...,1).
 * In pure integers: 4 * R_r(v)_c = 4 * v_c - sum_j v_j (non-zero, collinear iff u256 dot^2 == norm_w^2 * norm_v^2).
 */
static void cw_check_e8_halfspinor_gen(const cw_lineset_t *ls, const char *label) {
    ZF_ASSERT(ls->d == 8U, "E8 half-spinor reflection requires d == 8");
    for (uint32_t i = 0U; i < ls->k; ++i) {
        int64_t sum_v = 0LL;
        for (uint32_t c = 0U; c < 8U; ++c) {
            sum_v += ls->v[i][c];
        }
        int64_t w[8];
        u128 nw2 = 0U;
        for (uint32_t c = 0U; c < 8U; ++c) {
            w[c] = 4LL * ls->v[i][c] - sum_v;
            nw2 += (u128)((i128)w[c] * (i128)w[c]);
        }
        ZF_ASSERT(nw2 > 0U, "zero reflected vector in E8 invariance check");
        int found = 0;
        for (uint32_t j = 0U; j < ls->k; ++j) {
            i128 dp = 0;
            for (uint32_t c = 0U; c < 8U; ++c) {
                dp += (i128)w[c] * (i128)ls->v[j][c];
            }
            u128 adp = zf_i128_abs_u128(dp);
            u256 lhs = u128_mul_u256(adp, adp);
            u256 rhs = u128_mul_u256(nw2, ls->norm_sq[j]);
            if (u256_cmp(lhs, rhs) == 0) {
                found = 1;
                break;
            }
        }
        if (!found) {
            fprintf(stderr, "SYMMETRY CHECK FAILED (%s): line %u E8 reflection image not present in line set\n",
                    label, i);
            exit(1);
        }
    }
}

static void cw_verify_arb_symmetry(const cw_lineset_t *ls, cw_arb_sym_t sym, uint32_t sym_split) {
    const uint32_t d = ls->d;
    if (sym == CW_SYM_NONE) return;
    if (sym == CW_SYM_SIGN) {
        for (uint32_t c = 0U; c < d; ++c) {
            cw_check_flip1_gen(ls, c, "sign_flip");
        }
        return;
    }
    if (sym == CW_SYM_BC) {
        for (uint32_t c = 0U; c + 1U < d; ++c) {
            cw_check_swap_gen(ls, c, c + 1U, "B_d_swap");
        }
        cw_check_flip1_gen(ls, 0U, "B_d_flip_0");
        return;
    }
    if (sym == CW_SYM_D) {
        for (uint32_t c = 0U; c + 1U < d; ++c) {
            cw_check_swap_gen(ls, c, c + 1U, "D_d_swap");
        }
        cw_check_flip2_gen(ls, 0U, 1U, "D_d_double_flip");
        if ((d & 1U) == 1U) {
            /* Odd d: -I has odd flips, so D_d projectively implies single sign flip */
            cw_check_flip1_gen(ls, 0U, "D_d_odd_projective_flip");
        }
        return;
    }
    if (sym == CW_SYM_E6) {
        ZF_ASSERT(d >= 4U && (d & 1U) == 0U, "e6 symmetry requires even dimension d >= 4 (e.g. d=6)");
        for (uint32_t c = 0U; c + 1U < d - 1U; ++c) {
            cw_check_swap_gen(ls, c, c + 1U, "E6_D5_swap");
        }
        cw_check_flip2_gen(ls, 0U, 1U, "E6_D5_double_flip");
        cw_check_flip2_gen(ls, 0U, d - 1U, "E6_coupled_last_flip");
        return;
    }
    if (sym == CW_SYM_PROD_BC) {
        ZF_ASSERT(sym_split >= 1U && sym_split < d, "prod_bc requires 1 <= sym_split < d");
        for (uint32_t c = 0U; c + 1U < sym_split; ++c) {
            cw_check_swap_gen(ls, c, c + 1U, "prod_bc_block1_swap");
        }
        for (uint32_t c = sym_split; c + 1U < d; ++c) {
            cw_check_swap_gen(ls, c, c + 1U, "prod_bc_block2_swap");
        }
        cw_check_flip1_gen(ls, 0U, "prod_bc_block1_flip");
        cw_check_flip1_gen(ls, sym_split, "prod_bc_block2_flip");
        return;
    }
    if (sym == CW_SYM_PROD_D1) {
        ZF_ASSERT(d >= 4U, "prod_d1 requires d >= 4");
        for (uint32_t c = 0U; c + 1U < d - 1U; ++c) {
            cw_check_swap_gen(ls, c, c + 1U, "prod_d1_swap");
        }
        cw_check_flip2_gen(ls, 0U, 1U, "prod_d1_double_flip");
        return;
    }
    if (sym == CW_SYM_E8) {
        ZF_ASSERT(d == 8U, "e8 symmetry requires dimension d == 8");
        for (uint32_t c = 0U; c + 1U < 8U; ++c) {
            cw_check_swap_gen(ls, c, c + 1U, "E8_D8_swap");
        }
        cw_check_flip2_gen(ls, 0U, 1U, "E8_D8_double_flip");
        cw_check_e8_halfspinor_gen(ls, "E8_halfspinor_reflection");
        return;
    }
}

/* ============================================================================
 * Exact S^2 Cube-Face Measure Histogram Builder (Symmetry + pthreads)
 * ============================================================================ */

typedef struct {
    u128 c_sq_lo_q60;
    u128 c_sq_hi_q60;
    int64_t hole_vec[3];
    uint64_t total_cells;
    u128 hist_mu_q60[CW_HIST_BINS + 1U];
} cw_s2_factor_t;

static void cw_eval_s2_cell(const cw_lineset_t *ls, uint32_t face,
                            int64_t lo0, int64_t hi0, int64_t lo1, int64_t hi1,
                            int64_t G, u128 *g_lo_q60_out, u128 *g_mid_q60_out,
                            int64_t mid_vec_out[3], u128 *mu_hi_q60_out) {
    uint32_t c0 = (face == 0U) ? 1U : 0U;
    uint32_t c1 = (face == 2U) ? 1U : 2U;

    int64_t m0 = (lo0 + hi0) / 2LL;
    int64_t m1 = (lo1 + hi1) / 2LL;
    mid_vec_out[face] = G;
    mid_vec_out[c0] = m0;
    mid_vec_out[c1] = m1;

    int64_t a0_max = (lo0 < 0 ? -lo0 : lo0);
    int64_t b0_max = (hi0 < 0 ? -hi0 : hi0);
    int64_t y0_max = (a0_max > b0_max) ? a0_max : b0_max;
    int64_t y0_min = (lo0 <= 0 && hi0 >= 0) ? 0LL : ((a0_max < b0_max) ? a0_max : b0_max);

    int64_t a1_max = (lo1 < 0 ? -lo1 : lo1);
    int64_t b1_max = (hi1 < 0 ? -hi1 : hi1);
    int64_t y1_max = (a1_max > b1_max) ? a1_max : b1_max;
    int64_t y1_min = (lo1 <= 0 && hi1 >= 0) ? 0LL : ((a1_max < b1_max) ? a1_max : b1_max);

    u128 R2_max = (u128)G * (u128)G + (u128)y0_max * (u128)y0_max + (u128)y1_max * (u128)y1_max;
    u128 R2_min = (u128)G * (u128)G + (u128)y0_min * (u128)y0_min + (u128)y1_min * (u128)y1_min;
    u128 R2_mid = (u128)G * (u128)G + (u128)(m0 < 0 ? -m0 : m0) * (u128)(m0 < 0 ? -m0 : m0)
                                    + (u128)(m1 < 0 ? -m1 : m1) * (u128)(m1 < 0 ? -m1 : m1);

    u128 best_m_sq = 0U;
    u128 best_N = 1U;
    u128 mid_best_d_sq = 0U;
    u128 mid_best_N = 1U;

    for (uint32_t j = 0U; j < ls->k; ++j) {
        i128 vr = (i128)ls->v[j][face];
        i128 v0 = (i128)ls->v[j][c0];
        i128 v1 = (i128)ls->v[j][c1];

        i128 t0a = v0 * (i128)lo0, t0b = v0 * (i128)hi0;
        i128 t1a = v1 * (i128)lo1, t1b = v1 * (i128)hi1;
        i128 d_lo = vr * (i128)G + (t0a < t0b ? t0a : t0b) + (t1a < t1b ? t1a : t1b);
        i128 d_hi = vr * (i128)G + (t0a > t0b ? t0a : t0b) + (t1a > t1b ? t1a : t1b);

        u128 mj = 0U;
        if (d_lo > 0) mj = (u128)d_lo;
        else if (d_hi < 0) mj = zf_i128_abs_u128(d_hi);

        if (mj > 0U) {
            u128 m_sq = mj * mj;
            if (best_m_sq == 0U ||
                u256_cmp(u128_mul_u256(m_sq, best_N), u128_mul_u256(best_m_sq, ls->norm_sq[j])) > 0) {
                best_m_sq = m_sq;
                best_N = ls->norm_sq[j];
            }
        }

        i128 d_mid = vr * (i128)G + v0 * (i128)m0 + v1 * (i128)m1;
        u128 am = zf_i128_abs_u128(d_mid);
        if (am > 0U) {
            u128 am_sq = am * am;
            if (mid_best_d_sq == 0U ||
                u256_cmp(u128_mul_u256(am_sq, mid_best_N), u128_mul_u256(mid_best_d_sq, ls->norm_sq[j])) > 0) {
                mid_best_d_sq = am_sq;
                mid_best_N = ls->norm_sq[j];
            }
        }
    }

    u128 best_lo_q60 = 0U;
    if (best_m_sq > 0U) {
        u256 num = u256_shl(u256_from_u128(best_m_sq), 60U);
        u256 den = u128_mul_u256(R2_max, best_N);
        u256 q, r_rem;
        u256_divmod(num, den, &q, &r_rem);
        best_lo_q60 = (q.hi == 0U) ? q.lo : ((u128)1U << 60U);
    }

    u128 best_mid_q60 = 0U;
    if (mid_best_d_sq > 0U) {
        u256 num = u256_shl(u256_from_u128(mid_best_d_sq), 60U);
        u256 den = u128_mul_u256(R2_mid, mid_best_N);
        u256 q, r_rem;
        u256_divmod(num, den, &q, &r_rem);
        if (!u256_is_zero(r_rem)) q = u256_add_checked(q, u256_from_u64(1ULL));
        best_mid_q60 = (q.hi == 0U) ? q.lo : ((u128)1U << 60U);
    }

    u128 rmin_q10 = zf_isqrt_u128_floor(R2_min << 20U);
    ZF_ASSERT(rmin_q10 > 0U, "R2_min sqrt zero");
    u256 den_mu = u128_mul_u256((u128)2U * (u128)CW_PI_LO, R2_min);
    ZF_ASSERT(den_mu.hi == 0U, "den_mu intermediate overflow");
    den_mu = u128_mul_u256(den_mu.lo, rmin_q10);

    u128 area_int = (u128)(uint64_t)(hi0 - lo0) * (u128)(uint64_t)(hi1 - lo1) * (u128)(uint64_t)G;
    u256 num_mu = u256_shl(u256_from_u128(area_int), 100U);
    u256 mu_q, mu_r;
    u256_divmod(num_mu, den_mu, &mu_q, &mu_r);
    if (!u256_is_zero(mu_r)) mu_q = u256_add_checked(mu_q, u256_from_u64(1ULL));
    ZF_ASSERT(mu_q.hi == 0U, "mu_hi_q60 overflowed u128");

    *g_lo_q60_out = best_lo_q60;
    *g_mid_q60_out = best_mid_q60;
    *mu_hi_q60_out = mu_q.lo;
}

typedef struct {
    uint32_t face;
    uint32_t i_idx;
    uint32_t j_begin;
    uint32_t j_end;
    uint32_t mult_normal;
    uint32_t diag_j;      /* UINT32_MAX if no special diagonal multiplicity */
    uint32_t mult_diag;
} cw_s2_row_task_t;

typedef struct {
    const cw_lineset_t *ls;
    const cw_s2_row_task_t *tasks;
    uint32_t task_begin;
    uint32_t task_end;
    int64_t G;
    u128 *bin_mu;
    u128 min_lo;
    u128 min_hi;
    int64_t hole_vec[3];
    u128 cells_done;
} cw_s2_worker_t;

static void *cw_s2_worker_fn(void *arg) {
    cw_s2_worker_t *w = (cw_s2_worker_t *)arg;
    const cw_lineset_t *ls = w->ls;
    const int64_t G = w->G;
    u128 *bin_mu = w->bin_mu;

    u128 min_lo = ((u128)1U << 60U);
    u128 min_hi = ((u128)1U << 60U);
    int64_t hole_vec[3] = {0, 0, 0};
    u128 cells_done = 0U;

    for (uint32_t t = w->task_begin; t < w->task_end; ++t) {
        const cw_s2_row_task_t *tk = &w->tasks[t];
        int64_t lo0 = -G + 2LL * (int64_t)tk->i_idx;
        int64_t hi0 = lo0 + 2LL;
        for (uint32_t j = tk->j_begin; j < tk->j_end; ++j) {
            int64_t lo1 = -G + 2LL * (int64_t)j;
            int64_t hi1 = lo1 + 2LL;
            uint32_t mult = (j == tk->diag_j) ? tk->mult_diag : tk->mult_normal;

            u128 g_lo_q60 = 0U, g_mid_q60 = 0U, mu_hi_q60 = 0U;
            int64_t mid_vec[3];
            cw_eval_s2_cell(ls, tk->face, lo0, hi0, lo1, hi1, G, &g_lo_q60, &g_mid_q60, mid_vec, &mu_hi_q60);

            if (g_lo_q60 < min_lo) min_lo = g_lo_q60;
            if (g_mid_q60 < min_hi) {
                min_hi = g_mid_q60;
                hole_vec[0] = mid_vec[0];
                hole_vec[1] = mid_vec[1];
                hole_vec[2] = mid_vec[2];
            }

            uint64_t g_sqrt_q30 = zf_isqrt_u128_floor(g_lo_q60);
            uint32_t bin = (g_sqrt_q30 >= ZF_Q30_ONE) ? CW_HIST_BINS : (uint32_t)(g_sqrt_q30 >> CW_BIN_SHIFT);
            bin_mu[bin] += (u128)mult * mu_hi_q60;
            cells_done += (u128)mult;
        }
    }

    w->min_lo = min_lo;
    w->min_hi = min_hi;
    w->hole_vec[0] = hole_vec[0];
    w->hole_vec[1] = hole_vec[1];
    w->hole_vec[2] = hole_vec[2];
    w->cells_done = cells_done;
    return NULL;
}

static void cw_build_s2_factor(const cw_lineset_t *ls, uint32_t n_grid,
                               cw_s2_sym_t sym, uint32_t n_threads,
                               cw_s2_factor_t *out) {
    ZF_ASSERT(ls->d == 3U, "S^2 factor requires d == 3");
    ZF_ASSERT(n_grid >= 8U && n_grid <= 1024U && (n_grid & 1U) == 0U, "n_grid must be even in [8, 1024]");
    cw_verify_s2_symmetry(ls, sym);
    memset(out, 0, sizeof(*out));

    int64_t G = (int64_t)n_grid;
    uint32_t half = n_grid / 2U;
    uint32_t max_tasks = 3U * n_grid;
    cw_s2_row_task_t *tasks = (cw_s2_row_task_t *)calloc(max_tasks, sizeof(cw_s2_row_task_t));
    u128 *bin_mu = (u128 *)calloc(CW_HIST_BINS + 1U, sizeof(u128));
    ZF_ASSERT(tasks != NULL && bin_mu != NULL, "OOM in cw_build_s2_factor");

    uint32_t n_tasks = 0U;
    if (sym == CW_S2_SYM_NONE) {
        for (uint32_t face = 0U; face < 3U; ++face) {
            for (uint32_t i = 0U; i < n_grid; ++i) {
                cw_s2_row_task_t tk = {face, i, 0U, n_grid, 1U, UINT32_MAX, 1U};
                tasks[n_tasks++] = tk;
            }
        }
    } else if (sym == CW_S2_SYM_DIHEDRAL) {
        /* Reflection y -> -y: face 0 (c0=y>=0), face 1 (c0=x>=0 via -I), face 2 (c1=y>=0) */
        for (uint32_t i = half; i < n_grid; ++i) {
            cw_s2_row_task_t tk = {0U, i, 0U, n_grid, 2U, UINT32_MAX, 2U};
            tasks[n_tasks++] = tk;
        }
        for (uint32_t i = half; i < n_grid; ++i) {
            cw_s2_row_task_t tk = {1U, i, 0U, n_grid, 2U, UINT32_MAX, 2U};
            tasks[n_tasks++] = tk;
        }
        for (uint32_t i = 0U; i < n_grid; ++i) {
            cw_s2_row_task_t tk = {2U, i, half, n_grid, 2U, UINT32_MAX, 2U};
            tasks[n_tasks++] = tk;
        }
    } else if (sym == CW_S2_SYM_SIGN) {
        for (uint32_t face = 0U; face < 3U; ++face) {
            for (uint32_t i = half; i < n_grid; ++i) {
                cw_s2_row_task_t tk = {face, i, half, n_grid, 4U, UINT32_MAX, 4U};
                tasks[n_tasks++] = tk;
            }
        }
    } else if (sym == CW_S2_SYM_TH) {
        for (uint32_t i = half; i < n_grid; ++i) {
            cw_s2_row_task_t tk = {0U, i, half, n_grid, 12U, UINT32_MAX, 12U};
            tasks[n_tasks++] = tk;
        }
    } else if (sym == CW_S2_SYM_BC) {
        for (uint32_t i = half; i < n_grid; ++i) {
            cw_s2_row_task_t tk = {0U, i, half, i + 1U, 24U, i, 12U};
            tasks[n_tasks++] = tk;
        }
    }

    uint32_t eff_t = n_threads;
    if (eff_t < 1U) eff_t = 1U;
    if (eff_t > CW_MAX_THREADS) eff_t = CW_MAX_THREADS;
    if (eff_t > n_tasks) eff_t = n_tasks;

    u128 min_lo = ((u128)1U << 60U);
    u128 min_hi = ((u128)1U << 60U);
    u128 cells_done = 0U;

    if (eff_t == 1U) {
        cw_s2_worker_t w;
        memset(&w, 0, sizeof(w));
        w.ls = ls;
        w.tasks = tasks;
        w.task_begin = 0U;
        w.task_end = n_tasks;
        w.G = G;
        w.bin_mu = bin_mu;
        cw_s2_worker_fn(&w);
        min_lo = w.min_lo;
        min_hi = w.min_hi;
        out->hole_vec[0] = w.hole_vec[0];
        out->hole_vec[1] = w.hole_vec[1];
        out->hole_vec[2] = w.hole_vec[2];
        cells_done = w.cells_done;
    } else {
        cw_s2_worker_t workers[CW_MAX_THREADS];
        pthread_t tids[CW_MAX_THREADS];
        for (uint32_t t = 0U; t < eff_t; ++t) {
            memset(&workers[t], 0, sizeof(workers[t]));
            workers[t].ls = ls;
            workers[t].tasks = tasks;
            workers[t].task_begin = (uint32_t)(((uint64_t)n_tasks * (uint64_t)t) / (uint64_t)eff_t);
            workers[t].task_end = (uint32_t)(((uint64_t)n_tasks * (uint64_t)(t + 1U)) / (uint64_t)eff_t);
            workers[t].G = G;
            workers[t].bin_mu = (u128 *)calloc(CW_HIST_BINS + 1U, sizeof(u128));
            ZF_ASSERT(workers[t].bin_mu != NULL, "OOM allocating per-thread S^2 bin_mu");
            int rc = pthread_create(&tids[t], NULL, cw_s2_worker_fn, &workers[t]);
            ZF_ASSERT(rc == 0, "pthread_create failed in cw_build_s2_factor");
        }
        for (uint32_t t = 0U; t < eff_t; ++t) {
            int rc = pthread_join(tids[t], NULL);
            ZF_ASSERT(rc == 0, "pthread_join failed in cw_build_s2_factor");
        }
        /* Fixed ascending worker-order reduction preserves exact tie-breaking */
        for (uint32_t t = 0U; t < eff_t; ++t) {
            if (workers[t].min_lo < min_lo) min_lo = workers[t].min_lo;
            if (workers[t].min_hi < min_hi) {
                min_hi = workers[t].min_hi;
                out->hole_vec[0] = workers[t].hole_vec[0];
                out->hole_vec[1] = workers[t].hole_vec[1];
                out->hole_vec[2] = workers[t].hole_vec[2];
            }
            cells_done += workers[t].cells_done;
            for (uint32_t b = 0U; b <= CW_HIST_BINS; ++b) {
                bin_mu[b] += workers[t].bin_mu[b];
            }
            free(workers[t].bin_mu);
        }
    }

    u128 expected_cells = (u128)3U * (u128)n_grid * (u128)n_grid;
    zf_domain_check_u128(cells_done, expected_cells, "S2_cube_faces");

    u128 acc = 0U;
    u128 q60_one = ((u128)1U << 60U);
    for (uint32_t b = 0U; b <= CW_HIST_BINS; ++b) {
        acc += bin_mu[b];
        out->hist_mu_q60[b] = (acc > q60_one) ? q60_one : acc;
    }
    free(tasks);
    free(bin_mu);

    out->c_sq_lo_q60 = min_lo;
    out->c_sq_hi_q60 = min_hi;
    out->total_cells = (uint64_t)expected_cells;
}

typedef struct {
    const cw_s2_factor_t *f1;
    uint64_t c2_lo;
    uint32_t m2;
    uint32_t m_a;
} cw_s2s1_band_ctx_t;

static u128 cw_s2s1_pcap_cb(uint64_t hi_n, uint64_t s_den, const void *ctx_v, uint64_t *act_out) {
    const cw_s2s1_band_ctx_t *ctx = (const cw_s2s1_band_ctx_t *)ctx_v;
    const uint32_t m_a = ctx->m_a;
    uint64_t s_hi_q30 = zf_q30_rat_hi(hi_n, s_den);
    u128 P_hi = 0U;
    uint64_t act = 0ULL;
    u128 ma3 = (u128)m_a * (u128)m_a * (u128)m_a;
    zf_part_t a_part = zf_part_init((i128)0, (i128)m_a);

    for (uint32_t k = 0U; k < m_a; ++k) {
        zf_part_step(&a_part, (i128)k, (i128)(k + 1U));
        uint64_t f1_val;
        if (k == m_a - 1U) {
            f1_val = ZF_Q30_ONE;
        } else {
            uint64_t om = zf_q30_rat_lo((uint64_t)(m_a - (k + 1U)), (uint64_t)m_a);
            if (s_hi_q30 >= om) f1_val = ZF_Q30_ONE;
            else f1_val = cw_F_S1_hi(zf_q30_sqrt_hi(zf_q30_div_hi(s_hi_q30, om)), ctx->c2_lo, ctx->m2);
        }
        if (f1_val == 0ULL) continue;

        u128 f2_q60;
        if (k == 0U) {
            f2_q60 = ((u128)1U << 60U);
        } else {
            uint64_t aL = zf_q30_rat_lo((uint64_t)k, (uint64_t)m_a);
            if (s_hi_q30 >= aL) f2_q60 = ((u128)1U << 60U);
            else {
                uint64_t arg2 = zf_q30_sqrt_hi(zf_q30_div_hi(s_hi_q30, aL));
                uint32_t bin = (arg2 >= ZF_Q30_ONE) ? CW_HIST_BINS : (uint32_t)(arg2 >> CW_BIN_SHIFT);
                f2_q60 = ctx->f1->hist_mu_q60[bin];
            }
        }
        if (f2_q60 == 0U) continue;
        act++;

        u128 k1 = (u128)(k + 1U), k0 = (u128)k;
        uint64_t aU32_hi = (uint64_t)zf_isqrt_u128_ceil((((k1 * k1 * k1) << 60U) + ma3 - (u128)1U) / ma3);
        uint64_t aL32_lo = zf_isqrt_u128_floor(((k0 * k0 * k0) << 60U) / ma3);
        uint64_t da_hi = aU32_hi - aL32_lo;

        u256 prod = u128_mul_u256((u128)da_hi * (u128)f1_val, f2_q60);
        u256 mask60 = u256_from_u128((((u128)1U) << 60U) - (u128)1U);
        u256 contrib = u256_shr(u256_add_checked(prod, mask60), 60U);
        ZF_ASSERT(contrib.hi == 0U, "product-s2s1 contrib overflow");
        P_hi += contrib.lo;
    }
    zf_part_finish(&a_part, "s2s1_a_domain");
    if (act_out) *act_out = act;
    return P_hi;
}

static int cw_run_product_s2s1(const char *file1, uint32_t m2, uint32_t n_grid,
                               uint32_t m_a, uint32_t nbands, uint64_t v_div,
                               cw_s2_sym_t sym1, uint32_t n_threads,
                               cw_band_mode_t band_mode,
                               const uint64_t *custom_knots, uint32_t n_custom_knots,
                               int probe_mode) {
    cw_verify_constants();
    cw_self_check_enclosure();
    cw_lineset_t ls1;
    cw_load_lineset(file1, &ls1);
    ZF_ASSERT(ls1.d == 3U, "product-s2s1 requires d=3 line set");

    uint64_t c2_sq_lo = 0ULL, c2_sq_hi = 0ULL, c2_lo = 0ULL;
    cw_s1_mgon_params(m2, &c2_sq_lo, &c2_sq_hi, &c2_lo);

    cw_s2_factor_t *f1 = (cw_s2_factor_t *)calloc(1U, sizeof(cw_s2_factor_t));
    ZF_ASSERT(f1 != NULL, "OOM for S^2 factor");
    cw_build_s2_factor(&ls1, n_grid, sym1, n_threads, f1);

    u128 c1_sq_lo_q60 = f1->c_sq_lo_q60;
    u128 c2_sq_lo_q60 = ((u128)c2_sq_lo) << 30U;
    u128 c2_sq_hi_q60 = ((u128)c2_sq_hi) << 30U;

    u256 s0_lo_256, s0_hi_256, rem_u;
    if (c1_sq_lo_q60 == 0U) {
        s0_lo_256 = u256_zero();
    } else {
        u256_divmod(u128_mul_u256(c1_sq_lo_q60, c2_sq_lo_q60),
                    u256_from_u128(c1_sq_lo_q60 + c2_sq_lo_q60), &s0_lo_256, &rem_u);
    }
    if (f1->c_sq_hi_q60 == 0U) {
        s0_hi_256 = u256_zero();
    } else {
        u256_divmod(u128_mul_u256(f1->c_sq_hi_q60, c2_sq_hi_q60),
                    u256_from_u128(f1->c_sq_hi_q60 + c2_sq_hi_q60), &s0_hi_256, &rem_u);
        if (!u256_is_zero(rem_u)) s0_hi_256 = u256_add_checked(s0_hi_256, u256_from_u64(1ULL));
    }

    u128 s0_lo_q60 = s0_lo_256.lo;
    u128 s0_hi_q60 = s0_hi_256.lo;
    uint64_t s0_den_rat = 100000ULL;
    uint64_t s0_num_rat = (uint64_t)(u256_shr(u256_mul_u64(u256_from_u128(s0_lo_q60), s0_den_rat), 60U).lo);

    char b_lo[64], b_hi[64], b_c1l[64], b_c1h[64];
    format_q60_floor(s0_lo_q60, b_lo, sizeof(b_lo));
    format_q60_ceil(s0_hi_q60, b_hi, sizeof(b_hi));
    format_q60_floor(c1_sq_lo_q60, b_c1l, sizeof(b_c1l));
    format_q60_ceil(f1->c_sq_hi_q60, b_c1h, sizeof(b_c1h));

    printf("=== General d=5 Product S^2(+)S^1 Pure-Integer Certifier ===\n");
    printf("Lines: k=%u (%u on S^2 [sym=%s] + %u on S^1), n_grid=%u (%llu cells), M_A=%u\n",
           ls1.k + m2, ls1.k, cw_s2_sym_name(sym1), m2, n_grid, (unsigned long long)f1->total_cells, m_a);
    printf("S^2 factor: c_1^2 in [%s, %s] (hole witness [%lld, %lld, %lld])\n",
           b_c1l, b_c1h, (long long)f1->hole_vec[0], (long long)f1->hole_vec[1], (long long)f1->hole_vec[2]);
    printf("Product s_0 in [%s, %s] (s_0_rat=%llu/100000 vs s_zvol=3/8=0.375000000, s_max=2/5=0.400000000)\n",
           b_lo, b_hi, (unsigned long long)s0_num_rat);

    if (5ULL * s0_num_rat > 2ULL * s0_den_rat) {
        printf("Worst ratio: 0.0000 (deterministic covering s_0 > s_max = 2/5)\n");
        printf("STATUS: CERTIFIED\n");
        free(f1);
        return 0;
    }

    if (8ULL * s0_num_rat <= 3ULL * s0_den_rat) {
        int true_obs = (u256_cmp(u256_mul_u64(u256_from_u128(s0_hi_q60), 8ULL),
                                 u256_shl(u256_from_u64(3ULL), 60U)) <= 0);
        printf("STATUS: %s\n", true_obs ? "OBSTRUCTED_ZERO_VOL" : "UNRESOLVED_GRID");
        free(f1);
        return probe_mode ? 0 : 1;
    }

    const uint64_t S_MAX_NUM = 40000ULL;
    if (s0_num_rat >= S_MAX_NUM) s0_num_rat = S_MAX_NUM - 1ULL;

    cw_s2s1_band_ctx_t bctx = {f1, c2_lo, m2, m_a};
    cw_band_t bands[CW_MAX_BANDS];
    uint32_t eff_nbands = cw_build_haar_bands(5U, s0_num_rat, S_MAX_NUM, s0_den_rat, v_div, nbands,
                                              band_mode, custom_knots, n_custom_knots,
                                              cw_s2s1_pcap_cb, &bctx, bands);

    zf_part_t s_part = zf_part_init((i128)s0_num_rat, (i128)S_MAX_NUM);
    uint64_t worst_bp = 0ULL;
    int all_ok = 1;

    for (uint32_t b = 0U; b < eff_nbands; ++b) {
        zf_part_step(&s_part, (i128)bands[b].lo_n, (i128)bands[b].hi_n);
        u128 P_hi = bands[b].P_hi;
        u128 V_lo = bands[b].V_lo;
        uint64_t r_bp = (V_lo > 0U)
            ? (uint64_t)((P_hi * 10000ULL + V_lo - (u128)1U) / V_lo)
            : 999999ULL;
        if (r_bp > worst_bp) worst_bp = r_bp;
        if (P_hi >= V_lo) all_ok = 0;
    }
    zf_part_finish(&s_part, "s2s1_s_domain");
    free(f1);

    printf("Worst %u-band ratio <= %llu.%04llu\n",
           eff_nbands, (unsigned long long)(worst_bp / 10000ULL), (unsigned long long)(worst_bp % 10000ULL));
    printf("STATUS: %s\n", all_ok ? "CERTIFIED" : "BAND_RATIO_GE_1");
    return (all_ok || probe_mode) ? 0 : 1;
}

typedef struct {
    const cw_s2_factor_t *f1;
    const cw_s2_factor_t *f2;
    uint32_t m_a;
    u128 eight_over_pi_hi_q30;
} cw_s2s2_band_ctx_t;

static u128 cw_s2s2_pcap_cb(uint64_t hi_n, uint64_t s_den, const void *ctx_v, uint64_t *act_out) {
    const cw_s2s2_band_ctx_t *ctx = (const cw_s2s2_band_ctx_t *)ctx_v;
    const uint32_t m_a = ctx->m_a;
    uint64_t s_hi_q30 = zf_q30_rat_hi(hi_n, s_den);
    u128 P_hi = 0U;
    uint64_t act = 0ULL;
    zf_part_t a_part = zf_part_init((i128)0, (i128)m_a);

    for (uint32_t k = 0U; k < m_a; ++k) {
        zf_part_step(&a_part, (i128)k, (i128)(k + 1U));

        u128 fv1, fv2;
        if (k == 0U) {
            fv1 = ((u128)1U << 60U);
        } else {
            uint64_t aL = zf_q30_rat_lo((uint64_t)k, (uint64_t)m_a);
            if (s_hi_q30 >= aL) fv1 = ((u128)1U << 60U);
            else {
                uint64_t arg1 = zf_q30_sqrt_hi(zf_q30_div_hi(s_hi_q30, aL));
                uint32_t bin1 = (arg1 >= ZF_Q30_ONE) ? CW_HIST_BINS : (uint32_t)(arg1 >> CW_BIN_SHIFT);
                fv1 = ctx->f1->hist_mu_q60[bin1];
            }
        }
        if (fv1 == 0U) continue;

        if (k == m_a - 1U) {
            fv2 = ((u128)1U << 60U);
        } else {
            uint64_t om = zf_q30_rat_lo((uint64_t)(m_a - (k + 1U)), (uint64_t)m_a);
            if (s_hi_q30 >= om) fv2 = ((u128)1U << 60U);
            else {
                uint64_t arg2 = zf_q30_sqrt_hi(zf_q30_div_hi(s_hi_q30, om));
                uint32_t bin2 = (arg2 >= ZF_Q30_ONE) ? CW_HIST_BINS : (uint32_t)(arg2 >> CW_BIN_SHIFT);
                fv2 = ctx->f2->hist_mu_q60[bin2];
            }
        }
        if (fv2 == 0U) continue;
        act++;

        u128 max_prod_num, max_prod_den;
        if (2U * k <= m_a && m_a <= 2U * (k + 1U)) {
            max_prod_num = 1U;
            max_prod_den = 4U;
        } else if (2U * (k + 1U) < m_a) {
            max_prod_num = (u128)(k + 1U) * (u128)(m_a - (k + 1U));
            max_prod_den = (u128)m_a * (u128)m_a;
        } else {
            max_prod_num = (u128)k * (u128)(m_a - k);
            max_prod_den = (u128)m_a * (u128)m_a;
        }
        u128 pq60 = (((max_prod_num << 60U) + max_prod_den - (u128)1U) / max_prod_den);
        uint64_t peak_q30 = (uint64_t)zf_isqrt_u128_ceil(pq60);
        u128 w_hi_q60 = (ctx->eight_over_pi_hi_q30 * (u128)peak_q30 + (u128)m_a - (u128)1U) / (u128)m_a;

        u256 wf1 = u128_mul_u256(w_hi_q60, fv1);
        u256 mask60 = u256_from_u128((((u128)1U) << 60U) - (u128)1U);
        u256 wf1_q60 = u256_shr(u256_add_checked(wf1, mask60), 60U);
        ZF_ASSERT(wf1_q60.hi == 0U, "wf1 overflow");
        u256 wf12 = u128_mul_u256(wf1_q60.lo, fv2);
        u256 contrib = u256_shr(u256_add_checked(wf12, mask60), 60U);
        ZF_ASSERT(contrib.hi == 0U, "wf12 overflow");
        P_hi += contrib.lo;
    }
    zf_part_finish(&a_part, "s2s2_a_domain");
    if (act_out) *act_out = act;
    return P_hi;
}

static int cw_run_product_s2s2(const char *file1, const char *file2, uint32_t n_grid,
                               uint32_t m_a, uint32_t nbands, uint64_t v_div,
                               cw_s2_sym_t sym1, cw_s2_sym_t sym2, uint32_t n_threads,
                               cw_band_mode_t band_mode,
                               const uint64_t *custom_knots, uint32_t n_custom_knots,
                               int probe_mode) {
    cw_verify_constants();
    cw_self_check_enclosure();
    cw_lineset_t ls1, ls2;
    cw_load_lineset(file1, &ls1);
    cw_load_lineset(file2, &ls2);
    ZF_ASSERT(ls1.d == 3U && ls2.d == 3U, "product-s2s2 requires two d=3 line sets");

    cw_s2_factor_t *f1 = (cw_s2_factor_t *)calloc(1U, sizeof(cw_s2_factor_t));
    cw_s2_factor_t *f2 = (cw_s2_factor_t *)calloc(1U, sizeof(cw_s2_factor_t));
    ZF_ASSERT(f1 != NULL && f2 != NULL, "OOM for S^2 factors");
    cw_build_s2_factor(&ls1, n_grid, sym1, n_threads, f1);
    cw_build_s2_factor(&ls2, n_grid, sym2, n_threads, f2);

    u256 s0_lo_256, s0_hi_256, rem_u;
    if (f1->c_sq_lo_q60 == 0U || f2->c_sq_lo_q60 == 0U) {
        s0_lo_256 = u256_zero();
    } else {
        u256_divmod(u128_mul_u256(f1->c_sq_lo_q60, f2->c_sq_lo_q60),
                    u256_from_u128(f1->c_sq_lo_q60 + f2->c_sq_lo_q60), &s0_lo_256, &rem_u);
    }
    if (f1->c_sq_hi_q60 == 0U || f2->c_sq_hi_q60 == 0U) {
        s0_hi_256 = u256_zero();
    } else {
        u256_divmod(u128_mul_u256(f1->c_sq_hi_q60, f2->c_sq_hi_q60),
                    u256_from_u128(f1->c_sq_hi_q60 + f2->c_sq_hi_q60), &s0_hi_256, &rem_u);
        if (!u256_is_zero(rem_u)) s0_hi_256 = u256_add_checked(s0_hi_256, u256_from_u64(1ULL));
    }

    u128 s0_lo_q60 = s0_lo_256.lo;
    u128 s0_hi_q60 = s0_hi_256.lo;
    const uint64_t S_DEN = 120000ULL;
    const uint64_t S_ZVOL_NUM = 48000ULL;
    const uint64_t S_MAX_NUM = 50000ULL;
    uint64_t s0_num_rat = (uint64_t)(u256_shr(u256_mul_u64(u256_from_u128(s0_lo_q60), S_DEN), 60U).lo);

    char b_lo[64], b_hi[64], bc1[64], bc2[64];
    format_q60_floor(s0_lo_q60, b_lo, sizeof(b_lo));
    format_q60_ceil(s0_hi_q60, b_hi, sizeof(b_hi));
    format_q60_floor(f1->c_sq_lo_q60, bc1, sizeof(bc1));
    format_q60_floor(f2->c_sq_lo_q60, bc2, sizeof(bc2));

    printf("=== General d=6 Product S^2(+)S^2 Pure-Integer Certifier ===\n");
    printf("Lines: k=%u (%u [sym=%s] + %u [sym=%s] on S^2(+)S^2), n_grid=%u (%llu cells/factor), M_A=%u\n",
           ls1.k + ls2.k, ls1.k, cw_s2_sym_name(sym1), ls2.k, cw_s2_sym_name(sym2),
           n_grid, (unsigned long long)f1->total_cells, m_a);
    printf("Factors: c_1^2 >= %s, c_2^2 >= %s\n", bc1, bc2);
    printf("Product s_0 in [%s, %s] (s_0_rat=%llu/120000 vs s_zvol=48000/120000, s_max=50000/120000)\n",
           b_lo, b_hi, (unsigned long long)s0_num_rat);

    if (s0_num_rat > S_MAX_NUM) {
        printf("Worst ratio: 0.0000 (deterministic covering s_0 > s_max = 5/12)\n");
        printf("STATUS: CERTIFIED\n");
        free(f1);
        free(f2);
        return 0;
    }

    if (s0_num_rat <= S_ZVOL_NUM) {
        int true_obs = (u256_cmp(u256_mul_u64(u256_from_u128(s0_hi_q60), 5ULL),
                                 u256_shl(u256_from_u64(2ULL), 60U)) <= 0);
        printf("STATUS: %s\n", true_obs ? "OBSTRUCTED_ZERO_VOL" : "UNRESOLVED_GRID");
        free(f1);
        free(f2);
        return probe_mode ? 0 : 1;
    }

    if (s0_num_rat >= S_MAX_NUM) s0_num_rat = S_MAX_NUM - 1ULL;

    u128 eight_over_pi_hi_q30 = ((((u128)8U << 60U) + (u128)CW_PI_LO - (u128)1U) / (u128)CW_PI_LO);
    cw_s2s2_band_ctx_t bctx = {f1, f2, m_a, eight_over_pi_hi_q30};
    cw_band_t bands[CW_MAX_BANDS];
    uint32_t eff_nbands = cw_build_haar_bands(6U, s0_num_rat, S_MAX_NUM, S_DEN, v_div, nbands,
                                              band_mode, custom_knots, n_custom_knots,
                                              cw_s2s2_pcap_cb, &bctx, bands);

    zf_part_t s_part = zf_part_init((i128)s0_num_rat, (i128)S_MAX_NUM);
    uint64_t worst_bp = 0ULL;
    int all_ok = 1;

    for (uint32_t b = 0U; b < eff_nbands; ++b) {
        zf_part_step(&s_part, (i128)bands[b].lo_n, (i128)bands[b].hi_n);
        u128 P_hi = bands[b].P_hi;
        u128 V_lo = bands[b].V_lo;
        uint64_t r_bp = (V_lo > 0U)
            ? (uint64_t)((P_hi * 10000ULL + V_lo - (u128)1U) / V_lo)
            : 999999ULL;
        if (r_bp > worst_bp) worst_bp = r_bp;

        char bp[64], bv[64];
        format_q60_ceil(P_hi, bp, sizeof(bp));
        format_q60_floor(V_lo, bv, sizeof(bv));
        printf("  Band %2u [%5llu, %5llu]/120000: P_hi=%s %s V_lo=%s (ratio<=%llu.%04llu)\n",
               b + 1U, (unsigned long long)bands[b].lo_n, (unsigned long long)bands[b].hi_n,
               bp, (P_hi < V_lo) ? "<" : ">=", bv,
               (unsigned long long)(r_bp / 10000ULL), (unsigned long long)(r_bp % 10000ULL));

        if (P_hi >= V_lo) {
            all_ok = 0;
            if (!probe_mode) {
                free(f1);
                free(f2);
                cw_die("d=6 S^2(+)S^2 band inequality P_cap_hi(s_U) < 2 V_CB_lo(s_L) FAILED!");
            }
        }
    }
    zf_part_finish(&s_part, "s2s2_s_domain");
    free(f1);
    free(f2);

    printf("Worst %u-band ratio <= %llu.%04llu\n",
           eff_nbands, (unsigned long long)(worst_bp / 10000ULL), (unsigned long long)(worst_bp % 10000ULL));
    printf("STATUS: %s\n", all_ok ? "CERTIFIED" : "BAND_RATIO_GE_1");
    return (all_ok || probe_mode) ? 0 : 1;
}

/* ============================================================================
 * Mode 3: General-d (d in [4, 10]) Symmetry-Quotiented Adaptive B&B Certifier
 *         with Spherical-Cap + Convex-Cone Vertex Pruning & Deterministic pthreads
 * ============================================================================ */

typedef struct {
    uint8_t face;
    uint8_t depth;
    uint8_t neg_last_grp;       /* 0 or group id whose final coordinate has negative sign */
    uint8_t grp[CW_MAX_DIM - 1U]; /* 0 = unsorted, >0 = S_r sorted magnitude group */
    int32_t lo[CW_MAX_DIM - 1U];
    int32_t hi[CW_MAX_DIM - 1U];
    uint64_t mult;              /* exact Weyl orbit multiplicity of this box */
    u128 g_lo_q60;
    u128 mu_hi_q60;             /* single-box spherical measure upper bound (Q60) */
    u128 wmu_hi_q60;            /* mult * mu_hi_q60 (heap priority & P_cap contribution) */
} cw_box_t;

typedef struct {
    cw_box_t *data;
    size_t len;
    size_t cap;
} cw_heap_t;

static void cw_vec_push(cw_heap_t *v, cw_box_t b) {
    if (v->len == v->cap) {
        size_t ncap = (v->cap == 0U) ? 256U : (v->cap * 2U);
        cw_box_t *nd = (cw_box_t *)realloc(v->data, ncap * sizeof(cw_box_t));
        ZF_ASSERT(nd != NULL, "OOM growing box vector");
        v->data = nd;
        v->cap = ncap;
    }
    v->data[v->len++] = b;
}

static int cw_box_higher_prio(const cw_box_t *a, const cw_box_t *b, u128 s_zvol_q60) {
    int a_low = (a->g_lo_q60 <= s_zvol_q60);
    int b_low = (b->g_lo_q60 <= s_zvol_q60);
    if (a_low != b_low) return a_low;
    if (a_low) {
        if (a->g_lo_q60 != b->g_lo_q60) return a->g_lo_q60 < b->g_lo_q60;
        return a->wmu_hi_q60 > b->wmu_hi_q60;
    }
    return a->wmu_hi_q60 > b->wmu_hi_q60;
}

static void cw_heap_push(cw_heap_t *h, cw_box_t b, u128 s_zvol_q60) {
    if (h->len == h->cap) {
        size_t ncap = (h->cap == 0U) ? 256U : (h->cap * 2U);
        cw_box_t *nd = (cw_box_t *)realloc(h->data, ncap * sizeof(cw_box_t));
        ZF_ASSERT(nd != NULL, "OOM growing branch-and-bound heap");
        h->data = nd;
        h->cap = ncap;
    }
    size_t i = h->len++;
    h->data[i] = b;
    while (i > 0U) {
        size_t p = (i - 1U) / 2U;
        if (!cw_box_higher_prio(&h->data[i], &h->data[p], s_zvol_q60)) break;
        cw_box_t tmp = h->data[p];
        h->data[p] = h->data[i];
        h->data[i] = tmp;
        i = p;
    }
}

static cw_box_t cw_heap_pop(cw_heap_t *h, u128 s_zvol_q60) {
    ZF_ASSERT(h->len > 0U, "pop from empty heap");
    cw_box_t top = h->data[0];
    h->len--;
    if (h->len > 0U) {
        h->data[0] = h->data[h->len];
        size_t i = 0U;
        for (;;) {
            size_t l = 2U * i + 1U;
            size_t r = l + 1U;
            size_t best = i;
            if (l < h->len && cw_box_higher_prio(&h->data[l], &h->data[best], s_zvol_q60)) best = l;
            if (r < h->len && cw_box_higher_prio(&h->data[r], &h->data[best], s_zvol_q60)) best = r;
            if (best == i) break;
            cw_box_t tmp = h->data[i];
            h->data[i] = h->data[best];
            h->data[best] = tmp;
            i = best;
        }
    }
    return top;
}

static u256 cw_box_dyadic_vol(const cw_box_t *b, uint32_t d) {
    u256 vol = u256_from_u64(1ULL);
    for (uint32_t c = 0U; c < d - 1U; ++c) {
        ZF_ASSERT(b->hi[c] > b->lo[c], "empty box edge");
        vol = u256_mul_u64(vol, (uint64_t)(b->hi[c] - b->lo[c]));
    }
    return vol;
}

static u256 cw_box_weighted_vol(const cw_box_t *b, uint32_t d) {
    ZF_ASSERT(b->mult >= 1ULL, "zero box multiplicity");
    return u256_mul_u64(cw_box_dyadic_vol(b, d), b->mult);
}

static int cw_is_neg_last(const cw_box_t *b, uint32_t m_dim, uint32_t idx) {
    uint8_t g = b->grp[idx];
    if (g == 0U || g != b->neg_last_grp) return 0;
    for (uint32_t c = idx + 1U; c < m_dim; ++c) {
        if (b->grp[c] == g) return 0;
    }
    return 1;
}

static void cw_coord_mag_interval(const cw_box_t *b, uint32_t m_dim, uint32_t idx,
                                  int32_t *a_lo_out, int32_t *a_hi_out) {
    if (cw_is_neg_last(b, m_dim, idx)) {
        ZF_ASSERT(b->hi[idx] <= 0 && b->lo[idx] < b->hi[idx], "neg_last coord must be <= 0");
        *a_lo_out = -b->hi[idx];
        *a_hi_out = -b->lo[idx];
    } else {
        ZF_ASSERT(b->lo[idx] >= 0 && b->lo[idx] < b->hi[idx], "sorted coord must be >= 0");
        *a_lo_out = b->lo[idx];
        *a_hi_out = b->hi[idx];
    }
}

/* Split box `cur` preserving exact Weyl tie-run orbit partition & u256 weighted volume.
 * Returns number of children produced (0 if unsplittable, 2 for unsorted/singleton, r+1 for r-tie-run).
 */
static uint32_t cw_split_box(const cw_box_t *cur, uint32_t d, uint32_t max_depth,
                             cw_box_t children_out[CW_MAX_DIM]) {
    const uint32_t m_dim = d - 1U;
    uint32_t split_c = 0U;
    int32_t best_w = cur->hi[0] - cur->lo[0];
    for (uint32_t c = 1U; c < m_dim; ++c) {
        int32_t w = cur->hi[c] - cur->lo[c];
        if (w > best_w) {
            best_w = w;
            split_c = c;
        }
    }
    if ((uint32_t)cur->depth >= max_depth || best_w <= 2) {
        return 0U;
    }

    uint8_t g = cur->grp[split_c];
    u256 parent_wvol = cw_box_weighted_vol(cur, d);

    if (g == 0U) {
        int32_t mid = cur->lo[split_c] + (best_w / 2);
        children_out[0] = *cur;
        children_out[1] = *cur;
        children_out[0].hi[split_c] = mid;
        children_out[1].lo[split_c] = mid;
        children_out[0].depth = (uint8_t)(cur->depth + 1U);
        children_out[1].depth = (uint8_t)(cur->depth + 1U);
        u256 sum_w = u256_add_checked(cw_box_weighted_vol(&children_out[0], d),
                                      cw_box_weighted_vol(&children_out[1], d));
        ZF_ASSERT(u256_eq(sum_w, parent_wvol), "binary split volume conservation failed");
        return 2U;
    }

    /* Sorted Weyl group g > 0: find contiguous tie-run with identical magnitude interval */
    int32_t a_lo = 0, a_hi = 0;
    cw_coord_mag_interval(cur, m_dim, split_c, &a_lo, &a_hi);
    uint32_t r_start = split_c;
    while (r_start > 0U && cur->grp[r_start - 1U] == g) {
        int32_t plo = 0, phi = 0;
        cw_coord_mag_interval(cur, m_dim, r_start - 1U, &plo, &phi);
        if (plo != a_lo || phi != a_hi) break;
        r_start--;
    }
    uint32_t r_end = split_c + 1U;
    while (r_end < m_dim && cur->grp[r_end] == g) {
        int32_t nlo = 0, nhi = 0;
        cw_coord_mag_interval(cur, m_dim, r_end, &nlo, &nhi);
        if (nlo != a_lo || nhi != a_hi) break;
        r_end++;
    }
    uint32_t r = r_end - r_start;
    ZF_ASSERT(r >= 1U && r <= m_dim && r <= CW_MAX_DIM - 1U, "invalid Weyl tie-run length");
    int32_t a_mid = a_lo + (a_hi - a_lo) / 2;
    ZF_ASSERT(a_mid > a_lo && a_mid < a_hi, "invalid tie-run midpoint");

    u256 sum_w = u256_zero();
    for (uint32_t q = 0U; q <= r; ++q) {
        cw_box_t ch = *cur;
        ch.depth = (uint8_t)(cur->depth + 1U);
        uint64_t bcoeff = CW_BINOM[r][q];
        ZF_ASSERT(bcoeff >= 1ULL && ch.mult <= UINT64_MAX / bcoeff, "multiplicity overflow");
        ch.mult = cur->mult * bcoeff;
        for (uint32_t idx = r_start; idx < r_end; ++idx) {
            int32_t mlo = (idx < r_start + q) ? a_mid : a_lo;
            int32_t mhi = (idx < r_start + q) ? a_hi : a_mid;
            if (cw_is_neg_last(&ch, m_dim, idx)) {
                ch.lo[idx] = -mhi;
                ch.hi[idx] = -mlo;
            } else {
                ch.lo[idx] = mlo;
                ch.hi[idx] = mhi;
            }
        }
        children_out[q] = ch;
        sum_w = u256_add_checked(sum_w, cw_box_weighted_vol(&children_out[q], d));
    }
    ZF_ASSERT(u256_eq(sum_w, parent_wvol), "Weyl tie-run split volume conservation failed");
    return r + 1U;
}

/* Sample a single exact integer point `pt` against all k lines to tighten `best_hole_q60`. */
static void cw_sample_point_hole(const cw_lineset_t *ls, const int64_t pt[CW_MAX_DIM],
                                 u128 *best_hole_q60, int64_t best_hole_vec[CW_MAX_DIM]) {
    const uint32_t d = ls->d;
    u128 R2 = 0U;
    for (uint32_t c = 0U; c < d; ++c) {
        int64_t ap = (pt[c] < 0LL) ? -pt[c] : pt[c];
        R2 += (u128)ap * (u128)ap;
    }
    if (R2 == 0U) return;

    u128 best_d_sq = 0U;
    u128 best_N = 1U;
    for (uint32_t j = 0U; j < ls->k; ++j) {
        i128 dp = 0;
        for (uint32_t c = 0U; c < d; ++c) {
            dp += (i128)ls->v[j][c] * (i128)pt[c];
        }
        u128 ad = zf_i128_abs_u128(dp);
        if (ad > 0U) {
            u128 ad_sq = ad * ad;
            if (best_d_sq == 0U ||
                u256_cmp(u128_mul_u256(ad_sq, best_N), u128_mul_u256(best_d_sq, ls->norm_sq[j])) > 0) {
                best_d_sq = ad_sq;
                best_N = ls->norm_sq[j];
            }
        }
    }

    u256 num = u256_shl(u256_from_u128(best_d_sq), 60U);
    u256 den = u128_mul_u256(R2, best_N);
    u256 q, rem_u;
    u256_divmod(num, den, &q, &rem_u);
    if (!u256_is_zero(rem_u)) q = u256_add_checked(q, u256_from_u64(1ULL));
    if (q.hi == 0U && q.lo < *best_hole_q60) {
        *best_hole_q60 = q.lo;
        for (uint32_t c = 0U; c < d; ++c) best_hole_vec[c] = pt[c];
    }
}

/* Evaluate box `b` on positive cube face `b->face` with:
 *   Tier 1: Fast O(kd) spherical-cap tangent-ball Cauchy-Schwarz enclosure
 *   Tier 2: Exact convex-cone vertex enclosure on top candidate lines
 * Returns 1 if strictly pruned (g_lo(B) > s_max_num / s_max_den), else 0.
 */
static int cw_eval_arb_box(const cw_lineset_t *ls, cw_box_t *b,
                           u128 two_over_sigma_hi_q60,
                           uint64_t s_max_num, uint64_t s_max_den,
                           u128 *best_hole_q60, int64_t best_hole_vec[CW_MAX_DIM]) {
    const uint32_t d = ls->d;
    const uint32_t m_dim = d - 1U;
    const int64_t G = CW_GRID_HALF;

    int64_t lo_d[CW_MAX_DIM], hi_d[CW_MAX_DIM], mid_d[CW_MAX_DIM];
    uint32_t var_c[CW_MAX_DIM - 1U];
    uint32_t ci = 0U;
    for (uint32_t c = 0U; c < d; ++c) {
        if (c == b->face) {
            lo_d[c] = G;
            hi_d[c] = G;
            mid_d[c] = G;
        } else {
            lo_d[c] = (int64_t)b->lo[ci];
            hi_d[c] = (int64_t)b->hi[ci];
            ZF_ASSERT(lo_d[c] >= 0LL || hi_d[c] <= 0LL, "box straddles orthant boundary");
            mid_d[c] = (lo_d[c] + hi_d[c]) / 2LL;
            var_c[ci] = c;
            ci++;
        }
    }

    u128 R2_min = 0U;
    u128 R2_mid = 0U;
    u128 rho2 = 0U;
    for (uint32_t c = 0U; c < d; ++c) {
        int64_t al = (lo_d[c] < 0LL) ? -lo_d[c] : lo_d[c];
        int64_t ah = (hi_d[c] < 0LL) ? -hi_d[c] : hi_d[c];
        int64_t amin = (al < ah) ? al : ah;
        int64_t amid = (mid_d[c] < 0LL) ? -mid_d[c] : mid_d[c];
        int64_t half_w = (hi_d[c] - lo_d[c] + 1LL) / 2LL;
        R2_min += (u128)amin * (u128)amin;
        R2_mid += (u128)amid * (u128)amid;
        rho2 += (u128)half_w * (u128)half_w;
    }

    /* Midpoint scan: track top-4 candidate lines maximizing <v_j, mid>^2 / ||v_j||^2 */
    enum { CW_TOP_K = 4 };
    uint32_t top_j[CW_TOP_K];
    int8_t top_sgn[CW_TOP_K];
    u128 top_dsq[CW_TOP_K];
    u128 top_N[CW_TOP_K];
    uint32_t n_top = 0U;

    for (uint32_t j = 0U; j < ls->k; ++j) {
        i128 dm = 0;
        for (uint32_t c = 0U; c < d; ++c) {
            dm += (i128)ls->v[j][c] * (i128)mid_d[c];
        }
        u128 am = zf_i128_abs_u128(dm);
        if (am == 0U) continue;
        u128 am_sq = am * am;
        int8_t sg = (dm > 0) ? 1 : -1;

        /* Insertion into tiny sorted top-K list (descending am_sq / norm_sq) */
        uint32_t pos = n_top;
        while (pos > 0U &&
               u256_cmp(u128_mul_u256(am_sq, top_N[pos - 1U]),
                        u128_mul_u256(top_dsq[pos - 1U], ls->norm_sq[j])) > 0) {
            if (pos < CW_TOP_K) {
                top_j[pos] = top_j[pos - 1U];
                top_sgn[pos] = top_sgn[pos - 1U];
                top_dsq[pos] = top_dsq[pos - 1U];
                top_N[pos] = top_N[pos - 1U];
            }
            pos--;
        }
        if (pos < CW_TOP_K) {
            top_j[pos] = j;
            top_sgn[pos] = sg;
            top_dsq[pos] = am_sq;
            top_N[pos] = ls->norm_sq[j];
            if (n_top < CW_TOP_K) n_top++;
        }
    }

    /* Update exact midpoint hole witness upper bound */
    u128 mid_c2_lo_q60 = 0U;
    if (n_top > 0U) {
        u256 num = u256_shl(u256_from_u128(top_dsq[0]), 60U);
        u256 den = u128_mul_u256(R2_mid, top_N[0]);
        u256 q, rem_u;
        u256_divmod(num, den, &q, &rem_u);
        mid_c2_lo_q60 = (q.hi == 0U) ? q.lo : ((u128)1U << 60U);
        u256 q_hi = u256_is_zero(rem_u) ? q : u256_add_checked(q, u256_from_u64(1ULL));
        if (q_hi.hi == 0U && q_hi.lo < *best_hole_q60) {
            *best_hole_q60 = q_hi.lo;
            for (uint32_t c = 0U; c < d; ++c) best_hole_vec[c] = mid_d[c];
        }
    } else {
        *best_hole_q60 = 0U;
        for (uint32_t c = 0U; c < d; ++c) best_hole_vec[c] = mid_d[c];
    }

    /* At shallow depth (<= 1), also sample innermost corner (catches face centers like E_6!)
     * and outermost corner (catches diagonal holes like D_6 / cross-polytope!).
     */
    if (b->depth <= 1U) {
        int64_t cor_in[CW_MAX_DIM], cor_out[CW_MAX_DIM];
        for (uint32_t c = 0U; c < d; ++c) {
            int64_t al = (lo_d[c] < 0LL) ? -lo_d[c] : lo_d[c];
            int64_t ah = (hi_d[c] < 0LL) ? -hi_d[c] : hi_d[c];
            cor_in[c] = (al <= ah) ? lo_d[c] : hi_d[c];
            cor_out[c] = (al >= ah) ? lo_d[c] : hi_d[c];
        }
        cw_sample_point_hole(ls, cor_in, best_hole_q60, best_hole_vec);
        cw_sample_point_hole(ls, cor_out, best_hole_q60, best_hole_vec);
    }

    /* Tier 1: Fast spherical-cap Cauchy-Schwarz enclosure around midpoint m */
    u128 best_g_lo_q60 = cw_cap_enclosure_lo_q60(mid_c2_lo_q60, rho2, R2_min);
    if (best_g_lo_q60 > 0U) {
        u256 lhs = u256_mul_u64(u256_from_u128(best_g_lo_q60), s_max_den);
        u256 rhs = u256_shl(u256_from_u64(s_max_num), 60U);
        if (u256_cmp(lhs, rhs) > 0) {
            b->g_lo_q60 = ((u128)1U << 60U);
            b->mu_hi_q60 = 0U;
            b->wmu_hi_q60 = 0U;
            return 1;
        }
    }

    /* Tier 2: Exact convex-cone vertex enclosure across all 2^{d-1} corners of box B.
     * Theorem: K(v, c) = {x : sgn * <x, v> >= c ||x|| ||v||} is a convex cone for c > 0,
     * so min_{x in B} <x, v>^2 / (||x||^2 ||v||^2) == min_{p in vert(B)} <p, v>^2 / (||p||^2 ||v||^2)
     * whenever sgn * <p, v> > 0 at every vertex p of B!
     */
    if (n_top > 0U) {
        const uint32_t n_verts = 1U << m_dim; /* <= 512 for d <= 10 */
        u128 v_r2[CW_MAX_VERTS];
        i128 dr2[CW_MAX_DIM - 1U];
        u128 base_r2 = (u128)G * (u128)G;
        for (uint32_t i = 0U; i < m_dim; ++i) {
            uint32_t c = var_c[i];
            i128 l2 = (i128)lo_d[c] * (i128)lo_d[c];
            i128 h2 = (i128)hi_d[c] * (i128)hi_d[c];
            base_r2 += (u128)l2;
            dr2[i] = h2 - l2;
        }
        v_r2[0] = base_r2;
        for (uint32_t i = 0U; i < m_dim; ++i) {
            uint32_t stride = 1U << i;
            for (uint32_t m = 0U; m < stride; ++m) {
                v_r2[m + stride] = (u128)((i128)v_r2[m] + dr2[i]);
            }
        }

        uint32_t worst_vert_mask = 0U;
        int have_worst_vert = 0;

        for (uint32_t t = 0U; t < n_top; ++t) {
            uint32_t j = top_j[t];
            int8_t sg = top_sgn[t];
            i128 v_dot[CW_MAX_VERTS];
            i128 ddot[CW_MAX_DIM - 1U];
            i128 base_dot = (i128)ls->v[j][b->face] * (i128)G;
            for (uint32_t i = 0U; i < m_dim; ++i) {
                uint32_t c = var_c[i];
                i128 vc = (i128)ls->v[j][c];
                base_dot += vc * (i128)lo_d[c];
                ddot[i] = vc * (i128)(hi_d[c] - lo_d[c]);
            }
            v_dot[0] = base_dot;
            for (uint32_t i = 0U; i < m_dim; ++i) {
                uint32_t stride = 1U << i;
                for (uint32_t m = 0U; m < stride; ++m) {
                    v_dot[m + stride] = v_dot[m] + ddot[i];
                }
            }

            int all_pos = 1;
            u128 min_dsq = 0U;
            u128 min_r2 = 1U;
            uint32_t w_mask = 0U;
            for (uint32_t m = 0U; m < n_verts; ++m) {
                i128 sd = (sg > 0) ? v_dot[m] : -v_dot[m];
                if (sd <= 0) {
                    all_pos = 0;
                    w_mask = m;
                    break;
                }
                u128 usd = (u128)sd;
                u128 dsq = usd * usd;
                if (m == 0U ||
                    u256_cmp(u128_mul_u256(dsq, min_r2), u128_mul_u256(min_dsq, v_r2[m])) < 0) {
                    min_dsq = dsq;
                    min_r2 = v_r2[m];
                    w_mask = m;
                }
            }
            if (t == 0U) {
                worst_vert_mask = w_mask;
                have_worst_vert = 1;
            }
            if (!all_pos) continue;

            /* Exact pruning test: min_dsq * s_max_den > s_max_num * min_r2 * norm_sq[j] */
            u256 lhs = u256_mul_u64(u256_from_u128(min_dsq), s_max_den);
            u256 rhs = u256_mul_u64(u128_mul_u256(min_r2, ls->norm_sq[j]), s_max_num);
            if (u256_cmp(lhs, rhs) > 0) {
                b->g_lo_q60 = ((u128)1U << 60U);
                b->mu_hi_q60 = 0U;
                b->wmu_hi_q60 = 0U;
                return 1;
            }

            /* Exact Q60 lower bound from convex-cone minimum vertex */
            u256 num = u256_shl(u256_from_u128(min_dsq), 60U);
            u256 den = u128_mul_u256(min_r2, ls->norm_sq[j]);
            u256 q, rem_u;
            u256_divmod(num, den, &q, &rem_u);
            u128 g_cone = (q.hi == 0U) ? q.lo : ((u128)1U << 60U);
            if (g_cone > best_g_lo_q60) best_g_lo_q60 = g_cone;
        }

        /* Sample the worst vertex of the best midpoint line as a deep-hole candidate at shallow depths */
        if (have_worst_vert && b->depth <= 5U) {
            int64_t wpt[CW_MAX_DIM];
            wpt[b->face] = G;
            for (uint32_t i = 0U; i < m_dim; ++i) {
                uint32_t c = var_c[i];
                wpt[c] = ((worst_vert_mask >> i) & 1U) ? hi_d[c] : lo_d[c];
            }
            cw_sample_point_hole(ls, wpt, best_hole_q60, best_hole_vec);
        }
    }

    b->g_lo_q60 = best_g_lo_q60;

    /* Certified UPPER bound on spherical measure of single box B in Q60 */
    uint64_t r_min_q30 = zf_isqrt_u128_floor(R2_min << 20U);
    ZF_ASSERT(r_min_q30 >= ZF_Q30_ONE, "R_min must be >= 1 on cube face");
    u128 r_pow_q30 = (u128)r_min_q30;
    for (uint32_t t = 1U; t < d; ++t) {
        r_pow_q30 = (r_pow_q30 * (u128)r_min_q30) >> ZF_Q30_SHIFT;
    }
    ZF_ASSERT(r_pow_q30 > 0U, "r_pow_q30 zero");

    u256 vol_int = cw_box_dyadic_vol(b, d);
    uint32_t vol_shift = CW_COORD_BITS * (d - 1U);
    u256 vol_q60_256;
    if (vol_shift <= 60U) {
        vol_q60_256 = u256_shl(vol_int, 60U - vol_shift);
    } else {
        uint32_t rsh = vol_shift - 60U;
        u256 mask = u256_sub(u256_shl(u256_from_u64(1ULL), rsh), u256_from_u64(1ULL));
        vol_q60_256 = u256_shr(u256_add_checked(vol_int, mask), rsh);
    }
    ZF_ASSERT(vol_q60_256.hi == 0U, "vol_q60 overflowed u128");

    u256 num_m = u128_mul_u256(two_over_sigma_hi_q60, vol_q60_256.lo);
    u256 den_m = u256_shl(u256_from_u128(r_pow_q30), 30U);
    u256 mu_q, mu_r;
    u256_divmod(num_m, den_m, &mu_q, &mu_r);
    if (!u256_is_zero(mu_r)) mu_q = u256_add_checked(mu_q, u256_from_u64(1ULL));
    ZF_ASSERT(mu_q.hi == 0U, "mu_hi_q60 overflow");
    b->mu_hi_q60 = mu_q.lo;

    u256 wmu = u256_mul_u64(u256_from_u128(b->mu_hi_q60), b->mult);
    ZF_ASSERT(wmu.hi == 0U, "weighted mu_hi_q60 overflow");
    b->wmu_hi_q60 = wmu.lo;
    return 0;
}

/* Build symmetry-quotiented root boxes for `sym` on partial cube boundary. */
static uint32_t cw_build_arb_roots(uint32_t d, cw_arb_sym_t sym, uint32_t sym_split,
                                   cw_box_t *roots_out, uint32_t max_roots) {
    const uint32_t m_dim = d - 1U;
    const int32_t G32 = (int32_t)CW_GRID_HALF;
    uint32_t n = 0U;

    if (sym == CW_SYM_NONE) {
        uint32_t n_orth = 1U << m_dim;
        ZF_ASSERT(d * n_orth <= max_roots, "root array too small for none symmetry");
        for (uint32_t face = 0U; face < d; ++face) {
            for (uint32_t mask = 0U; mask < n_orth; ++mask) {
                cw_box_t box;
                memset(&box, 0, sizeof(box));
                box.face = (uint8_t)face;
                box.mult = 1ULL;
                for (uint32_t c = 0U; c < m_dim; ++c) {
                    if ((mask >> c) & 1U) {
                        box.lo[c] = 0;
                        box.hi[c] = G32;
                    } else {
                        box.lo[c] = -G32;
                        box.hi[c] = 0;
                    }
                }
                roots_out[n++] = box;
            }
        }
        return n;
    }

    if (sym == CW_SYM_SIGN) {
        uint64_t mult = 1ULL << m_dim;
        for (uint32_t face = 0U; face < d; ++face) {
            cw_box_t box;
            memset(&box, 0, sizeof(box));
            box.face = (uint8_t)face;
            box.mult = mult;
            for (uint32_t c = 0U; c < m_dim; ++c) {
                box.lo[c] = 0;
                box.hi[c] = G32;
            }
            roots_out[n++] = box;
        }
        return n;
    }

    if (sym == CW_SYM_BC || (sym == CW_SYM_D && (d & 1U) == 1U)) {
        cw_box_t box;
        memset(&box, 0, sizeof(box));
        box.face = 0U;
        box.mult = (uint64_t)d * (1ULL << m_dim);
        for (uint32_t c = 0U; c < m_dim; ++c) {
            box.grp[c] = 1U;
            box.lo[c] = 0;
            box.hi[c] = G32;
        }
        roots_out[n++] = box;
        return n;
    }

    if (sym == CW_SYM_D || sym == CW_SYM_E8) {
        /* Even d (incl. W(D_8) < W(E_8) at d=8): two parity chambers on face 0 */
        uint64_t mult = (uint64_t)d * (1ULL << (m_dim - 1U));
        for (uint32_t par = 0U; par < 2U; ++par) {
            cw_box_t box;
            memset(&box, 0, sizeof(box));
            box.face = 0U;
            box.mult = mult;
            box.neg_last_grp = (uint8_t)(par == 1U ? 1U : 0U);
            for (uint32_t c = 0U; c < m_dim; ++c) {
                box.grp[c] = 1U;
                if (par == 1U && c == m_dim - 1U) {
                    box.lo[c] = -G32;
                    box.hi[c] = 0;
                } else {
                    box.lo[c] = 0;
                    box.hi[c] = G32;
                }
            }
            roots_out[n++] = box;
        }
        return n;
    }

    if (sym == CW_SYM_E6) {
        /* S_{d-1} on {0..d-2} + all even flips on {0..d-1} (even d >= 4, e.g. E_6 at d=6) */
        uint64_t mult_a = (uint64_t)(d - 1U) * (1ULL << (m_dim - 1U));
        for (uint32_t sgn_last = 0U; sgn_last < 2U; ++sgn_last) {
            cw_box_t box;
            memset(&box, 0, sizeof(box));
            box.face = 0U;
            box.mult = mult_a;
            for (uint32_t c = 0U; c < m_dim - 1U; ++c) {
                box.grp[c] = 1U;
                box.lo[c] = 0;
                box.hi[c] = G32;
            }
            box.grp[m_dim - 1U] = 0U;
            box.lo[m_dim - 1U] = (sgn_last == 0U) ? 0 : -G32;
            box.hi[m_dim - 1U] = (sgn_last == 0U) ? G32 : 0;
            roots_out[n++] = box;
        }
        uint64_t mult_b = 1ULL << (m_dim - 1U);
        for (uint32_t par = 0U; par < 2U; ++par) {
            cw_box_t box;
            memset(&box, 0, sizeof(box));
            box.face = (uint8_t)(d - 1U);
            box.mult = mult_b;
            box.neg_last_grp = (uint8_t)(par == 1U ? 1U : 0U);
            for (uint32_t c = 0U; c < m_dim; ++c) {
                box.grp[c] = 1U;
                if (par == 1U && c == m_dim - 1U) {
                    box.lo[c] = -G32;
                    box.hi[c] = 0;
                } else {
                    box.lo[c] = 0;
                    box.hi[c] = G32;
                }
            }
            roots_out[n++] = box;
        }
        return n;
    }

    if (sym == CW_SYM_PROD_BC) {
        /* B_{d1} x B_{d2} on {0..d1-1} (+) {d1..d-1} */
        uint32_t d1 = sym_split;
        uint32_t d2 = d - d1;
        /* Face 0 (represents all d1 faces of block 1) */
        {
            cw_box_t box;
            memset(&box, 0, sizeof(box));
            box.face = 0U;
            box.mult = (uint64_t)d1 * (1ULL << m_dim);
            uint32_t ci = 0U;
            for (uint32_t c = 0U; c < d; ++c) {
                if (c == 0U) continue;
                box.lo[ci] = 0;
                box.hi[ci] = G32;
                if (c < d1) box.grp[ci] = (d1 > 2U) ? 1U : 0U;
                else box.grp[ci] = (d2 > 1U) ? 2U : 0U;
                ci++;
            }
            roots_out[n++] = box;
        }
        /* Face d1 (represents all d2 faces of block 2) */
        {
            cw_box_t box;
            memset(&box, 0, sizeof(box));
            box.face = (uint8_t)d1;
            box.mult = (uint64_t)d2 * (1ULL << m_dim);
            uint32_t ci = 0U;
            for (uint32_t c = 0U; c < d; ++c) {
                if (c == d1) continue;
                box.lo[ci] = 0;
                box.hi[ci] = G32;
                if (c < d1) box.grp[ci] = (d1 > 1U) ? 1U : 0U;
                else box.grp[ci] = (d2 > 2U) ? 2U : 0U;
                ci++;
            }
            roots_out[n++] = box;
        }
        return n;
    }

    if (sym == CW_SYM_PROD_D1) {
        /* D_{d-1} on {0..d-2} fixing x_{d-1} (no independent flip on x_{d-1}) */
        uint64_t mult_a = (uint64_t)(d - 1U) * (1ULL << (m_dim - 2U));
        for (uint32_t par = 0U; par < 2U; ++par) {
            for (uint32_t sgn_last = 0U; sgn_last < 2U; ++sgn_last) {
                cw_box_t box;
                memset(&box, 0, sizeof(box));
                box.face = 0U;
                box.mult = mult_a;
                box.neg_last_grp = (uint8_t)(par == 1U ? 1U : 0U);
                for (uint32_t c = 0U; c < m_dim - 1U; ++c) {
                    box.grp[c] = 1U;
                    if (par == 1U && c == m_dim - 2U) {
                        box.lo[c] = -G32;
                        box.hi[c] = 0;
                    } else {
                        box.lo[c] = 0;
                        box.hi[c] = G32;
                    }
                }
                box.grp[m_dim - 1U] = 0U;
                box.lo[m_dim - 1U] = (sgn_last == 0U) ? 0 : -G32;
                box.hi[m_dim - 1U] = (sgn_last == 0U) ? G32 : 0;
                roots_out[n++] = box;
            }
        }
        uint64_t mult_b = 1ULL << (m_dim - 1U);
        for (uint32_t par = 0U; par < 2U; ++par) {
            cw_box_t box;
            memset(&box, 0, sizeof(box));
            box.face = (uint8_t)(d - 1U);
            box.mult = mult_b;
            box.neg_last_grp = (uint8_t)(par == 1U ? 1U : 0U);
            for (uint32_t c = 0U; c < m_dim; ++c) {
                box.grp[c] = 1U;
                if (par == 1U && c == m_dim - 1U) {
                    box.lo[c] = -G32;
                    box.hi[c] = 0;
                } else {
                    box.lo[c] = 0;
                    box.hi[c] = G32;
                }
            }
            roots_out[n++] = box;
        }
        return n;
    }

    cw_die("unhandled symmetry mode in cw_build_arb_roots");
    return 0U;
}

typedef struct {
    cw_heap_t heap;
    cw_heap_t done_leaves;
    u256 covered_vol;
    uint64_t pruned_leaves;
    uint64_t splits_total;
    uint64_t wave_budget;
    uint64_t wave_splits;
    u128 best_hole_q60;
    int64_t best_hole_vec[CW_MAX_DIM];
    int early_obstructed;
} cw_shard_t;

typedef struct {
    const cw_lineset_t *ls;
    u128 two_over_sigma_hi;
    uint64_t s_max_num;
    uint64_t s_max_den;
    u128 s_zvol_q60_ceil;
    uint32_t max_depth;
    int probe_mode;
    cw_shard_t *shards;
    const size_t *active_indices;
    size_t n_active;
    uint32_t tid;
    uint32_t n_threads;
} cw_arb_worker_t;

static void cw_run_one_shard(const cw_arb_worker_t *w, cw_shard_t *sh) {
    const uint32_t d = w->ls->d;
    uint64_t ws = 0ULL;
    while (sh->heap.len > 0U && ws < sh->wave_budget) {
        if (w->probe_mode && sh->best_hole_q60 <= w->s_zvol_q60_ceil && sh->splits_total >= 64ULL) {
            sh->early_obstructed = 1;
            break;
        }
        cw_box_t cur = cw_heap_pop(&sh->heap, w->s_zvol_q60_ceil);
        cw_box_t children[CW_MAX_DIM];
        uint32_t n_ch = cw_split_box(&cur, d, w->max_depth, children);
        if (n_ch == 0U) {
            cw_vec_push(&sh->done_leaves, cur);
            continue;
        }
        ws++;
        sh->splits_total++;
        for (uint32_t q = 0U; q < n_ch; ++q) {
            if (cw_eval_arb_box(w->ls, &children[q], w->two_over_sigma_hi,
                                w->s_max_num, w->s_max_den,
                                &sh->best_hole_q60, sh->best_hole_vec)) {
                sh->covered_vol = u256_add_checked(sh->covered_vol, cw_box_weighted_vol(&children[q], d));
                sh->pruned_leaves++;
            } else {
                cw_heap_push(&sh->heap, children[q], w->s_zvol_q60_ceil);
            }
        }
    }
    sh->wave_splits = ws;
}

static void *cw_arb_worker_fn(void *arg) {
    cw_arb_worker_t *w = (cw_arb_worker_t *)arg;
    for (size_t idx = (size_t)w->tid; idx < w->n_active; idx += (size_t)w->n_threads) {
        cw_run_one_shard(w, &w->shards[w->active_indices[idx]]);
    }
    return NULL;
}

typedef struct {
    const cw_box_t *leaves;
    size_t n_leaves;
} cw_arb_band_ctx_t;

static u128 cw_arb_pcap_cb(uint64_t hi_n, uint64_t s_den, const void *ctx_v, uint64_t *act_out) {
    const cw_arb_band_ctx_t *ctx = (const cw_arb_band_ctx_t *)ctx_v;
    u256 hi_q60_256, rem_u;
    u256_divmod(u256_shl(u256_from_u64(hi_n), 60U), u256_from_u64(s_den), &hi_q60_256, &rem_u);
    if (!u256_is_zero(rem_u)) hi_q60_256 = u256_add_checked(hi_q60_256, u256_from_u64(1ULL));
    u128 s_hi_q60 = hi_q60_256.lo;

    u128 P_hi = 0U;
    uint64_t act = 0ULL;
    for (size_t i = 0U; i < ctx->n_leaves; ++i) {
        if (ctx->leaves[i].g_lo_q60 <= s_hi_q60) {
            P_hi += ctx->leaves[i].wmu_hi_q60;
            act++;
        }
    }
    if (act_out) *act_out = act;
    return P_hi;
}

static int cw_run_arbitrary(const char *file_path, uint32_t nbands,
                            uint32_t max_depth, uint64_t max_nodes,
                            uint64_t v_div, cw_arb_sym_t sym, uint32_t sym_split,
                            uint32_t n_threads, cw_band_mode_t band_mode,
                            const uint64_t *custom_knots, uint32_t n_custom_knots,
                            int probe_mode) {
    cw_verify_constants();
    cw_self_check_enclosure();
    cw_lineset_t ls;
    cw_load_lineset(file_path, &ls);
    const uint32_t d = ls.d;
    ZF_ASSERT(d >= 4U && d <= CW_MAX_DIM, "arbitrary mode requires dimension d in [4, 10]");
    ZF_ASSERT(nbands >= 1U && nbands <= CW_MAX_BANDS, "nbands out of [1, 128]");

    if (sym == CW_SYM_PROD_BC && sym_split == 0U) {
        sym_split = d / 2U;
    }
    cw_verify_arb_symmetry(&ls, sym, sym_split);

    const uint64_t s_zvol_num = (uint64_t)(d - 2U);
    const uint64_t s_zvol_den = (uint64_t)(2U * (d - 1U));
    const uint64_t s_max_num = (uint64_t)(d - 1U);
    const uint64_t s_max_den = (uint64_t)(2U * d);
    const u128 two_over_sigma_hi = cw_two_over_sphere_area_hi_q60(d);
    const u128 s_zvol_q60_ceil = ((((u128)s_zvol_num << 60U) + (u128)s_zvol_den - (u128)1U) / (u128)s_zvol_den);

    /* Expected total dyadic volume across all d positive faces of [-G, G]^d: d * (2*G)^{d-1} */
    u256 expected_vol = u256_from_u64((uint64_t)d);
    for (uint32_t c = 0U; c < d - 1U; ++c) {
        expected_vol = u256_mul_u64(expected_vol, (uint64_t)(2LL * CW_GRID_HALF));
    }

    cw_box_t *roots = (cw_box_t *)calloc(6144U, sizeof(cw_box_t));
    ZF_ASSERT(roots != NULL, "OOM allocating root boxes");
    uint32_t n_roots = cw_build_arb_roots(d, sym, sym_split, roots, 6144U);

    /* Immediately verify root-level domain volume conservation before any evaluation */
    {
        u256 root_vol = u256_zero();
        for (uint32_t r = 0U; r < n_roots; ++r) {
            root_vol = u256_add_checked(root_vol, cw_box_weighted_vol(&roots[r], d));
        }
        zf_domain_check_u256(root_vol, expected_vol, "arbitrary_symmetry_roots");
    }

    cw_heap_t root_heap = {NULL, 0U, 0U};
    cw_heap_t root_leaves = {NULL, 0U, 0U};
    u256 covered_vol = u256_zero();
    u128 best_hole_q60 = ((u128)1U << 60U);
    int64_t best_hole_vec[CW_MAX_DIM];
    memset(best_hole_vec, 0, sizeof(best_hole_vec));

    uint64_t pruned_leaves = 0ULL;
    uint64_t splits_done = 0ULL;
    int early_obstructed = 0;

    for (uint32_t r = 0U; r < n_roots; ++r) {
        if (cw_eval_arb_box(&ls, &roots[r], two_over_sigma_hi, s_max_num, s_max_den,
                            &best_hole_q60, best_hole_vec)) {
            covered_vol = u256_add_checked(covered_vol, cw_box_weighted_vol(&roots[r], d));
            pruned_leaves++;
        } else {
            cw_heap_push(&root_heap, roots[r], s_zvol_q60_ceil);
        }
    }
    free(roots);

    /* Phase A: Deterministic root expansion (100% independent of n_threads) */
    uint32_t target_shards = (max_nodes >= 2048ULL) ? 64U : 16U;
    uint64_t root_split_cap = max_nodes / 8ULL;
    if (root_split_cap > 256ULL) root_split_cap = 256ULL;
    if (max_nodes > 0ULL && root_split_cap == 0ULL) root_split_cap = 1ULL;

    while (root_heap.len > 0U && root_heap.len < (size_t)target_shards && splits_done < root_split_cap) {
        if (probe_mode && best_hole_q60 <= s_zvol_q60_ceil) {
            early_obstructed = 1;
            break;
        }
        cw_box_t cur = cw_heap_pop(&root_heap, s_zvol_q60_ceil);
        cw_box_t children[CW_MAX_DIM];
        uint32_t n_ch = cw_split_box(&cur, d, max_depth, children);
        if (n_ch == 0U) {
            cw_vec_push(&root_leaves, cur);
            continue;
        }
        splits_done++;
        for (uint32_t q = 0U; q < n_ch; ++q) {
            if (cw_eval_arb_box(&ls, &children[q], two_over_sigma_hi, s_max_num, s_max_den,
                                &best_hole_q60, best_hole_vec)) {
                covered_vol = u256_add_checked(covered_vol, cw_box_weighted_vol(&children[q], d));
                pruned_leaves++;
            } else {
                cw_heap_push(&root_heap, children[q], s_zvol_q60_ceil);
            }
        }
    }

    if (probe_mode && best_hole_q60 <= s_zvol_q60_ceil) {
        early_obstructed = 1;
    }

    /* Phase B: Deterministic 3-wave sharded pthreads execution (fixed chunk-order reduction) */
    const size_t n_shards = root_heap.len;
    cw_shard_t *shards = NULL;
    size_t *active_indices = NULL;

    if (n_shards > 0U && !early_obstructed && splits_done < max_nodes) {
        shards = (cw_shard_t *)calloc(n_shards, sizeof(cw_shard_t));
        active_indices = (size_t *)calloc(n_shards, sizeof(size_t));
        ZF_ASSERT(shards != NULL && active_indices != NULL, "OOM allocating B&B shards");

        for (size_t s = 0U; s < n_shards; ++s) {
            shards[s].covered_vol = u256_zero();
            shards[s].best_hole_q60 = ((u128)1U << 60U);
            cw_heap_push(&shards[s].heap, root_heap.data[s], s_zvol_q60_ceil);
        }
        root_heap.len = 0U;

        uint32_t eff_t = n_threads;
        if (eff_t < 1U) eff_t = 1U;
        if (eff_t > CW_MAX_THREADS) eff_t = CW_MAX_THREADS;

        for (uint32_t wave = 0U; wave < 3U && splits_done < max_nodes && !early_obstructed; ++wave) {
            size_t n_active = 0U;
            for (size_t s = 0U; s < n_shards; ++s) {
                if (shards[s].heap.len > 0U && !shards[s].early_obstructed) {
                    active_indices[n_active++] = s;
                }
            }
            if (n_active == 0U) break;

            uint64_t rem = max_nodes - splits_done;
            uint64_t wave_total = (wave == 0U) ? (rem / 4ULL) : ((wave == 1U) ? (rem / 2ULL) : rem);
            if (wave_total < (uint64_t)n_active) wave_total = rem;

            uint64_t base_b = wave_total / (uint64_t)n_active;
            uint64_t extra_b = wave_total % (uint64_t)n_active;
            for (size_t i = 0U; i < n_active; ++i) {
                shards[active_indices[i]].wave_budget = base_b + ((i < extra_b) ? 1ULL : 0ULL);
                shards[active_indices[i]].wave_splits = 0ULL;
            }

            uint32_t wave_threads = eff_t;
            if ((size_t)wave_threads > n_active) wave_threads = (uint32_t)n_active;

            if (wave_threads <= 1U) {
                cw_arb_worker_t w;
                w.ls = &ls;
                w.two_over_sigma_hi = two_over_sigma_hi;
                w.s_max_num = s_max_num;
                w.s_max_den = s_max_den;
                w.s_zvol_q60_ceil = s_zvol_q60_ceil;
                w.max_depth = max_depth;
                w.probe_mode = probe_mode;
                w.shards = shards;
                w.active_indices = active_indices;
                w.n_active = n_active;
                w.tid = 0U;
                w.n_threads = 1U;
                cw_arb_worker_fn(&w);
            } else {
                cw_arb_worker_t workers[CW_MAX_THREADS];
                pthread_t tids[CW_MAX_THREADS];
                for (uint32_t t = 0U; t < wave_threads; ++t) {
                    workers[t].ls = &ls;
                    workers[t].two_over_sigma_hi = two_over_sigma_hi;
                    workers[t].s_max_num = s_max_num;
                    workers[t].s_max_den = s_max_den;
                    workers[t].s_zvol_q60_ceil = s_zvol_q60_ceil;
                    workers[t].max_depth = max_depth;
                    workers[t].probe_mode = probe_mode;
                    workers[t].shards = shards;
                    workers[t].active_indices = active_indices;
                    workers[t].n_active = n_active;
                    workers[t].tid = t;
                    workers[t].n_threads = wave_threads;
                    int rc = pthread_create(&tids[t], NULL, cw_arb_worker_fn, &workers[t]);
                    ZF_ASSERT(rc == 0, "pthread_create failed in cw_run_arbitrary");
                }
                for (uint32_t t = 0U; t < wave_threads; ++t) {
                    int rc = pthread_join(tids[t], NULL);
                    ZF_ASSERT(rc == 0, "pthread_join failed in cw_run_arbitrary");
                }
            }

            /* Deterministic wave barrier reduction in fixed shard order */
            for (size_t i = 0U; i < n_active; ++i) {
                cw_shard_t *sh = &shards[active_indices[i]];
                splits_done += sh->wave_splits;
                if (probe_mode && sh->best_hole_q60 <= s_zvol_q60_ceil) {
                    early_obstructed = 1;
                }
            }
        }
    }

    /* Phase C: Fixed chunk-order reduction over root_leaves, root_heap, and shards[0..n_shards-1] */
    cw_heap_t all_leaves = {NULL, 0U, 0U};

    for (size_t i = 0U; i < root_leaves.len; ++i) {
        cw_vec_push(&all_leaves, root_leaves.data[i]);
    }
    for (size_t i = 0U; i < root_heap.len; ++i) {
        cw_vec_push(&all_leaves, root_heap.data[i]);
    }
    free(root_leaves.data);
    free(root_heap.data);

    if (shards != NULL) {
        for (size_t s = 0U; s < n_shards; ++s) {
            covered_vol = u256_add_checked(covered_vol, shards[s].covered_vol);
            pruned_leaves += shards[s].pruned_leaves;
            if (shards[s].best_hole_q60 < best_hole_q60) {
                best_hole_q60 = shards[s].best_hole_q60;
                for (uint32_t c = 0U; c < d; ++c) best_hole_vec[c] = shards[s].best_hole_vec[c];
            }
            for (size_t i = 0U; i < shards[s].done_leaves.len; ++i) {
                cw_vec_push(&all_leaves, shards[s].done_leaves.data[i]);
            }
            for (size_t i = 0U; i < shards[s].heap.len; ++i) {
                cw_vec_push(&all_leaves, shards[s].heap.data[i]);
            }
            free(shards[s].done_leaves.data);
            free(shards[s].heap.data);
        }
        free(shards);
        free(active_indices);
    }

    u128 s0_lo_q60 = (all_leaves.len == 0U)
        ? ((((u128)s_max_num << 60U) / (u128)s_max_den) + (u128)1U)
        : ((u128)1U << 60U);
    u128 total_P_smax_hi = 0U;

    for (size_t i = 0U; i < all_leaves.len; ++i) {
        covered_vol = u256_add_checked(covered_vol, cw_box_weighted_vol(&all_leaves.data[i], d));
        if (all_leaves.data[i].g_lo_q60 < s0_lo_q60) {
            s0_lo_q60 = all_leaves.data[i].g_lo_q60;
        }
        total_P_smax_hi += all_leaves.data[i].wmu_hi_q60;
    }

    /* STRICT u256 WEIGHTED DOMAIN CONSERVATION ACROSS ALL d POSITIVE CUBE FACES */
    zf_domain_check_u256(covered_vol, expected_vol, "arbitrary_cube_faces");

    char b_s0l[64], b_s0h[64], b_pm[64];
    format_q60_floor(s0_lo_q60, b_s0l, sizeof(b_s0l));
    format_q60_ceil(best_hole_q60, b_s0h, sizeof(b_s0h));
    format_q60_ceil(total_P_smax_hi, b_pm, sizeof(b_pm));

    printf("=== General-d Arbitrary Antipodal Line Set Pure-Integer Certifier ===\n");
    printf("Dim: d=%u, Lines: k=%u, Splits: %llu, Pruned leaves: %llu, Active leaves: %zu\n",
           d, ls.k, (unsigned long long)splits_done, (unsigned long long)pruned_leaves, all_leaves.len);
    printf("Symmetry: %s (verified exact), Band mode: %s\n",
           cw_arb_sym_name(sym), (n_custom_knots > 0U) ? "custom" : cw_band_mode_name(band_mode));
    printf("Domain conservation: EXACT (u256 volume conserved across all %u cube faces)\n", d);
    printf("Thresholds: s_zvol=%llu/%llu, s_max=%llu/%llu\n",
           (unsigned long long)s_zvol_num, (unsigned long long)s_zvol_den,
           (unsigned long long)s_max_num, (unsigned long long)s_max_den);
    printf("Certified s_0 in [%s, %s], P_cap_hi(s_max) = %s\n", b_s0l, b_s0h, b_pm);
    printf("Best hole witness u = [");
    for (uint32_t c = 0U; c < d; ++c) {
        printf("%s%lld", (c == 0U ? "" : ", "), (long long)best_hole_vec[c]);
    }
    printf("]\n");

    if (all_leaves.len == 0U) {
        free(all_leaves.data);
        printf("Worst ratio: 0.0000 (deterministic covering s_0 > s_max = %llu/%llu)\n",
               (unsigned long long)s_max_num, (unsigned long long)s_max_den);
        printf("STATUS: CERTIFIED\n");
        return 0;
    }

    if (early_obstructed ||
        u256_cmp(u256_mul_u64(u256_from_u128(best_hole_q60), s_zvol_den),
                 u256_shl(u256_from_u64(s_zvol_num), 60U)) <= 0) {
        free(all_leaves.data);
        printf("STATUS: OBSTRUCTED_ZERO_VOL\n");
        return probe_mode ? 0 : 1;
    }

    const uint64_t S_DEN = (uint64_t)(2U * d * (d - 1U)) * 10000ULL;
    const uint64_t S_ZVOL_TICKS = (uint64_t)(d - 2U) * (uint64_t)d * 10000ULL;
    const uint64_t S_MAX_TICKS = (uint64_t)(d - 1U) * (uint64_t)(d - 1U) * 10000ULL;
    uint64_t s0_ticks = (uint64_t)(u256_shr(u256_mul_u64(u256_from_u128(s0_lo_q60), S_DEN), 60U).lo);

    if (s0_ticks <= S_ZVOL_TICKS) {
        free(all_leaves.data);
        printf("STATUS: UNRESOLVED_BUDGET\n");
        return probe_mode ? 0 : 1;
    }

    if (s0_ticks >= S_MAX_TICKS) {
        s0_ticks = S_MAX_TICKS - 1ULL;
    }

    cw_arb_band_ctx_t bctx = {all_leaves.data, all_leaves.len};
    cw_band_t bands[CW_MAX_BANDS];
    uint32_t eff_nbands = cw_build_haar_bands(d, s0_ticks, S_MAX_TICKS, S_DEN, v_div, nbands,
                                              band_mode, custom_knots, n_custom_knots,
                                              cw_arb_pcap_cb, &bctx, bands);

    zf_part_t s_part = zf_part_init((i128)s0_ticks, (i128)S_MAX_TICKS);
    uint64_t worst_bp = 0ULL;
    int all_ok = 1;

    for (uint32_t b = 0U; b < eff_nbands; ++b) {
        zf_part_step(&s_part, (i128)bands[b].lo_n, (i128)bands[b].hi_n);
        u128 P_hi = bands[b].P_hi;
        u128 V_lo = bands[b].V_lo;
        uint64_t r_bp = (V_lo > 0U)
            ? (uint64_t)((P_hi * 10000ULL + V_lo - (u128)1U) / V_lo)
            : 999999ULL;
        if (r_bp > worst_bp) worst_bp = r_bp;
        if (P_hi >= V_lo) all_ok = 0;

        char bp[64], bv[64];
        format_q60_ceil(P_hi, bp, sizeof(bp));
        format_q60_floor(V_lo, bv, sizeof(bv));
        printf("  Band %2u [%llu, %llu]/%llu: P_hi=%s %s V_lo=%s (ratio<=%llu.%04llu)\n",
               b + 1U, (unsigned long long)bands[b].lo_n, (unsigned long long)bands[b].hi_n,
               (unsigned long long)S_DEN, bp, (P_hi < V_lo) ? "<" : ">=", bv,
               (unsigned long long)(r_bp / 10000ULL), (unsigned long long)(r_bp % 10000ULL));
    }
    zf_part_finish(&s_part, "arbitrary_s_domain");
    free(all_leaves.data);

    printf("Worst %u-band ratio <= %llu.%04llu\n",
           eff_nbands, (unsigned long long)(worst_bp / 10000ULL), (unsigned long long)(worst_bp % 10000ULL));
    printf("STATUS: %s\n", all_ok ? "CERTIFIED" : "BAND_RATIO_GE_1");
    return (all_ok || probe_mode) ? 0 : 1;
}

/* ============================================================================
 * Main CLI Dispatcher
 * ============================================================================ */

int main(int argc, char **argv) {
    const char *mode = "disc023";
    const char *file1 = NULL;
    const char *file2 = NULL;
    uint32_t dim = 5U;
    uint64_t s_num = 38267ULL;
    uint64_t s_den = 100000ULL;
    uint64_t z1_num = 19ULL;
    uint64_t z1_den = 40ULL;
    uint32_t s1_lines = 4U;
    uint32_t n_alpha = 2048U;
    uint32_t n_z = 2048U;
    uint32_t n_grid = 128U;
    uint32_t m_a = 8192U;
    uint32_t nbands = 16U;
    uint32_t max_depth = 60U;
    uint64_t max_nodes = 150000ULL;
    uint64_t v_div = 1ULL;
    uint32_t n_threads = 1U;
    cw_arb_sym_t arb_sym = CW_SYM_NONE;
    uint32_t sym_split = 0U;
    cw_s2_sym_t sym1 = CW_S2_SYM_NONE;
    cw_s2_sym_t sym2 = CW_S2_SYM_NONE;
    cw_band_mode_t band_mode = CW_BAND_UNIFORM;
    uint64_t custom_knots[CW_MAX_BANDS + 1U];
    uint32_t n_custom_knots = 0U;
    int probe_mode = 0;

    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--mode") == 0 && i + 1 < argc) {
            mode = argv[++i];
        } else if (strcmp(argv[i], "--file") == 0 && i + 1 < argc) {
            file1 = argv[++i];
        } else if (strcmp(argv[i], "--file1") == 0 && i + 1 < argc) {
            file1 = argv[++i];
        } else if (strcmp(argv[i], "--file2") == 0 && i + 1 < argc) {
            file2 = argv[++i];
        } else if (strcmp(argv[i], "--dim") == 0 && i + 1 < argc) {
            dim = (uint32_t)cw_parse_u64(argv[++i]);
        } else if (strcmp(argv[i], "--s-num") == 0 && i + 1 < argc) {
            s_num = cw_parse_u64(argv[++i]);
        } else if (strcmp(argv[i], "--s-den") == 0 && i + 1 < argc) {
            s_den = cw_parse_u64(argv[++i]);
        } else if (strcmp(argv[i], "--z1-num") == 0 && i + 1 < argc) {
            z1_num = cw_parse_u64(argv[++i]);
        } else if (strcmp(argv[i], "--z1-den") == 0 && i + 1 < argc) {
            z1_den = cw_parse_u64(argv[++i]);
        } else if (strcmp(argv[i], "--s1-lines") == 0 && i + 1 < argc) {
            s1_lines = (uint32_t)cw_parse_u64(argv[++i]);
        } else if (strcmp(argv[i], "--n-alpha") == 0 && i + 1 < argc) {
            n_alpha = (uint32_t)cw_parse_u64(argv[++i]);
        } else if (strcmp(argv[i], "--n-z") == 0 && i + 1 < argc) {
            n_z = (uint32_t)cw_parse_u64(argv[++i]);
        } else if (strcmp(argv[i], "--n-grid") == 0 && i + 1 < argc) {
            n_grid = (uint32_t)cw_parse_u64(argv[++i]);
        } else if (strcmp(argv[i], "--m-a") == 0 && i + 1 < argc) {
            m_a = (uint32_t)cw_parse_u64(argv[++i]);
        } else if (strcmp(argv[i], "--nbands") == 0 && i + 1 < argc) {
            nbands = (uint32_t)cw_parse_u64(argv[++i]);
        } else if (strcmp(argv[i], "--max-depth") == 0 && i + 1 < argc) {
            max_depth = (uint32_t)cw_parse_u64(argv[++i]);
        } else if (strcmp(argv[i], "--max-nodes") == 0 && i + 1 < argc) {
            max_nodes = cw_parse_u64(argv[++i]);
        } else if (strcmp(argv[i], "--v-div") == 0 && i + 1 < argc) {
            v_div = cw_parse_u64(argv[++i]);
        } else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) {
            n_threads = (uint32_t)cw_parse_u64(argv[++i]);
            ZF_ASSERT(n_threads >= 1U && n_threads <= CW_MAX_THREADS, "--threads must be in [1, 64]");
        } else if (strcmp(argv[i], "--symmetry") == 0 && i + 1 < argc) {
            arb_sym = cw_parse_arb_sym(argv[++i]);
        } else if (strcmp(argv[i], "--sym-split") == 0 && i + 1 < argc) {
            sym_split = (uint32_t)cw_parse_u64(argv[++i]);
        } else if (strcmp(argv[i], "--sym1") == 0 && i + 1 < argc) {
            sym1 = cw_parse_s2_sym(argv[++i]);
        } else if (strcmp(argv[i], "--sym2") == 0 && i + 1 < argc) {
            sym2 = cw_parse_s2_sym(argv[++i]);
        } else if (strcmp(argv[i], "--band-mode") == 0 && i + 1 < argc) {
            band_mode = cw_parse_band_mode(argv[++i]);
        } else if (strcmp(argv[i], "--band-knots") == 0 && i + 1 < argc) {
            n_custom_knots = cw_parse_knots(argv[++i], custom_knots, CW_MAX_BANDS + 1U);
        } else if (strcmp(argv[i], "--probe") == 0) {
            probe_mode = 1;
        } else if (strcmp(argv[i], "--require-certify") == 0) {
            probe_mode = 0;
        } else {
            fprintf(stderr, "Unknown or incomplete argument: %s\n", argv[i]);
            return 2;
        }
    }

    if (strcmp(mode, "disc023") == 0) {
        return cw_run_disc023(z1_num, z1_den, s1_lines, n_alpha, n_z, m_a, nbands, v_div,
                              n_threads, band_mode, custom_knots, n_custom_knots, probe_mode);
    }
    if (strcmp(mode, "vcb") == 0) {
        cw_verify_constants();
        cw_self_check_enclosure();
        u128 v_q60 = cw_two_V_CB_lo_q60(dim, s_num, s_den, v_div);
        u128 v_gen_q60 = cw_two_V_CB_general_lo_q60(dim, s_num, s_den) / (u128)v_div;
        char b_val[64], b_gen[64], b_raw[96];
        format_q60_floor(v_q60, b_val, sizeof(b_val));
        format_q60_floor(v_gen_q60, b_gen, sizeof(b_gen));
        zf_format_u256(u256_from_u128(v_q60), b_raw, sizeof(b_raw));
        printf("dim=%u s=%llu/%llu two_V_CB_lo=%s general_lo=%s q60=%s\n",
               dim, (unsigned long long)s_num, (unsigned long long)s_den, b_val, b_gen, b_raw);
        return 0;
    }
    if (strcmp(mode, "product-s2s1") == 0) {
        if (!file1) cw_die("--mode product-s2s1 requires --file1 PATH");
        return cw_run_product_s2s1(file1, s1_lines, n_grid, m_a, nbands, v_div,
                                   sym1, n_threads, band_mode, custom_knots, n_custom_knots, probe_mode);
    }
    if (strcmp(mode, "product-s2s2") == 0) {
        if (!file1 || !file2) cw_die("--mode product-s2s2 requires --file1 PATH --file2 PATH");
        return cw_run_product_s2s2(file1, file2, n_grid, m_a, nbands, v_div,
                                   sym1, sym2, n_threads, band_mode, custom_knots, n_custom_knots, probe_mode);
    }
    if (strcmp(mode, "arbitrary") == 0) {
        if (!file1) cw_die("--mode arbitrary requires --file PATH");
        return cw_run_arbitrary(file1, nbands, max_depth, max_nodes, v_div,
                                arb_sym, sym_split, n_threads, band_mode,
                                custom_knots, n_custom_knots, probe_mode);
    }

    fprintf(stderr, "Unknown --mode: %s\n", mode);
    return 2;
}
