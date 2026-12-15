/*
 * certify_thin.c — Zero-float, zero-libm C99 interval certifier for the
 * Analytic-Assisted Thin-Slab Kill (Lemma 4) of P8_cross = {+-e1, +-e2, +-e3, +-e4}.
 *
 * Proves:
 *   For EVERY s in [265/1000, 344/1000] and EVERY h = max(h_+, h_-) in (0, h0]
 *   (with h0 = 4/1000 = 1/250),
 *     p8(conic_slab(s, -h, +h)) <= C_thin(h0) * h^2 < c_slab(s_min(h0)) * h <= 2 * sigma_3(C).
 *
 *   Because the right-hand side scales linearly in h while the upper bound scales as
 *   C_thin(h0) * h^2 (valid uniformly for ALL h in (0, h0]), certifying ONE strict
 *   inequality C_thin(h0) * h0 < c_slab(s_min(h0)) closes ALL h in (0, h0] simultaneously!
 *
 * Build (NO -lm):
 *   clang -O3 -Wall -Wextra -Werror -pthread certify_thin.c -o certify_thin
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

#define SHIFT 30
#define Q     ((int64_t)1 << SHIFT)

#define PI_LO    3373259426LL
#define PI_HI    3373259427LL
#define PI2_LO   10597407030LL
#define PI2_HI   10597407038LL
#define SQRT3_LO 1859775393LL
#define SQRT3_HI 1859775394LL

static inline int64_t div_lo(i128 num, i128 den) {
    if (den <= 0) { fprintf(stderr, "FATAL: den <= 0 in div_lo\n"); exit(2); }
    i128 q = num / den;
    i128 r = num % den;
    if (r < 0) q -= 1;
    return (int64_t)q;
}
static inline int64_t div_hi(i128 num, i128 den) {
    if (den <= 0) { fprintf(stderr, "FATAL: den <= 0 in div_hi\n"); exit(2); }
    i128 q = num / den;
    i128 r = num % den;
    if (r > 0) q += 1;
    return (int64_t)q;
}

static uint64_t isqrt_u128_lo(u128 x) {
    if (x == 0) return 0;
    int hi_bit = 0;
    u128 tmp = x;
    while (tmp >>= 1) hi_bit++;
    uint64_t lo = (uint64_t)1 << (hi_bit / 2);
    uint64_t hi = (hi_bit / 2 + 1 >= 64) ? UINT64_MAX : ((uint64_t)1 << (hi_bit / 2 + 1));
    while (lo < hi) {
        uint64_t mid = lo + (hi - lo + 1) / 2;
        if ((u128)mid * (u128)mid <= x) lo = mid;
        else hi = mid - 1;
    }
    if ((u128)lo * (u128)lo > x || ((u128)(lo + 1) * (u128)(lo + 1) <= x && lo != UINT64_MAX)) {
        fprintf(stderr, "FATAL: isqrt_u128_lo invariant failed\n");
        exit(2);
    }
    return lo;
}

static inline int64_t qsqrt_lo(int64_t a) {
    if (a <= 0) return 0;
    return (int64_t)isqrt_u128_lo((u128)a * (u128)Q);
}
static inline int64_t qsqrt_hi(int64_t a) {
    if (a <= 0) return 0;
    u128 prod = (u128)a * (u128)Q;
    uint64_t r = isqrt_u128_lo(prod);
    if ((u128)r * (u128)r < prod) r++;
    return (int64_t)r;
}
static inline int64_t qmul_lo(int64_t a, int64_t b) { return div_lo((i128)a * (i128)b, Q); }
static inline int64_t qmul_hi(int64_t a, int64_t b) { return div_hi((i128)a * (i128)b, Q); }
static inline int64_t qdiv_lo(int64_t a, int64_t b) { return div_lo((i128)a * Q, b); }
static inline int64_t qdiv_hi(int64_t a, int64_t b) { return div_hi((i128)a * Q, b); }

typedef struct { int64_t lo, hi; } Iv;
static inline Iv iv_div_pos(Iv a, Iv b) {
    if (b.lo <= 0) { fprintf(stderr, "FATAL: iv_div_pos b.lo <= 0\n"); exit(2); }
    int64_t lo = (a.lo >= 0) ? qdiv_lo(a.lo, b.hi) : qdiv_lo(a.lo, b.lo);
    int64_t hi = (a.hi >= 0) ? qdiv_hi(a.hi, b.lo) : qdiv_hi(a.hi, b.hi);
    return (Iv){lo, hi};
}

static void verify_constants(void) {
    const i128 M = (i128)1000000000000000LL;
    i128 a5_lo = 0, a5_hi = 0;
    {
        i128 p5 = 5;
        for (int k = 0; k <= 11; k++) {
            i128 d = (2 * k + 1) * p5;
            if (k % 2 == 0) { a5_lo += M / d; a5_hi += (M + d - 1) / d; }
            else { a5_lo -= (M + d - 1) / d; a5_hi -= M / d; }
            if (k < 11) p5 *= 25;
        }
        a5_hi += 1;
    }
    i128 a239_lo = 0, a239_hi = 0;
    {
        i128 p = 239;
        for (int k = 0; k <= 3; k++) {
            i128 d = (2 * k + 1) * p;
            if (k % 2 == 0) { a239_lo += M / d; a239_hi += (M + d - 1) / d; }
            else { a239_lo -= (M + d - 1) / d; a239_hi -= M / d; }
            if (k < 3) p *= (i128)239 * 239;
        }
        a239_hi += 1;
    }
    i128 pi_lo_M = 16 * a5_lo - 4 * a239_hi;
    i128 pi_hi_M = 16 * a5_hi - 4 * a239_lo;
    if ((i128)PI_LO * M >= pi_lo_M * Q) { fprintf(stderr, "PI_LO bad\n"); exit(2); }
    if ((i128)PI_HI * M <= pi_hi_M * Q) { fprintf(stderr, "PI_HI bad\n"); exit(2); }
    if ((i128)PI2_LO * Q > (i128)PI_LO * PI_LO) { fprintf(stderr, "PI2_LO bad\n"); exit(2); }
    if ((i128)PI2_HI * Q < (i128)PI_HI * PI_HI) { fprintf(stderr, "PI2_HI bad\n"); exit(2); }
    if ((i128)SQRT3_LO * SQRT3_LO >= (i128)3 * Q * Q) { fprintf(stderr, "SQRT3_LO bad\n"); exit(2); }
    if ((i128)SQRT3_HI * SQRT3_HI <= (i128)3 * Q * Q) { fprintf(stderr, "SQRT3_HI bad\n"); exit(2); }
}

static int64_t coeff_slab_lo(int64_t slo) {
    int64_t al_hi = qdiv_hi(Q, 2 * slo) - Q;
    int64_t prod_lo = (2 * al_hi >= Q) ? qmul_lo(al_hi, Q - al_hi)
                                       : qmul_lo(al_hi, 2 * Q - 3 * al_hi);
    int64_t A_lo = 2 * qsqrt_lo(prod_lo);
    int64_t num_lo = qmul_lo(qmul_lo(slo, Q - slo), A_lo);
    int64_t sA_lo = qmul_lo(slo, A_lo);
    int64_t term2_lo = 2 * qmul_lo(SQRT3_LO, sA_lo);
    int64_t sdot3_hi = 3 * Q - term2_lo;
    int64_t rad9_hi = 9 * Q - 2 * term2_lo;
    int64_t norm3_hi = qsqrt_hi(rad9_hi);
    int64_t D_hi = div_hi((i128)4 * Q + sdot3_hi + norm3_hi, 10);
    int64_t D2_hi = qmul_hi(D_hi, D_hi);
    int64_t den_hi = 3 * qmul_hi(PI2_HI, D2_hi);
    return qdiv_lo(num_lo, den_hi);
}

typedef struct {
    int64_t h0;      /* scaled by Q */
    int64_t eta0;    /* A0 * h0, scaled by Q */
    int64_t S0;      /* A0 * (A0 + B0), scaled by Q */
    int64_t sqrtS0;  /* sqrt_hi(S0), scaled by Q */
    int max_level;
    u128 vol_sum;
    i128 cthin_hi;   /* accumulated C_thin(h0) scaled by Q */
    long long n_leaves;
    long long n_case2;
} ThinCtx;

static void eval_beta_cube(ThinCtx *ctx, int64_t z2_0, int64_t z3_0, int64_t z4_0,
                           int64_t h, int level, int mult) {
    int64_t z2_1 = z2_0 + h, z3_1 = z3_0 + h, z4_1 = z4_0 + h;
    u128 vol_one = (u128)h * (u128)h * (u128)h;
    u128 vol_tot = vol_one * (u128)mult;

    int64_t D_lo = Q + qmul_lo(z2_0, z2_0) + qmul_lo(z3_0, z3_0) + qmul_lo(z4_0, z4_0);
    int64_t D_hi = Q + qmul_hi(z2_1, z2_1) + qmul_hi(z3_1, z3_1) + qmul_hi(z4_1, z4_1);
    Iv sd = {qsqrt_lo(D_lo), qsqrt_hi(D_hi)};

    Iv be[4];
    be[0] = iv_div_pos((Iv){Q, Q}, sd);
    be[1] = iv_div_pos((Iv){z2_0, z2_1}, sd);
    be[2] = iv_div_pos((Iv){z3_0, z3_1}, sd);
    be[3] = iv_div_pos((Iv){z4_0, z4_1}, sd);
    for (int j = 0; j < 4; j++) {
        if (be[j].hi > Q) be[j].hi = Q;
        if (be[j].lo < 0) be[j].lo = 0;
    }

    /* b_j = sqrt((1 - beta_j^2)/3) */
    Iv b[4];
    int64_t b2_lo[4];
    for (int j = 0; j < 4; j++) {
        int64_t be2_lo = qmul_lo(be[j].lo, be[j].lo);
        int64_t be2_hi = qmul_hi(be[j].hi, be[j].hi);
        int64_t om_lo = Q - be2_hi; if (om_lo < 0) om_lo = 0;
        int64_t om_hi = Q - be2_lo; if (om_hi < 0) om_hi = 0;
        b2_lo[j] = div_lo((i128)om_lo, 3);
        int64_t b2_hi = div_hi((i128)om_hi, 3);
        b[j].lo = qsqrt_lo(b2_lo[j]);
        b[j].hi = qsqrt_hi(b2_hi);
    }

    /* Check Case 1 eligibility: b_0^2 > 2 * eta0 (remember be[0] is largest => b[0] is smallest!) */
    int can_c1 = (b2_lo[0] > 2 * ctx->eta0);

    /* Quick check if ANY of the 8 sign patterns hits 0 in Case 1:
     * Compute products p_j = be[j] * b[j] (both >= 0) */
    int64_t p_lo[4], p_hi[4];
    for (int j = 0; j < 4; j++) {
        p_lo[j] = qmul_lo(be[j].lo, b[j].lo);
        p_hi[j] = qmul_hi(be[j].hi, b[j].hi);
    }

    int64_t c1_hi = 0, R1_hi = 0;
    int hits_c1 = 0;
    if (can_c1) {
        int64_t d1_lo = b[0].lo + qsqrt_lo(b2_lo[0] - ctx->eta0);
        c1_hi = qdiv_hi(ctx->sqrtS0, d1_lo);
        R1_hi = qmul_hi(c1_hi, ctx->h0);
        for (int mask = 0; mask < 8; mask++) {
            int64_t flo = p_lo[0], fhi = p_hi[0];
            for (int j = 1; j < 4; j++) {
                if ((mask >> (j - 1)) & 1) { flo += p_lo[j]; fhi += p_hi[j]; }
                else                        { flo -= p_hi[j]; fhi -= p_lo[j]; }
            }
            if (flo - R1_hi <= 0 && fhi + R1_hi >= 0) hits_c1++;
        }
        /* Early exact zero prune! If NO sign pattern can hit 0 in Case 1, contribution is 0! */
        if (hits_c1 == 0) {
            ctx->vol_sum += vol_tot;
            ctx->n_leaves++;
            return;
        }
    }

    /* Subdivide if not at max_level */
    if (level < ctx->max_level) {
        int64_t hh = h / 2;
        if (mult == 6) {
            for (int b2 = 0; b2 < 2; b2++)
                for (int b3 = 0; b3 < 2; b3++)
                    for (int b4 = 0; b4 < 2; b4++)
                        eval_beta_cube(ctx, z2_0 + b2*hh, z3_0 + b3*hh, z4_0 + b4*hh, hh, level + 1, 6);
        } else if (z2_0 == z3_0 && z3_0 == z4_0) {
            eval_beta_cube(ctx, z2_0,      z3_0,      z4_0,      hh, level + 1, 1);
            eval_beta_cube(ctx, z2_0 + hh, z3_0,      z4_0,      hh, level + 1, 3);
            eval_beta_cube(ctx, z2_0 + hh, z3_0 + hh, z4_0,      hh, level + 1, 3);
            eval_beta_cube(ctx, z2_0 + hh, z3_0 + hh, z4_0 + hh, hh, level + 1, 1);
        } else if (z2_0 == z3_0) {
            for (int b4 = 0; b4 < 2; b4++) {
                eval_beta_cube(ctx, z2_0,      z3_0,      z4_0 + b4*hh, hh, level + 1, 3);
                eval_beta_cube(ctx, z2_0 + hh, z3_0,      z4_0 + b4*hh, hh, level + 1, 6);
                eval_beta_cube(ctx, z2_0 + hh, z3_0 + hh, z4_0 + b4*hh, hh, level + 1, 3);
            }
        } else {
            for (int b2 = 0; b2 < 2; b2++) {
                eval_beta_cube(ctx, z2_0 + b2*hh, z3_0,      z4_0,      hh, level + 1, 3);
                eval_beta_cube(ctx, z2_0 + b2*hh, z3_0 + hh, z4_0,      hh, level + 1, 6);
                eval_beta_cube(ctx, z2_0 + b2*hh, z3_0 + hh, z4_0 + hh, hh, level + 1, 3);
            }
        }
        return;
    }

    ctx->vol_sum += vol_tot;
    ctx->n_leaves++;

    /* Compute Case 2 upper bound (ALWAYS valid everywhere on [0, Q]^3 since be[0].lo >= 1/2
     * and b[1..3].lo^2 >= 1/6 >> eta0!):
     * c2_hi = sqrt_hi(S0) / (be[0].lo * d2_lo), where d2_lo = min_{k=1..3} (b[k].lo + sqrt(b2_lo[k] - eta0)). */
    int64_t b2min = b2_lo[1];
    int64_t bmin_k = b[1].lo;
    for (int k = 2; k <= 3; k++) {
        if (b2_lo[k] < b2min) { b2min = b2_lo[k]; bmin_k = b[k].lo; }
    }
    if (b2min <= ctx->eta0) { fprintf(stderr, "FATAL: b2min <= eta0 in Case 2\n"); exit(2); }
    int64_t d2_lo = bmin_k + qsqrt_lo(b2min - ctx->eta0);
    int64_t c2_hi = qdiv_hi(ctx->sqrtS0, qmul_lo(be[0].lo, d2_lo));
    int64_t R2_hi = qmul_hi(c2_hi, ctx->h0);
    if (R2_hi >= Q / 2) { fprintf(stderr, "FATAL: R2_hi too large\n"); exit(2); }
    /* Contribution coeff of h^2 in Case 2: 8 * c2^2 / (4 * (1 - R2)) = 2 * c2^2 / (1 - R2) */
    int64_t coeff2 = qdiv_hi(2 * qmul_hi(c2_hi, c2_hi), Q - R2_hi);

    int64_t coeff_best = coeff2;
    if (can_c1) {
        /* Contribution coeff of h^2 in Case 1: hits_c1 * 2 * c1^2 / 4 = hits_c1 * c1^2 / 2
         * (with NO 1/(1-R1) denominator because ||b(beta)||_2 = 1 exactly!) */
        int64_t coeff1 = div_hi((i128)hits_c1 * qmul_hi(c1_hi, c1_hi), 2);
        if (coeff1 < coeff_best) coeff_best = coeff1;
    } else {
        ctx->n_case2++;
    }

    int64_t D2_lo = qmul_lo(D_lo, D_lo);
    int64_t J_hi = qdiv_hi((int64_t)(32 * mult) * Q, qmul_lo(PI2_LO, D2_lo));

    if ((vol_one & ((u128)Q - 1)) != 0) { fprintf(stderr, "FATAL: vol_one not div by Q\n"); exit(2); }
    u128 vol_dQ = vol_one >> SHIFT;
    u128 Q2_u = (u128)Q * (u128)Q;

    /* J_hi * coeff_best (both scaled by Q) -> scaled by Q via div_hi(..., Q) */
    i128 jc = div_hi((i128)J_hi * coeff_best, Q);
    u128 prod = vol_dQ * (u128)jc;
    ctx->cthin_hi += (i128)((prod + Q2_u - 1) / Q2_u);
}

int main(void) {
    verify_constants();

    /* Test h0 = 4/1000 = 1/250 */
    int h0_num = 4, h0_den = 1000;
    int64_t h0 = div_hi((i128)h0_num * Q, h0_den);
    /* s_min(h0) = (1 - 2*h0) / (3 - 2*h0) */
    int64_t s_min = qdiv_lo(Q - 2 * h0, 3 * Q - 2 * h0);
    /* K0 = 4 / (3 - 2*h0) */
    int64_t K0 = qdiv_hi(4 * Q, 3 * Q - 2 * h0);
    /* Unified bound covering BOTH s in [265/1000, 1/3] AND s in (1/3, 344/1000]:
     *   - For s <= 1/3: s - 1/3 <= 0, and s >= s_min(h0) = (1 - 2*h0)/(3 - 2*h0),
     *     so 2*(1-s) <= K0 = 4/(3 - 2*h0).
     *   - For s in (1/3, 344/1000]: 4-contact Cauchy-Binet gives
     *     2*h >= W_tilde >= (16*(1-2s)/(3*sqrt(6)))*sqrt(3s-1) >= 0.679*sqrt(3s-1) > (2/3)*sqrt(3s-1),
     *     so 3*s - 1 < 9*h^2, i.e., s - 1/3 < 3*h^2 <= 3*h0*h.
     *   Thus for ALL s in [s_min(h0), 344/1000] and ALL h in (0, h0]:
     *     x_j <= (s - 1/3)*(1 - beta_j^2) + 2*(1-s)*h*|alpha_j*beta_j| <= (K0/2 + 3*h0)*h = B0*h,
     *     sum x_j^+ <= 3*(s - 1/3) + 2*(1-s)*h*1 <= (K0 + 9*h0)*h = A0*h,
     *     sum x_j^2 = sum (x_j^+)^2 + sum (x_j^-)^2 <= A0*(A0 + B0)*h^2 = S0*h^2! */
    int64_t A0 = K0 + 9 * h0;
    int64_t B0 = (K0 + 1) / 2 + 3 * h0;
    int64_t eta0 = qmul_hi(A0, h0);
    int64_t S0 = qmul_hi(A0, A0 + B0);
    int64_t sqrtS0 = qsqrt_hi(S0);

    ThinCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.h0 = h0;
    ctx.eta0 = eta0;
    ctx.S0 = S0;
    ctx.sqrtS0 = sqrtS0;
    ctx.max_level = 6; /* 64^3 cube grid on [0, 1]^3 with exact orbit symmetry */

    eval_beta_cube(&ctx, 0, 0, 0, Q, 0, 1);

    u128 root_vol = (u128)Q * (u128)Q * (u128)Q;
    if (ctx.vol_sum != root_vol) {
        fprintf(stderr, "FATAL: exact u128 volume conservation failed!\n");
        exit(2);
    }

    int64_t cthin_hi = (int64_t)ctx.cthin_hi;
    int64_t lhs_hi = qmul_hi(cthin_hi, h0); /* C_thin(h0) * h0 */
    int64_t cslab_lo = coeff_slab_lo(s_min);

    printf("=== ZERO-FLOAT C99 CERTIFIER: certify_thin (P8_cross thin-slab kill) ===\n");
    printf("h0 = %d/%d | s_min(h0) >= %lld/1e6 | leaves = %lld (case2 = %lld)\n",
           h0_num, h0_den, (long long)div_lo((i128)s_min * 1000000LL, Q),
           ctx.n_leaves, ctx.n_case2);
    printf("Exact u128 volume conservation: PASS (sum == Q^3)\n");
    printf("C_thin(h0) <= %lld / 1e4  (real <= %lld.%04lld)\n",
           (long long)div_hi((i128)cthin_hi * 10000LL, Q),
           (long long)(div_hi((i128)cthin_hi * 10000LL, Q) / 10000LL),
           (long long)(div_hi((i128)cthin_hi * 10000LL, Q) % 10000LL));
    printf("C_thin(h0) * h0 <= %lld / 1e6\n", (long long)div_hi((i128)lhs_hi * 1000000LL, Q));
    printf("c_slab(s_min)   >= %lld / 1e6\n", (long long)div_lo((i128)cslab_lo * 1000000LL, Q));

    if (lhs_hi < cslab_lo) {
        printf("VERDICT: PASS (ALL h in (0, %d/%d] strictly certified: C_thin(h0)*h0 < c_slab(s_min)!)\n",
               h0_num, h0_den);
        return 0;
    } else {
        printf("VERDICT: FAIL\n");
        return 1;
    }
}
