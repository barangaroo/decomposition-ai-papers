/*
 * certify_c15.c — Standalone zero-float (pure __int128 / u256, zero FP, zero libm)
 * C99 replay verifier for the exact 15-circle packing in a circle theorem:
 *   R_15 = 1 + sqrt(6 + 2/sqrt(5) + 4*sqrt(1 + 2/sqrt(5))).
 *
 * Compile with:
 *   clang -std=c99 -O3 -Wall -Wextra -Werror -I<zerofloat_c/include> certify_c15.c -o certify_c15
 * (Zero -lm, zero float/double tokens, verified clean under ASan/UBSan and nm -u.)
 */
#include "zf_trig56.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_COMP_5 128
#define MAX_COMP_6 200
#define MAX_COMP_7 1600

typedef struct {
    zf_iv pi;
    zf_iv h5;
    zf_iv rho5;
    zf_iv r15_sq;
    zf_iv r15;
    zf_iv d15;
    zf_iv th0;
    zf_iv amin;
    int64_t qr;
    int64_t d15_hi_g;
    int64_t cut_3_16;
    int64_t cut_1_4;
    int64_t cut_one;
    int64_t anal_lo;
    int64_t anal_hi;
} C15Ctx;

static void ctx_init(C15Ctx *ctx, int64_t qr, int64_t d15_hi_g,
                     int64_t cut_3_16, int64_t cut_1_4, int64_t cut_one,
                     int64_t anal_lo, int64_t anal_hi) {
    ctx->pi = zf_pi_q56();
    zf_iv s5 = iv_sqrt(iv_from_int(5));
    zf_iv two_div_s5 = iv_div(iv_from_int(2), s5);
    ctx->h5 = iv_sqrt(iv_add(iv_from_int(1), two_div_s5));
    ctx->rho5 = iv_sqrt(iv_add(iv_from_int(2), two_div_s5));
    ctx->r15_sq = iv_add(iv_add(iv_from_int(6), two_div_s5), iv_mul_int(ctx->h5, 4));
    ctx->r15 = iv_sqrt(ctx->r15_sq);
    ctx->d15 = iv_sub(ctx->r15, iv_div(iv_from_int(4), ctx->r15));
    zf_iv cos_th0 = iv_sub(iv_from_int(1), iv_div(iv_from_int(2), ctx->r15_sq));
    ctx->th0 = iv_make(zf_acos_lo_q56(cos_th0.hi, ctx->pi),
                       zf_acos_hi_q56(cos_th0.lo, ctx->pi));
    ctx->amin = iv_sub(ctx->r15, iv_from_int(2));

    ctx->qr = qr;
    ctx->d15_hi_g = d15_hi_g;
    ctx->cut_3_16 = cut_3_16;
    ctx->cut_1_4 = cut_1_4;
    ctx->cut_one = cut_one;
    ctx->anal_lo = anal_lo;
    ctx->anal_hi = anal_hi;

    /* Verify exact grid parameter containment */
    ZF_ASSERT(qr == 65536, "Expected QR == 65536");
    ZF_ASSERT(cut_3_16 * 16 == 3 * qr, "cut_3_16 != 3/16");
    ZF_ASSERT(cut_1_4 * 4 == qr, "cut_1_4 != 1/4");
    ZF_ASSERT(cut_one == qr, "cut_one != 1");
    ZF_ASSERT(iv_from_rat(d15_hi_g, qr).lo > ctx->d15.hi, "d15_hi_g does not strictly exceed D15");

    /* Analytic cube [anal_lo/qr, anal_hi/qr] must lie strictly inside [rho5 - 1/32, rho5 + 1/32] */
    zf_iv eps_1_32 = iv_from_rat(1, 32);
    zf_iv alo_iv = iv_from_rat(anal_lo, qr);
    zf_iv ahi_iv = iv_from_rat(anal_hi, qr);
    ZF_ASSERT(alo_iv.lo >= iv_sub(ctx->rho5, eps_1_32).hi, "anal_lo below rho5 - 1/32");
    ZF_ASSERT(ahi_iv.hi <= iv_add(ctx->rho5, eps_1_32).lo, "anal_hi above rho5 + 1/32");
}

/* Certified lower bound on Theta(a, b) at exact grid point (a_g/qr, b_g/qr) in Q56 */
static zf_i128 theta_pt_lo_q56(const C15Ctx *ctx, int64_t a_g, int64_t b_g) {
    int64_t two_qr = 2 * ctx->qr;
    if (a_g + b_g <= two_qr) return ctx->pi.lo;
    int64_t diff = (a_g >= b_g) ? (a_g - b_g) : (b_g - a_g);
    if (diff >= two_qr) return 0;
    /* Exact rational cosine: (a_g^2 + b_g^2 - 4*qr^2) / (2 * a_g * b_g) */
    zf_i128 num = (zf_i128)a_g * (zf_i128)a_g + (zf_i128)b_g * (zf_i128)b_g
                  - (zf_i128)4 * (zf_i128)ctx->qr * (zf_i128)ctx->qr;
    zf_i128 den = (zf_i128)2 * (zf_i128)a_g * (zf_i128)b_g;
    zf_iv cos_iv = iv_from_rat_i128(num, den);
    return zf_acos_lo_q56(cos_iv.hi, ctx->pi);
}

/* Certified lower bound on Theta(a, b) over rectangle [a0, a1] x [b0, b1] (exact 4-corner theorem!) */
static zf_i128 theta_box_lo_q56(const C15Ctx *ctx, int64_t a0, int64_t a1, int64_t b0, int64_t b1) {
    ZF_ASSERT(a0 > 0 && a0 <= a1 && b0 > 0 && b0 <= b1, "Invalid box in theta_box_lo_q56");
    zf_i128 t1 = theta_pt_lo_q56(ctx, a0, b0);
    zf_i128 t2 = theta_pt_lo_q56(ctx, a0, b1);
    zf_i128 t3 = theta_pt_lo_q56(ctx, a1, b0);
    zf_i128 t4 = theta_pt_lo_q56(ctx, a1, b1);
    zf_i128 m1 = (t1 < t2) ? t1 : t2;
    zf_i128 m2 = (t3 < t4) ? t3 : t4;
    return (m1 < m2) ? m1 : m2;
}

/* Certified lower bound on psi(a) at exact grid point a_g/qr in Q56.
 * Since psi(a) is strictly increasing on [0, D15_HI] (as D15_HI < sqrt(r15^2 - 4) ~ 2.898),
 * min_{a in [a0, a1]} psi(a) = psi(a0). */
static zf_i128 psi_pt_lo_q56(const C15Ctx *ctx, int64_t a_g) {
    zf_iv a_iv = iv_from_rat(a_g, ctx->qr);
    if (a_iv.lo <= ctx->amin.hi) return 0;
    zf_iv num = iv_sub(iv_add(iv_sqr(a_iv), ctx->r15_sq), iv_from_int(4));
    zf_iv den = iv_mul_int(iv_mul(a_iv, ctx->r15), 2);
    zf_iv cos_iv = iv_div(num, den);
    return zf_acos_lo_q56(cos_iv.hi, ctx->pi);
}

/* Verify all analytic & 2D grid lemmas (Lemmas 1, 2, 3a, 3b, 4a, 4b, 5) */
static void verify_analytic_lemmas(const C15Ctx *ctx) {
    zf_i128 two_pi_hi = zf_i128_mul_checked(2, ctx->pi.hi);

    /* Lemma 1 (Outer cap): 11 * th0 > 2 * pi */
    ZF_ASSERT(zf_i128_mul_checked(11, ctx->th0.lo) > two_pi_hi, "Lemma 1 (11*th0 > 2*pi) failed");

    /* Lemma 2 (Inner cap): 8 * Theta(D15_HI, D15_HI) > 2 * pi */
    zf_i128 th_d15_lo = theta_box_lo_q56(ctx, ctx->cut_one, ctx->d15_hi_g, ctx->cut_one, ctx->d15_hi_g);
    ZF_ASSERT(zf_i128_mul_checked(8, th_d15_lo) > two_pi_hi, "Lemma 2 (8*Theta_min([1,D15]^2) > 2*pi) failed");

    /* Lemma 3a & 3b (Center point a_0 <= 3/16 => remaining inner points >= 29/16):
     * Also note Theta_min([29/16, D15]^2) >= th_d15_lo > th0.hi >= psi(a)+psi(b)-th0! */
    ZF_ASSERT(th_d15_lo > ctx->th0.hi, "Need Theta_min([1,D15]^2) > th0 for n_j=0 sector bound");
    int64_t g_29_16 = (29 * ctx->qr) / 16;
    zf_i128 psi29_lo = psi_pt_lo_q56(ctx, g_29_16);
    ZF_ASSERT(zf_i128_mul_checked(6, ctx->th0.lo) + zf_i128_mul_checked(8, psi29_lo) > two_pi_hi,
              "Lemma 3a ((5,10) center a0<=3/16) failed");
    ZF_ASSERT(zf_i128_mul_checked(4, ctx->th0.lo) + zf_i128_mul_checked(10, psi29_lo) > two_pi_hi,
              "Lemma 3b ((6,9) center a0<=3/16) failed");

    /* Verify psi'(a) > 0 on [0, D15_HI]: D15_HI^2 < r15^2 - 4 */
    zf_iv d15_hi_iv = iv_from_rat(ctx->d15_hi_g, ctx->qr);
    ZF_ASSERT(iv_sqr(d15_hi_iv).hi < iv_sub(ctx->r15_sq, iv_from_int(4)).lo,
              "psi monotonicity check D15_HI^2 < r15^2 - 4 failed");

    /* Lemma 4a ((8,7) and (7,8)-no-center):
     * On [1, D15_HI]^2, with t = 17/100:
     *   7 * (83 * Theta(a,b) + 17 * (psi(a) + psi(b))) > 100 * 2 * pi.
     * Check on 32x32 exact integer grid with exact u256 area conservation! */
    {
        const int N = 32;
        int64_t edges[33];
        int64_t span = ctx->d15_hi_g - ctx->cut_one;
        for (int i = 0; i <= N; ++i) edges[i] = ctx->cut_one + (span * i) / N;
        ZF_ASSERT(edges[0] == ctx->cut_one && edges[N] == ctx->d15_hi_g, "Lemma 4a grid endpoints");
        zf_u256 area_cov = u256_zero();
        zf_i128 rhs = zf_i128_mul_checked(100, two_pi_hi);
        for (int i = 0; i < N; ++i) {
            zf_i128 pa = psi_pt_lo_q56(ctx, edges[i]);
            for (int j = 0; j < N; ++j) {
                zf_i128 pb = psi_pt_lo_q56(ctx, edges[j]);
                zf_i128 th = theta_box_lo_q56(ctx, edges[i], edges[i + 1], edges[j], edges[j + 1]);
                zf_i128 h = zf_i128_mul_checked(83, th) + zf_i128_mul_checked(17, pa + pb);
                ZF_ASSERT(zf_i128_mul_checked(7, h) > rhs, "Lemma 4a cell failed");
                uint64_t w1 = (uint64_t)(edges[i + 1] - edges[i]);
                uint64_t w2 = (uint64_t)(edges[j + 1] - edges[j]);
                area_cov = u256_add_checked(area_cov, u128_mul_u256((zf_u128)w1, (zf_u128)w2));
            }
        }
        zf_domain_check_u256(area_cov, u128_mul_u256((zf_u128)span, (zf_u128)span), "Lemma 4a [1, D15_HI]^2");
    }

    /* Lemma 4b ((7,8) with center a_0 <= 1/4 => 6 inner points in [7/4, D15_HI]):
     * With t = 56/100:
     *   6 * (44 * Theta(a,b) + 56 * (psi(a) + psi(b))) + 56 * 2 * th0 > 100 * 2 * pi.
     * Check on 16x16 exact integer grid with exact u256 area conservation! */
    {
        const int N = 16;
        int64_t lo_7_4 = (7 * ctx->qr) / 4;
        int64_t edges[17];
        int64_t span = ctx->d15_hi_g - lo_7_4;
        for (int i = 0; i <= N; ++i) edges[i] = lo_7_4 + (span * i) / N;
        ZF_ASSERT(edges[0] == lo_7_4 && edges[N] == ctx->d15_hi_g, "Lemma 4b grid endpoints");
        zf_u256 area_cov = u256_zero();
        zf_i128 rhs = zf_i128_mul_checked(100, two_pi_hi);
        zf_i128 bonus = zf_i128_mul_checked(112, ctx->th0.lo);
        for (int i = 0; i < N; ++i) {
            zf_i128 pa = psi_pt_lo_q56(ctx, edges[i]);
            for (int j = 0; j < N; ++j) {
                zf_i128 pb = psi_pt_lo_q56(ctx, edges[j]);
                zf_i128 th = theta_box_lo_q56(ctx, edges[i], edges[i + 1], edges[j], edges[j + 1]);
                zf_i128 h = zf_i128_mul_checked(44, th) + zf_i128_mul_checked(56, pa + pb);
                ZF_ASSERT(zf_i128_mul_checked(6, h) + bonus > rhs, "Lemma 4b cell failed");
                uint64_t w1 = (uint64_t)(edges[i + 1] - edges[i]);
                uint64_t w2 = (uint64_t)(edges[j + 1] - edges[j]);
                area_cov = u256_add_checked(area_cov, u128_mul_u256((zf_u128)w1, (zf_u128)w2));
            }
        }
        zf_domain_check_u256(area_cov, u128_mul_u256((zf_u128)span, (zf_u128)span), "Lemma 4b [7/4, D15_HI]^2");
    }

    /* Lemma 5 (Odd-5-cycle analytic local optimality on [rho5 - 1/32, rho5 + 1/32]^5):
     * Verify:
     *   (a) psi''(a) >= -9/2 on [rho5 - 1/32, rho5 + 1/32] (32 subintervals, exact Q56),
     *       giving K_psi = (1/2) * (9/2) = 9/4.
     *   (b) min eigenvalue of Hess(Theta(a,b)) >= -1/2 on [rho5 - 1/32, rho5 + 1/32]^2
     *       (16x16 subboxes, exact Q56), giving K_th = (1/2) * (1/2) = 1/4 < 9/4.
     *   (c) c2 = h5/rho5 > c1 = 1/(rho5*h5) and (2/5)*c1 > 2 * (9/4) * (1/32) = 9/64. */
    {
        zf_iv eps = iv_from_rat(1, 32);
        zf_iv a_dom_lo = iv_sub(ctx->rho5, eps);
        zf_iv a_dom_hi = iv_add(ctx->rho5, eps);
        zf_i128 dom_lo = a_dom_lo.lo;
        zf_i128 dom_hi = a_dom_hi.hi;
        zf_i128 span = dom_hi - dom_lo;
        zf_iv r2_m4 = iv_sub(ctx->r15_sq, iv_from_int(4));
        zf_iv neg_9_2 = iv_from_rat(-9, 2);

        /* (a) 32 subintervals for psi''(a) >= -9/2 */
        const int NS = 32;
        for (int k = 0; k < NS; ++k) {
            zf_i128 x0 = dom_lo + (span * k) / NS;
            zf_i128 x1 = dom_lo + (span * (k + 1)) / NS + ((k + 1 == NS) ? 0 : 1);
            if (x1 > dom_hi) x1 = dom_hi;
            zf_iv a = iv_make(x0, x1);
            zf_iv a2 = iv_sqr(a);
            zf_iv a3 = iv_mul(a2, a);
            zf_iv g = iv_div(iv_add(a2, r2_m4), iv_mul_int(iv_mul(a, ctx->r15), 2));
            zf_iv gp = iv_div(iv_sub(a2, r2_m4), iv_mul_int(iv_mul(a2, ctx->r15), 2));
            zf_iv gpp = iv_div(r2_m4, iv_mul(a3, ctx->r15));
            zf_iv s2 = iv_sub(iv_from_int(1), iv_sqr(g));
            zf_iv denom = iv_mul(s2, iv_sqrt(s2));
            zf_iv psi2 = iv_neg(iv_div(iv_add(iv_mul(gpp, s2), iv_mul(g, iv_sqr(gp))), denom));
            ZF_ASSERT(psi2.lo > neg_9_2.hi, "Lemma 5(a): psi''(a) >= -9/2 failed");
        }

        /* (b) 16x16 subboxes for min_eig(Hess Theta(a,b)) >= -1/2 */
        const int NB = 16;
        zf_iv neg_half = iv_from_rat(-1, 2);
        for (int i = 0; i < NB; ++i) {
            zf_i128 x0 = dom_lo + (span * i) / NB;
            zf_i128 x1 = dom_lo + (span * (i + 1)) / NB + ((i + 1 == NB) ? 0 : 1);
            if (x1 > dom_hi) x1 = dom_hi;
            zf_iv a = iv_make(x0, x1);
            zf_iv a2 = iv_sqr(a);
            zf_iv a3 = iv_mul(a2, a);
            for (int j = i; j < NB; ++j) {
                zf_i128 y0 = dom_lo + (span * j) / NB;
                zf_i128 y1 = dom_lo + (span * (j + 1)) / NB + ((j + 1 == NB) ? 0 : 1);
                if (y1 > dom_hi) y1 = dom_hi;
                zf_iv b = iv_make(y0, y1);
                zf_iv b2 = iv_sqr(b);
                zf_iv b3 = iv_mul(b2, b);
                zf_iv ab = iv_mul(a, b);
                zf_iv a2b2 = iv_sqr(ab);
                zf_iv f = iv_div(iv_sub(iv_add(a2, b2), iv_from_int(4)), iv_mul_int(ab, 2));
                zf_iv fa = iv_div(iv_add(iv_sub(a2, b2), iv_from_int(4)), iv_mul_int(iv_mul(a2, b), 2));
                zf_iv fb = iv_div(iv_add(iv_sub(b2, a2), iv_from_int(4)), iv_mul_int(iv_mul(a, b2), 2));
                zf_iv faa = iv_div(iv_sub(b2, iv_from_int(4)), iv_mul(a3, b));
                zf_iv fbb = iv_div(iv_sub(a2, iv_from_int(4)), iv_mul(a, b3));
                zf_iv fab = iv_neg(iv_div(iv_add(iv_add(a2, b2), iv_from_int(4)), iv_mul_int(a2b2, 2)));
                zf_iv s2 = iv_sub(iv_from_int(1), iv_sqr(f));
                zf_iv denom = iv_mul(s2, iv_sqrt(s2));
                zf_iv haa = iv_neg(iv_div(iv_add(iv_mul(faa, s2), iv_mul(f, iv_sqr(fa))), denom));
                zf_iv hbb = iv_neg(iv_div(iv_add(iv_mul(fbb, s2), iv_mul(f, iv_sqr(fb))), denom));
                zf_iv hab = iv_neg(iv_div(iv_add(iv_mul(fab, s2), iv_mul(f, iv_mul(fa, fb))), denom));
                zf_iv tr = iv_add(haa, hbb);
                zf_iv disc = iv_sqrt(iv_add(iv_sqr(iv_sub(haa, hbb)), iv_mul_int(iv_sqr(hab), 4)));
                zf_iv lam_min = iv_div_int(iv_sub(tr, disc), 2);
                ZF_ASSERT(lam_min.lo > neg_half.hi, "Lemma 5(b): min_eig(Hess Theta) >= -1/2 failed");
            }
        }

        /* (c) Final linear margin check */
        zf_iv c1 = iv_inv(iv_mul(ctx->rho5, ctx->h5));
        zf_iv c2 = iv_div(ctx->h5, ctx->rho5);
        ZF_ASSERT(c2.lo > c1.hi, "Lemma 5(c): c2 > c1 failed");
        zf_iv lhs = iv_div_int(iv_mul_int(c1, 2), 5);
        zf_iv rhs = iv_from_rat(9, 64);
        ZF_ASSERT(lhs.lo > rhs.hi, "Lemma 5(c): (2/5)*c1 > 9/64 failed");
    }
    printf("Analytic & 2D grid lemmas (Lemmas 1, 2, 3a, 3b, 4a, 4b, 5): ALL VERIFIED!\n");
}

/* Composition structure & canonical enumeration */
typedef struct {
    int n_in, n_out, M;
    int comp[8];
    int node_type[16];
    int node_idx[16];
} CompInfo;

static CompInfo make_comp(const int *c, int n_in, int n_out) {
    CompInfo ci;
    ci.n_in = n_in;
    ci.n_out = n_out;
    ci.M = n_in + n_out;
    int pos = 0, oi = 0;
    for (int k = 0; k < n_in; ++k) {
        ci.comp[k] = c[k];
        ci.node_type[pos] = 0;
        ci.node_idx[pos] = k;
        ++pos;
        for (int s = 0; s < c[k]; ++s) {
            ci.node_type[pos] = 1;
            ci.node_idx[pos] = oi++;
            ++pos;
        }
    }
    ZF_ASSERT(oi == n_out && pos == ci.M, "Composition sum mismatch");
    return ci;
}

static int cmp_arr(const int *a, const int *b, int m) {
    for (int i = 0; i < m; ++i) {
        if (a[i] != b[i]) return (a[i] < b[i]) ? -1 : 1;
    }
    return 0;
}

static void canon_dihedral(const int *v, int m, int *out) {
    memcpy(out, v, (size_t)m * sizeof(int));
    int tmp[8];
    for (int r = 0; r < m; ++r) {
        for (int i = 0; i < m; ++i) tmp[i] = v[(i + r) % m];
        if (cmp_arr(tmp, out, m) < 0) memcpy(out, tmp, (size_t)m * sizeof(int));
        for (int i = 0; i < m; ++i) tmp[i] = v[(m - 1 - i + r) % m];
        if (cmp_arr(tmp, out, m) < 0) memcpy(out, tmp, (size_t)m * sizeof(int));
    }
}

static void canon_rooted_rev(const int *v, int m, int *out) {
    int rev[8];
    for (int i = 0; i < m; ++i) rev[i] = v[m - 1 - i];
    if (cmp_arr(v, rev, m) <= 0) memcpy(out, v, (size_t)m * sizeof(int));
    else memcpy(out, rev, (size_t)m * sizeof(int));
}

typedef struct {
    int items[MAX_COMP_7][8];
    int seen[MAX_COMP_7];
    int count;
    int m;
    int mode; /* 0 = dihedral, 1 = rooted reversal */
} CompSet;

static void cs_add(CompSet *cs, const int *v) {
    int c[8];
    if (cs->mode == 0) canon_dihedral(v, cs->m, c);
    else canon_rooted_rev(v, cs->m, c);
    for (int i = 0; i < cs->count; ++i) {
        if (cmp_arr(cs->items[i], c, cs->m) == 0) return;
    }
    ZF_ASSERT(cs->count < MAX_COMP_7, "CompSet capacity exceeded");
    memcpy(cs->items[cs->count], c, (size_t)cs->m * sizeof(int));
    cs->seen[cs->count] = 0;
    cs->count++;
}

static void cs_gen_rec(CompSet *cs, int rem, int idx, int *cur) {
    if (idx == cs->m - 1) {
        cur[idx] = rem;
        cs_add(cs, cur);
        return;
    }
    for (int v = 0; v <= rem; ++v) {
        cur[idx] = v;
        cs_gen_rec(cs, rem - v, idx + 1, cur);
    }
}

static void cs_init(CompSet *cs, int total, int m, int mode) {
    cs->count = 0;
    cs->m = m;
    cs->mode = mode;
    int cur[8];
    cs_gen_rec(cs, total, 0, cur);
}

static void cs_mark(CompSet *cs, const int *v) {
    for (int i = 0; i < cs->count; ++i) {
        if (cmp_arr(cs->items[i], v, cs->m) == 0) {
            ZF_ASSERT(cs->seen[i] == 0, "Duplicate composition in certificate");
            cs->seen[i] = 1;
            return;
        }
    }
    ZF_DIE("Unexpected/non-canonical composition in certificate");
}

static void cs_assert_all_seen(const CompSet *cs, const char *label) {
    for (int i = 0; i < cs->count; ++i) {
        if (cs->seen[i] == 0) {
            fprintf(stderr, "MISSING COMPOSITION in %s (index %d)\n", label, i);
            exit(1);
        }
    }
}

/* Global stats */
static uint64_t g_total_leaves = 0;
static uint64_t g_analytic_leaves = 0;
static uint64_t g_sym_leaves = 0;
static uint64_t g_pair_leaves = 0;
static uint64_t g_cycle_leaves = 0;
static zf_i128  g_min_cycle_margin = ZF_I128_MAX;

static zf_u256 box_hypervol(const int64_t *lo, const int64_t *hi, int dim) {
    zf_u256 vol = u256_from_u64(1ULL);
    for (int i = 0; i < dim; ++i) {
        ZF_ASSERT(hi[i] > lo[i], "Zero or negative box width");
        vol = u256_mul_u64(vol, (uint64_t)(hi[i] - lo[i]));
    }
    return vol;
}

static int propagate_box_exact(int n_in, const int64_t *lo, const int64_t *hi,
                               int64_t two_qr, int64_t *l, int64_t *h) {
    for (int i = 0; i < n_in; ++i) { l[i] = lo[i]; h[i] = hi[i]; }
    int changed = 1;
    while (changed) {
        changed = 0;
        for (int i = 0; i < n_in; ++i) {
            for (int j = i + 1; j < n_in; ++j) {
                if (h[i] + h[j] <= two_qr) return 0; /* empty! */
                int64_t nl_j = two_qr - h[i];
                if (nl_j > l[j]) { l[j] = nl_j; changed = 1; }
                int64_t nl_i = two_qr - h[j];
                if (nl_i > l[i]) { l[i] = nl_i; changed = 1; }
                if (l[i] > h[i] || l[j] > h[j]) return 0; /* empty! */
            }
        }
    }
    return 1;
}

/* Read and verify one binary split tree recursively */
static zf_u256 verify_tree_node(FILE *fp, const C15Ctx *ctx, const CompInfo *ci,
                                int64_t *lo, int64_t *hi, int is_22222) {
    char tok[8];
    ZF_ASSERT(fscanf(fp, "%7s", tok) == 1, "Unexpected EOF while reading tree node");

    if (tok[0] == 'S' && tok[1] == '\0') {
        int dim = -1;
        long long cut_ll = 0;
        ZF_ASSERT(fscanf(fp, "%d %lld", &dim, &cut_ll) == 2, "Malformed S node");
        ZF_ASSERT(dim >= 0 && dim < ci->n_in, "Split dim out of range");
        int64_t cut = (int64_t)cut_ll;
        ZF_ASSERT(cut > lo[dim] && cut < hi[dim], "Split cut not strictly inside box");

        int64_t old_hi = hi[dim];
        hi[dim] = cut;
        zf_u256 v1 = verify_tree_node(fp, ctx, ci, lo, hi, is_22222);
        hi[dim] = old_hi;

        int64_t old_lo = lo[dim];
        lo[dim] = cut;
        zf_u256 v2 = verify_tree_node(fp, ctx, ci, lo, hi, is_22222);
        lo[dim] = old_lo;

        return u256_add_checked(v1, v2);
    }

    ZF_ASSERT(tok[0] == 'L' && tok[1] == '\0', "Expected S or L token");
    char kind[8];
    ZF_ASSERT(fscanf(fp, "%7s", kind) == 1, "Missing leaf kind");
    g_total_leaves++;

    if (kind[0] == 'A' && kind[1] == '\0') {
        ZF_ASSERT(is_22222, "Analytic leaf only permitted on (2,2,2,2,2)");
        for (int i = 0; i < 5; ++i) {
            ZF_ASSERT(lo[i] >= ctx->anal_lo && hi[i] <= ctx->anal_hi,
                      "Analytic leaf not contained in [ANAL_LO, ANAL_HI]^5");
        }
        g_analytic_leaves++;
        return box_hypervol(lo, hi, ci->n_in);
    }

    if (kind[0] == 'Y' && kind[1] == '\0') {
        ZF_ASSERT(is_22222, "D5 symmetry leaf only permitted on (2,2,2,2,2)");
        int ok = 0;
        for (int i = 1; i < 5; ++i) {
            if (hi[0] < lo[i]) ok = 1;
        }
        if (lo[1] > hi[4]) ok = 1;
        ZF_ASSERT(ok, "D5 symmetry leaf condition not satisfied");
        g_sym_leaves++;
        return box_hypervol(lo, hi, ci->n_in);
    }

    if (kind[0] == 'P' && kind[1] == '\0') {
        int pi = -1, pj = -1;
        ZF_ASSERT(fscanf(fp, "%d %d", &pi, &pj) == 2, "Malformed L P leaf");
        ZF_ASSERT(pi >= 0 && pj > pi && pj < ci->n_in, "L P indices out of range");
        int64_t l[8], h[8];
        int feasible = propagate_box_exact(ci->n_in, lo, hi, 2 * ctx->qr, l, h);
        ZF_ASSERT(!feasible, "L P leaf box is NOT empty under a_i + a_j > 2 propagation");
        g_pair_leaves++;
        return box_hypervol(lo, hi, ci->n_in);
    }

    if (kind[0] == 'C' && kind[1] == '\0') {
        int clen = 0;
        ZF_ASSERT(fscanf(fp, "%d", &clen) == 1, "Malformed L C length");
        ZF_ASSERT(clen >= 2 && clen <= ci->M, "Cycle length out of range");
        int nodes[16], etypes[16], used[16];
        memset(used, 0, sizeof(used));
        for (int s = 0; s < clen; ++s) {
            ZF_ASSERT(fscanf(fp, "%d %d", &nodes[s], &etypes[s]) == 2, "Malformed cycle step");
            ZF_ASSERT(nodes[s] >= 0 && nodes[s] < ci->M, "Cycle node out of range");
            ZF_ASSERT(!used[nodes[s]], "Non-simple cycle (repeated vertex)");
            used[nodes[s]] = 1;
        }

        int64_t l[8], h[8];
        int feasible = propagate_box_exact(ci->n_in, lo, hi, 2 * ctx->qr, l, h);
        if (!feasible) {
            /* Box already empty by a_i + a_j > 2! */
            g_cycle_leaves++;
            return box_hypervol(lo, hi, ci->n_in);
        }

        zf_i128 sum_lb = 0;
        int wind = 0;
        for (int s = 0; s < clen; ++s) {
            int u = nodes[s];
            int v = nodes[(s + 1) % clen];
            int et = etypes[s];
            if (v < u) wind++;

            zf_i128 edge_lb = 0;
            int tu = ci->node_type[u], tv = ci->node_type[v];
            int iu = ci->node_idx[u],  iv = ci->node_idx[v];
            if (et == 0) {
                edge_lb = 0;
            } else if (et == 1) {
                ZF_ASSERT(tu == 0 && tv == 0 && iu != iv, "Invalid et=1 (inner-inner) edge");
                edge_lb = theta_box_lo_q56(ctx, l[iu], h[iu], l[iv], h[iv]);
            } else if (et == 2) {
                ZF_ASSERT(tu == 1 && tv == 1 && iu != iv, "Invalid et=2 (outer-outer) edge");
                int cnt = (iv - iu + ci->n_out) % ci->n_out;
                ZF_ASSERT(cnt >= 1 && cnt < ci->n_out, "Invalid outer count");
                edge_lb = zf_i128_mul_checked(cnt, ctx->th0.lo);
            } else if (et == 3) {
                if (tu == 0 && tv == 1) {
                    edge_lb = psi_pt_lo_q56(ctx, l[iu]);
                } else if (tu == 1 && tv == 0) {
                    edge_lb = psi_pt_lo_q56(ctx, l[iv]);
                } else {
                    ZF_DIE("Invalid et=3 (inner-outer) edge");
                }
            } else {
                ZF_DIE("Unknown edge type in cycle witness");
            }
            sum_lb = zf_i128_add_checked(sum_lb, edge_lb);
        }
        ZF_ASSERT(wind >= 1, "Cycle winding number < 1");
        zf_i128 rhs = zf_i128_mul_checked(2 * wind, ctx->pi.hi);
        ZF_ASSERT(sum_lb > rhs, "Cycle witness failed: sum_lb <= 2 * wind * pi_hi");
        zf_i128 margin = zf_i128_sub_checked(sum_lb, rhs);
        if (margin < g_min_cycle_margin) g_min_cycle_margin = margin;
        g_cycle_leaves++;
        return box_hypervol(lo, hi, ci->n_in);
    }

    ZF_DIE("Unknown leaf kind");
    return u256_zero();
}

int main(int argc, char **argv) {
    const char *cert_path = (argc > 1) ? argv[1] : "certs/c15_proof.cert";
    FILE *fp = fopen(cert_path, "r");
    ZF_ASSERT(fp != NULL, "Failed to open certificate file");

    char magic[32];
    long long qr, d15_hi, c316, c14, cone, alo, ahi, n5, n6, n7;
    ZF_ASSERT(fscanf(fp, "%31s %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld",
                     magic, &qr, &d15_hi, &c316, &c14, &cone, &alo, &ahi, &n5, &n6, &n7) == 11,
              "Malformed certificate header");
    ZF_ASSERT(strcmp(magic, "C15_CERT_V1") == 0, "Bad certificate magic");

    C15Ctx ctx;
    ctx_init(&ctx, (int64_t)qr, (int64_t)d15_hi, (int64_t)c316, (int64_t)c14,
             (int64_t)cone, (int64_t)alo, (int64_t)ahi);

    verify_analytic_lemmas(&ctx);

    CompSet cs5, cs6, cs7;
    cs_init(&cs5, 10, 5, 0);
    cs_init(&cs6, 9, 6, 0);
    cs_init(&cs7, 8, 7, 1);
    ZF_ASSERT(n5 == cs5.count && n6 == cs6.count && n7 == cs7.count,
              "Header composition counts do not match exhaustive enumeration");

    long long total_cases = n5 + n6 + n7;
    for (long long idx = 0; idx < total_cases; ++idx) {
        char ctok[16];
        int n_in = 0, n_out = 0;
        ZF_ASSERT(fscanf(fp, "%15s %d %d", ctok, &n_in, &n_out) == 3, "Malformed CASE line");
        ZF_ASSERT(strcmp(ctok, "CASE") == 0, "Expected CASE token");
        ZF_ASSERT(n_in + n_out == 15 && (n_in == 5 || n_in == 6 || n_in == 7), "Invalid (n_in, n_out)");
        int c[8];
        int sum_c = 0;
        for (int k = 0; k < n_in; ++k) {
            ZF_ASSERT(fscanf(fp, "%d", &c[k]) == 1, "Malformed composition entry");
            ZF_ASSERT(c[k] >= 0, "Negative composition entry");
            sum_c += c[k];
        }
        ZF_ASSERT(sum_c == n_out, "Composition does not sum to n_out");

        int64_t lo[8], hi[8];
        int is_22222 = 0;
        if (n_in == 5) {
            cs_mark(&cs5, c);
            is_22222 = (c[0]==2 && c[1]==2 && c[2]==2 && c[3]==2 && c[4]==2);
            for (int k = 0; k < 5; ++k) { lo[k] = ctx.cut_3_16; hi[k] = ctx.d15_hi_g; }
        } else if (n_in == 6) {
            cs_mark(&cs6, c);
            for (int k = 0; k < 6; ++k) { lo[k] = ctx.cut_3_16; hi[k] = ctx.d15_hi_g; }
        } else {
            cs_mark(&cs7, c);
            lo[0] = ctx.cut_1_4; hi[0] = ctx.cut_one;
            for (int k = 1; k < 7; ++k) { lo[k] = ctx.cut_one; hi[k] = ctx.d15_hi_g; }
        }

        CompInfo ci = make_comp(c, n_in, n_out);
        zf_u256 expected_vol = box_hypervol(lo, hi, n_in);
        zf_u256 covered_vol = verify_tree_node(fp, &ctx, &ci, lo, hi, is_22222);
        zf_domain_check_u256(covered_vol, expected_vol, "composition tree hypervolume");
    }

    /* Assert exact EOF (no trailing garbage) */
    char extra[8];
    ZF_ASSERT(fscanf(fp, "%7s", extra) != 1, "Trailing data after last CASE");
    fclose(fp);

    cs_assert_all_seen(&cs5, "(5, 10)");
    cs_assert_all_seen(&cs6, "(6, 9)");
    cs_assert_all_seen(&cs7, "(7, 8)");

    char mbuf[128];
    format_q60_floor((zf_u128)g_min_cycle_margin << 4U, mbuf, sizeof(mbuf));
    printf("ZERO-FLOAT C99 VERIFICATION SUCCEEDED!\n");
    printf("  Compositions verified: (5,10)=%d, (6,9)=%d, (7,8)=%d (total=%lld)\n",
           cs5.count, cs6.count, cs7.count, total_cases);
    printf("  Total leaves: %llu (cycle=%llu, pair=%llu, sym=%llu, analytic=%llu)\n",
           (unsigned long long)g_total_leaves,
           (unsigned long long)g_cycle_leaves,
           (unsigned long long)g_pair_leaves,
           (unsigned long long)g_sym_leaves,
           (unsigned long long)g_analytic_leaves);
    printf("  Minimum cycle margin across ALL leaves (floored): >= %s rad\n", mbuf);
    return 0;
}
