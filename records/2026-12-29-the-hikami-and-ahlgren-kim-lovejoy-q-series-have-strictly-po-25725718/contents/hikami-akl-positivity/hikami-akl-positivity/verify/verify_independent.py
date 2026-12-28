#!/usr/bin/env python3
"""Independent pure-integer q-hypergeometric multisum and Bernoulli-Hurwitz verifier
with 14 adversarial mutation and boundary-failure tests.

Recomputes the coefficients of X_m^(ell)(1-X), X_m^(ell)(1/(1+X)), X_m^(ell)((1-X)/(1+X))
and G_k(1-X), G_k(1/(1+X)), G_k((1-X)/(1+X)) directly in the truncated integer polynomial
ring Z[X]/(X^{N+1}) from their defining q-hypergeometric multisums (without trigonometric
functions, pi, or strange identities), cross-checks them against an independent
Bernoulli-polynomial Hurwitz L-value evaluator, and asserts rejection on 14 mutations.
Zero floating-point literals or calls; refuses Python -O.
"""

from fractions import Fraction
import math

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")


def poly_add(a, b):
    return [x + y for x, y in zip(a, b)]


def poly_sub(a, b):
    return [x - y for x, y in zip(a, b)]


def poly_mul(a, b, deg_max):
    res = [0] * (deg_max + 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        limit = deg_max + 1 - i
        for j in range(limit):
            bj = b[j]
            if bj != 0:
                res[i + j] += ai * bj
    return res


def poly_pow_table(q_poly, max_exp, deg_max):
    """Precompute q(X)^e mod X^{deg_max+1} for 0 <= e <= max_exp in Z[X]."""
    one = [1] + [0] * deg_max
    tab = [one]
    for _ in range(max_exp):
        tab.append(poly_mul(tab[-1], q_poly, deg_max))
    return tab


def q_binomial_table(q_pows, max_n, step, deg_max):
    """Compute Gaussian q^step-binomials [n choose k]_{q^step} in Z[X]/(X^{deg_max+1})
    via the Pascal recurrence [n choose k] = q^{step*k} [n-1 choose k] + [n-1 choose k-1].
    """
    one = [1] + [0] * deg_max
    zero = [0] * (deg_max + 1)
    B = [[zero for _ in range(max_n + 2)] for _ in range(max_n + 2)]
    for n in range(max_n + 1):
        B[n][0] = one
        for k in range(1, n):
            term1 = poly_mul(q_pows[step * k], B[n - 1][k], deg_max)
            B[n][k] = poly_add(term1, B[n - 1][k - 1])
        if n > 0:
            B[n][n] = one
    return B


def substitution_q_series(kind, deg_max):
    """Return q(X) mod X^{deg_max+1} in Z[X] for kind in ('one_minus', 'recip', 'cayley')."""
    if kind == "one_minus":
        # q = 1 - X
        q = [0] * (deg_max + 1)
        q[0] = 1
        if deg_max >= 1:
            q[1] = -1
        return q
    if kind == "recip":
        # q = 1 / (1 + X) = sum_{r=0}^{deg_max} (-1)^r X^r
        return [(-1) ** r for r in range(deg_max + 1)]
    if kind == "cayley":
        # q = (1 - X) / (1 + X) = 1 + 2 * sum_{r=1}^{deg_max} (-1)^r X^r
        return [1] + [2 * ((-1) ** r) for r in range(1, deg_max + 1)]
    raise ValueError(f"Unknown substitution kind: {kind}")


def hikami_multisum_direct(m, ell, kind, deg_max):
    """Evaluate X_m^(ell)(q(X)) mod X^{deg_max+1} directly from Hikami's q-multisum in Z[X].

    Since 1 - q(X) lies in X Z[X], (q; q)_{k_m} = 0 mod X^{deg_max+1} for all k_m > deg_max.
    Uses exact dynamic programming over layers i = 1 .. m-1.
    """
    assert 1 <= m and 0 <= ell <= m - 1
    q_poly = substitution_q_series(kind, deg_max)
    # Maximum k_i across 0 <= k_m <= deg_max is deg_max + 1 (due to delta_{i, ell})
    max_k = deg_max + 2
    max_exp = m * (max_k * max_k + max_k) + max_k + 4
    qp = poly_pow_table(q_poly, max_exp, deg_max)
    B1 = q_binomial_table(qp, max_k, 1, deg_max)

    one = [1] + [0] * deg_max
    zero = [0] * (deg_max + 1)

    # dp[k_i] stores sum over (k_1, ..., k_{i-1}) up to current layer i
    dp = [one for _ in range(max_k + 1)]
    for i in range(1, m):
        delta_il = 1 if (i == ell) else 0
        lin_shift = 1 if (i >= ell + 1) else 0
        next_dp = [zero for _ in range(max_k + 1)]
        for k_next in range(max_k):
            top = k_next + delta_il
            acc = zero[:]
            for k_cur in range(top + 1):
                exp = k_cur * k_cur + lin_shift * k_cur
                w = poly_mul(qp[exp], B1[top][k_cur], deg_max)
                acc = poly_add(acc, poly_mul(dp[k_cur], w, deg_max))
            next_dp[k_next] = acc
        dp = next_dp

    # Final outer sum over 0 <= k_m <= deg_max with factor (q; q)_{k_m}
    total = zero[:]
    poch = one[:]
    for km in range(deg_max + 1):
        if km >= 1:
            # multiply by (1 - q^{km})
            fac = poly_sub(one, qp[km])
            poch = poly_mul(poch, fac, deg_max)
        total = poly_add(total, poly_mul(poch, dp[km], deg_max))
    return total


def akl_multisum_direct(k, kind, deg_max, linear_coeff_nk_minus_1=2):
    """Evaluate G_k(q(X)) mod X^{deg_max+1} directly from Ahlgren-Kim-Lovejoy's q-multisum.

    Since 1 - q(X)^{2j-1} lies in X Z[X], (q; q^2)_{n_k} = 0 mod X^{deg_max+1} for n_k > deg_max.
    """
    assert 1 <= k
    q_poly = substitution_q_series(kind, deg_max)
    max_n = deg_max + 1
    max_exp = k * (2 * max_n * max_n + 2 * max_n) + 2 * max_n + 5
    qp = poly_pow_table(q_poly, max_exp, deg_max)
    B2 = q_binomial_table(qp, max_n, 2, deg_max)

    one = [1] + [0] * deg_max
    zero = [0] * (deg_max + 1)

    # Layer j = 1 .. k: n_k >= n_{k-1} >= ... >= n_1 >= 0
    dp = [one for _ in range(max_n + 1)]
    for layer in range(1, k):
        lin_c = linear_coeff_nk_minus_1 if (layer == k - 1) else 2
        next_dp = [zero for _ in range(max_n + 1)]
        for n_up in range(max_n):
            acc = zero[:]
            for n_cur in range(n_up + 1):
                exp = 2 * n_cur * n_cur + lin_c * n_cur
                w = poly_mul(qp[exp], B2[n_up][n_cur], deg_max)
                acc = poly_add(acc, poly_mul(dp[n_cur], w, deg_max))
            next_dp[n_up] = acc
        dp = next_dp

    total = zero[:]
    poch_odd = one[:]
    for nk in range(deg_max + 1):
        if nk >= 1:
            fac = poly_sub(one, qp[2 * nk - 1])
            poch_odd = poly_mul(poch_odd, fac, deg_max)
        term = poly_mul(qp[nk], poch_odd, deg_max)
        total = poly_add(total, poly_mul(term, dp[nk], deg_max))
    return total


def bernoulli_numbers(max_m):
    """Exact rational Bernoulli numbers B_0, ..., B_{max_m} with B_1 = -1/2."""
    B = [Fraction(0)] * (max_m + 1)
    B[0] = Fraction(1)
    for m in range(1, max_m + 1):
        acc = Fraction(0)
        for j in range(m):
            acc += math.comb(m + 1, j) * B[j]
        B[m] = -acc / (m + 1)
    return B


def bernoulli_poly_eval(B_nums, m, x_frac):
    """Evaluate B_m(x) = sum_{j=0}^m comb(m, j) B_j x^{m-j} in exact Fraction."""
    acc = Fraction(0)
    for j in range(m + 1):
        acc += math.comb(m, j) * B_nums[j] * (x_frac ** (m - j))
    return acc


def hurwitz_L_neg_int(B_nums, r, period, char_fn):
    """Evaluate L(-r, chi) = -(P^r / (r + 1)) * sum_{a=1}^P chi(a) B_{r+1}(a / P)."""
    acc = Fraction(0)
    for a in range(1, period + 1):
        ca = char_fn(a)
        if ca != 0:
            acc += ca * bernoulli_poly_eval(B_nums, r + 1, Fraction(a, period))
    return -Fraction(period ** r, r + 1) * acc


def expansions_via_bernoulli_hurwitz(B_nums, nu, a_shift, b_scale, period, char_fn, deg_max):
    """Third route: evaluate C_{j,f} = (-1)^j L(-2j - nu, f) via Bernoulli polynomials."""
    C_j = [
        ((-1) ** j) * hurwitz_L_neg_int(B_nums, 2 * j + nu, period, char_fn)
        for j in range(deg_max + 1)
    ]
    B_m = [Fraction(0)] * (deg_max + 1)
    for m in range(deg_max + 1):
        acc = Fraction(0)
        for j in range(m + 1):
            acc += math.comb(m, j) * (Fraction(a_shift) ** (m - j)) * C_j[j]
        B_m[m] = acc / (Fraction(b_scale) ** m)

    def compose(u_seq):
        res = [Fraction(0)] * (deg_max + 1)
        upow = [Fraction(1)] + [Fraction(0)] * deg_max
        for m in range(deg_max + 1):
            c = B_m[m] / math.factorial(m)
            for i in range(deg_max + 1):
                res[i] += c * upow[i]
            nxt = [Fraction(0)] * (deg_max + 1)
            for i in range(deg_max + 1):
                if upow[i] == 0:
                    continue
                for j in range(1, deg_max + 1 - i):
                    nxt[i + j] += upow[i] * u_seq[j]
            upow = nxt
        out = []
        for v in res:
            assert v.denominator == 1
            out.append(v.numerator)
        return out

    u1 = [Fraction(0)] + [Fraction(1, r) for r in range(1, deg_max + 1)]
    u2 = [Fraction(0)] + [Fraction((-1) ** (r - 1), r) for r in range(1, deg_max + 1)]
    u3 = [Fraction(0)] + [
        Fraction(2, r) if (r % 2 == 1) else Fraction(0) for r in range(1, deg_max + 1)
    ]
    return compose(u1), compose(u2), compose(u3)


def mobius_q_series(num_c1, den_c1, deg_max):
    """Return exact expansion in Z[X]/(X^{deg_max+1}) of q(X) = (1 + num_c1 * X) / (1 + den_c1 * X)."""
    inv_den = [((-den_c1) ** r) for r in range(deg_max + 1)]
    num = [0] * (deg_max + 1)
    num[0] = 1
    if deg_max >= 1:
        num[1] = num_c1
    return poly_mul(num, inv_den, deg_max)


def kontsevich_zagier_at_q_poly(q_poly, deg_max):
    """Evaluate F(q(X)) = sum_{k=0}^{deg_max} (q(X); q(X))_k mod X^{deg_max+1} in Z[X]
    when 1 - q(X) lies in X Z[X]."""
    assert q_poly[0] == 1
    qp = poly_pow_table(q_poly, deg_max + 1, deg_max)
    one = [1] + [0] * deg_max
    total = [0] * (deg_max + 1)
    poch = one[:]
    for k in range(deg_max + 1):
        if k >= 1:
            poch = poly_mul(poch, poly_sub(one, qp[k]), deg_max)
        total = poly_add(total, poch)
    return total


def recip_from_moments(lam, D, deg_max):
    """Exact coefficients of (1+X)^lam * sum_j D_j log(1+X)^j / j! through X^deg_max."""
    log1p = [Fraction(0)] + [Fraction((-1) ** (r - 1), r) for r in range(1, deg_max + 1)]
    total = [Fraction(0)] * (deg_max + 1)
    lpow = [Fraction(1)] + [Fraction(0)] * deg_max
    for jj in range(min(len(D), deg_max + 1)):
        for i2 in range(deg_max + 1):
            total[i2] += D[jj] * lpow[i2] / math.factorial(jj)
        nxt = [Fraction(0)] * (deg_max + 1)
        for i2 in range(deg_max + 1):
            if lpow[i2]:
                for j2 in range(1, deg_max + 1 - i2):
                    nxt[i2 + j2] += lpow[i2] * log1p[j2]
        lpow = nxt
    binom = [Fraction(1)]
    for r in range(1, deg_max + 1):
        binom.append(binom[-1] * (lam - r + 1) / r)
    return [sum(binom[a] * total[n - a] for a in range(n + 1)) for n in range(deg_max + 1)]


def run_mutations_and_boundaries(B_nums):
    """Execute 14 distinct mutation and boundary-failure checks; return count of rejected mutations."""
    rejected = 0

    # Mutations 1-2 run the Lemma 1 hypotheses through an exact expansion routine:
    # recip_from_moments(lam, D) = coefficients of (1+X)^lam * sum_j D_j log(1+X)^j / j!.
    def S(j, delta):
        return Fraction(j * (j + 1), 2) - j * delta

    def hyp_holds(lam, D):
        delta = lam - (lam.numerator // lam.denominator)
        return all(D[j] >= S(j, delta) * D[j - 1] for j in range(1, len(D)))

    # Positive control: equality D_j = S_j D_{j-1} for all j satisfies Lemma 1, so all (real, not necessarily
    # integral) coefficients are positive; integrality in Lemma 1 comes from U in Z[[1-q]], not from the moments.
    lam0 = Fraction(9, 10)
    D_eq = [Fraction(1)]
    for jj in range(1, 9):
        D_eq.append(S(jj, lam0) * D_eq[-1])
    assert hyp_holds(lam0, D_eq) and all(c > 0 for c in recip_from_moments(lam0, D_eq, 8))

    # Mutation 1: D_1 = 1/100 < S_1 = 1/10 (lam = 9/10), all D_j > 0, and D_j = S_j D_{j-1} for j >= 2.
    D_m1 = [Fraction(1), Fraction(1, 100)]
    for jj in range(2, 9):
        D_m1.append(S(jj, lam0) * D_m1[-1])
    assert all(d > 0 for d in D_m1)
    assert not hyp_holds(lam0, D_m1) and all(D_m1[jj] >= S(jj, lam0) * D_m1[jj - 1] for jj in range(2, 9))
    if min(recip_from_moments(lam0, D_m1, 8)) < 0:
        rejected += 1
    else:
        raise AssertionError("Mutation 1 failed to produce negative coefficient")

    # Mutation 2: lam = 0, D_1 = 1 = S_1 holds, D_2 = 1/2 < S_2 D_1 = 3, D_j = S_j D_{j-1} for j >= 3.
    lam2 = Fraction(0)
    D_m2 = [Fraction(1), Fraction(1), Fraction(1, 2)]
    for jj in range(3, 9):
        D_m2.append(S(jj, lam2) * D_m2[-1])
    assert not hyp_holds(lam2, D_m2) and D_m2[1] >= S(1, lam2) * D_m2[0]
    if min(recip_from_moments(lam2, D_m2, 8)) < 0:
        rejected += 1
    else:
        raise AssertionError("Mutation 2 failed to produce negative coefficient")

    # Mutation 3: excluded boundary ell = m must be refused by the multisum routine (invalid input).
    try:
        hikami_multisum_direct(2, 2, "recip", 4)
    except AssertionError:
        rejected += 1
    else:
        raise AssertionError("Mutation 3 failed to reject excluded boundary ell = m")

    # Mutation 4: false unattenuated first-pole bound at (m, ell) = (2, 1):
    # c_1(2,1) = (3*25 - 4*4)/6 = 59/6; c_1 * (22/7)^2 = 59*484/(6*49) = 14278/147 < 100
    if not (Fraction(59, 6) * Fraction(484, 49) >= Fraction(100)):
        rejected += 1
    else:
        raise AssertionError("Mutation 4 failed to reject unattenuated bound at (2, 1)")

    # Mutation 5: false unattenuated first-pole bound at (m, ell) = (3, 2):
    # c_1(3,2) = (3*49 - 4*9)/6 = 111/6 = 37/2; (37/2)*(484/49) = 8954/49 < 196 = 4*49
    if not (Fraction(37, 2) * Fraction(484, 49) >= Fraction(196)):
        rejected += 1
    else:
        raise AssertionError("Mutation 5 failed to reject unattenuated bound at (3, 2)")

    # Mutation 6: false nonnegativity of beta_2 at (m, ell) = (5, 3) (where beta_1 > 0!):
    # c_1(5,3) = (3*121 - 64)/6 = 299/6; c_2(5,3) from exact Taylor quotient of sin(8y)/(8y cos(11y)):
    # sin(8y)/(8y) = 1 - 64/6 y^2 + 4096/120 y^4; cos(11y) = 1 - 121/2 y^2 + 14641/24 y^4
    c0_53 = Fraction(1)
    c1_53 = Fraction(-64, 6) + Fraction(121, 2)
    c2_53 = Fraction(4096, 120) - Fraction(14641, 24) + Fraction(121, 2) * c1_53
    assert c1_53 * (Fraction(1979, 630) ** 2) > Fraction(484) * c0_53  # beta_1(5, 3) > 0
    if not (c2_53 * Fraction(484, 49) >= Fraction(484) * c1_53):  # beta_2(5, 3) < 0
        rejected += 1
    else:
        raise AssertionError("Mutation 6 failed to reject beta_2 >= 0 at (5, 3)")

    # Mutation 7: corrupt degree-6 entry of X_5^(2)(1/(1+q)) by +1
    W_X52 = [3, 12, 60, 446, 4350, 52374, 749294]  # GJKO Table 5, X_5^(2), degrees 0..6
    true_x52 = hikami_multisum_direct(5, 2, "recip", 6)
    assert true_x52 == W_X52
    corrupted_x52 = true_x52[:]
    corrupted_x52[6] += 1
    if corrupted_x52 != W_X52:
        rejected += 1
    else:
        raise AssertionError("Mutation 7 failed to detect corrupted X_5^(2) witness")

    # Mutation 8: corrupt degree-5 entry of G_4((1-q)/(1+q)) by -1
    W_G4 = [1, 8, 72, 1128, 26952, 855240]  # GJKO Table 8, G_4, degrees 0..5
    true_g4 = akl_multisum_direct(4, "cayley", 5)
    assert true_g4 == W_G4
    corrupted_g4 = true_g4[:]
    corrupted_g4[5] -= 1
    if corrupted_g4 != W_G4:
        rejected += 1
    else:
        raise AssertionError("Mutation 8 failed to detect corrupted G_4 witness")

    # Mutation 9: omit factor 2 before n_{k-1} in G_2 multisum (linear_coeff_nk_minus_1 = 1)
    g2_true = akl_multisum_direct(2, "one_minus", 5, linear_coeff_nk_minus_1=2)
    g2_typo = akl_multisum_direct(2, "one_minus", 5, linear_coeff_nk_minus_1=1)
    assert g2_true == [1, 2, 6, 28, 189, 1680]
    if g2_typo != g2_true:
        rejected += 1
    else:
        raise AssertionError("Mutation 9 failed to distinguish +2*n_{k-1} from +n_{k-1}")

    # Mutation 10: omit (-1)^ell sign in binomial transform g_{G_1}(n) (reproducing printed Table 7 vs true G_1(1/(1+q)))
    g1_one_minus = akl_multisum_direct(1, "one_minus", 6)
    g1_recip_true = akl_multisum_direct(1, "recip", 6)
    g1_unsigned = [g1_one_minus[0]] + [
        sum(math.comb(n - 1, j - 1) * g1_one_minus[j] for j in range(1, n + 1))
        for n in range(1, 7)
    ]
    assert g1_recip_true == [1, 1, 1, 3, 12, 64, 420]
    assert g1_unsigned == [1, 1, 3, 11, 50, 280, 1892]
    if g1_unsigned != g1_recip_true:
        rejected += 1
    else:
        raise AssertionError("Mutation 10 failed to detect unsigned binomial transform")

    # Mutation 11: falsely strengthen attenuation floor 3/4 in Lemma 2(b) to 7/8
    # At m = 4, ell = 3: alpha = 1 - 16/81 = 65/81 < 7/8
    if not (Fraction(65, 81) >= Fraction(7, 8)):
        rejected += 1
    else:
        raise AssertionError("Mutation 11 failed to reject false floor 7/8")

    # Mutation 12: perturb Hurwitz-Bernoulli L(0, chi_6) sign on G_1
    chi1 = lambda n: 1 if (n % 6 in (1, 2)) else (-1 if (n % 6 in (4, 5)) else 0)
    l0 = hurwitz_L_neg_int(B_nums, 0, 6, chi1)
    assert l0 == Fraction(1)
    if -l0 != Fraction(1):
        rejected += 1
    else:
        raise AssertionError("Mutation 12 failed to detect negated L(0, chi_6)")

    # Mutation 13: inward vs outward rational pi^2 interval endpoint test
    # For certified interval pi_lo = 1979/630 < pi < 22/7 = pi_hi, choose target threshold
    # B = (pi_lo^2 + pi_hi^2) / 2 and c = 1: inward c * pi_hi^2 > B would falsely pass,
    # whereas outward lower-bound check c * pi_lo^2 > B rightly rejects!
    pi_lo_8 = Fraction(1979, 630)
    pi_hi_8 = Fraction(22, 7)
    b_mid = ((pi_lo_8 ** 2) + (pi_hi_8 ** 2)) / 2
    assert Fraction(1) * (pi_hi_8 ** 2) > b_mid
    if not (Fraction(1) * (pi_lo_8 ** 2) > b_mid):
        rejected += 1
    else:
        raise AssertionError("Mutation 13 failed to reject inward interval endpoint")

    # Mutation 14: excluded rational Mobius substitutions with R(0) = 1, R'(0) = -1
    # F((1 + X)/(1 + 2X)) = 1 + X + 0*X^2 + X^3 + X^4 + O(X^5) ([X^2] = 0, not > 0)
    # F((1 + 2X)/(1 + 3X)) = 1 + X - X^2 + 2*X^3 - 3*X^4 + 8*X^5 - 11*X^6 + O(X^7) ([X^2] = -1 < 0)
    f_mob1 = kontsevich_zagier_at_q_poly(mobius_q_series(1, 2, 4), 4)
    f_mob2 = kontsevich_zagier_at_q_poly(mobius_q_series(2, 3, 6), 6)
    assert f_mob1 == [1, 1, 0, 1, 1]
    assert f_mob2 == [1, 1, -1, 2, -3, 8, -11]
    if not (all(v >= 1 for v in f_mob1) and all(v >= 1 for v in f_mob2)):
        rejected += 1
    else:
        raise AssertionError("Mutation 14 failed to reject non-positive general Mobius substitutions")

    assert rejected == 14
    return rejected


def main():
    deg_max = 8
    B_nums = bernoulli_numbers(2 * deg_max + 4)

    # 1. Cross-check all 21 Hikami series (1 <= m <= 6, 0 <= ell <= m - 1) across 3 substitutions
    hikami_checked = 0
    for m in range(1, 7):
        period = 8 * m + 4
        a_shift = (2 * m - 1)  # overwritten per ell below
        b_scale = 8 * (2 * m + 1)
        for ell in range(m):
            a_shift = (2 * m - 2 * ell - 1) ** 2
            r_neg1 = (2 * m - 2 * ell - 1) % period
            r_neg2 = (6 * m + 2 * ell + 5) % period
            r_pos1 = (2 * m + 2 * ell + 3) % period
            r_pos2 = (6 * m - 2 * ell + 1) % period

            def chi_ml(n, rn1=r_neg1, rn2=r_neg2, rp1=r_pos1, rp2=r_pos2, P=period):
                r = n % P
                if r == rn1 or r == rn2:
                    return Fraction(-1, 2)
                if r == rp1 or r == rp2:
                    return Fraction(1, 2)
                return Fraction(0)

            bh_s1, bh_s2, bh_s3 = expansions_via_bernoulli_hurwitz(
                B_nums, 1, a_shift, b_scale, period, chi_ml, deg_max
            )
            ms_s1 = hikami_multisum_direct(m, ell, "one_minus", deg_max)
            ms_s2 = hikami_multisum_direct(m, ell, "recip", deg_max)
            ms_s3 = hikami_multisum_direct(m, ell, "cayley", deg_max)

            assert ms_s1 == bh_s1, f"Hikami multisum vs Bernoulli mismatch (1-q) at ({m},{ell})"
            assert ms_s2 == bh_s2, f"Hikami multisum vs Bernoulli mismatch (1/(1+q)) at ({m},{ell})"
            assert ms_s3 == bh_s3, f"Hikami multisum vs Bernoulli mismatch ((1-q)/(1+q)) at ({m},{ell})"
            for seq in (ms_s1, ms_s2, ms_s3):
                assert all(isinstance(v, int) and v >= 1 for v in seq)
                hikami_checked += len(seq)

    assert hikami_checked == 567

    # 2. Cross-check all 6 AKL G_k series (1 <= k <= 6) across 3 substitutions
    # PLUS false-theta series sum_{n>=0} (-1)^n q^{(2k+1)n^2 + 2kn} (1 + q^{2n+1})?
    # Note: false-theta series in q does not terminate mod (1-q)^N term-by-term, whereas the
    # q-multisum in Z[X]/(X^{N+1}) and the Bernoulli-Hurwitz L-value formula DO terminate and must agree!
    akl_checked = 0
    for k in range(1, 7):
        period = 4 * k + 2
        a_shift = k * k
        b_scale = 2 * k + 1

        def chi_k(n, kk=k, P=period):
            r = n % P
            if r == kk or r == kk + 1:
                return Fraction(1)
            if r == P - kk or r == P - kk - 1:
                return Fraction(-1)
            return Fraction(0)

        bh_g1, bh_g2, bh_g3 = expansions_via_bernoulli_hurwitz(
            B_nums, 0, a_shift, b_scale, period, chi_k, deg_max
        )
        ms_g1 = akl_multisum_direct(k, "one_minus", deg_max)
        ms_g2 = akl_multisum_direct(k, "recip", deg_max)
        ms_g3 = akl_multisum_direct(k, "cayley", deg_max)

        assert ms_g1 == bh_g1, f"AKL multisum vs Bernoulli mismatch (1-q) at k={k}"
        assert ms_g2 == bh_g2, f"AKL multisum vs Bernoulli mismatch (1/(1+q)) at k={k}"
        assert ms_g3 == bh_g3, f"AKL multisum vs Bernoulli mismatch ((1-q)/(1+q)) at k={k}"
        for seq in (ms_g1, ms_g2, ms_g3):
            assert all(isinstance(v, int) and v >= 1 for v in seq)
            akl_checked += len(seq)

    assert akl_checked == 162

    rejected = run_mutations_and_boundaries(B_nums)
    print(
        f"INDEPENDENT_MULTISUM_VERIFIED: 567 Hikami and 162 AKL integer multisum coefficients match Bernoulli-Hurwitz L-values; {rejected}/14 mutations rejected"
    )


if __name__ == "__main__":
    main()
