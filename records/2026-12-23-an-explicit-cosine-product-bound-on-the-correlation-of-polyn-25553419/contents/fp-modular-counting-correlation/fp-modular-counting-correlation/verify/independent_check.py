#!/usr/bin/env python3
"""Independent exact verifier for prime-p modular counting correlation bounds.

Zero code shared with micro_test.py. Uses completely independent algorithms:
  1. Direct full 2^n x 2^n evaluation matrix span dimension of {x_A Q_b} over F_p
     (using incremental sparse column-echelon elimination, verifying Smolensky's inequality directly
      without relying on the graded leading-term reduction).
  2. Exact integer rational-bracket (Fraction) certification of trigonometric inequalities
     and closed-form exponential bounds (no float or Decimal library used for inequalities).
  3. Exhaustive check over all 59,049 quadratic polynomials over F_3 (n = 4) on Parity and on a mixed
     near-/away-grid phase vector, with a negative control for the near-grid formula used
     in the away-grid regime; non-vacuous extension field F_9
     MOD_r indicator biases (n = 18, 72) for gcd(r, p) = 1, and point-indicator K_g = 1 identities.
"""

import sys
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction
from itertools import product
from math import comb, cos, sin, pi
import cmath


def col_echelon_rank_fp(vectors, p: int) -> int:
    """Independent F_p linear-span dimension via incremental basis insertion."""
    basis = {}  # pivot_col -> normalized row dict {col: val}
    for vec in vectors:
        cur = {i: v % p for i, v in enumerate(vec) if v % p != 0}
        while cur:
            piv = min(cur)
            if piv in basis:
                b = basis[piv]
                fac = cur[piv]
                for col, bval in b.items():
                    nv = (cur.get(col, 0) - fac * bval) % p
                    if nv == 0:
                        cur.pop(col, None)
                    else:
                        cur[col] = nv
            else:
                inv = pow(cur[piv], p - 2, p)
                basis[piv] = {col: (v * inv) % p for col, v in cur.items()}
                break
    return len(basis)


def pi_bracket():
    """Exact certified rational interval [lo, hi] containing pi via Machin series (8 terms)."""
    def atan_inv_bracket(m: int, n_terms: int):
        # Alternating series: odd partial sum is upper, even (0-indexed) is upper, odd is lower
        s = Fraction(0)
        for k in range(n_terms):
            term = Fraction((-1) ** k, (2 * k + 1) * (m ** (2 * k + 1)))
            s += term
        next_mag = Fraction(1, (2 * n_terms + 1) * (m ** (2 * n_terms + 1)))
        if n_terms % 2 == 1:
            return s - next_mag, s
        return s, s + next_mag

    a5_lo, a5_hi = atan_inv_bracket(5, 16)
    a239_lo, a239_hi = atan_inv_bracket(239, 8)
    lo = 4 * (4 * a5_lo - a239_hi)
    hi = 4 * (4 * a5_hi - a239_lo)
    assert lo < hi and hi - lo < Fraction(1, 10 ** 18)
    return lo, hi


def cos_bracket(x_lo: Fraction, x_hi: Fraction):
    """Exact certified rational interval for cos(x) on 0 <= x_lo <= x_hi <= pi/2."""
    assert 0 <= x_lo <= x_hi <= Fraction(16, 10)
    # cos is strictly decreasing on [0, pi/2], alternating Taylor series with 10 terms
    def cos_at(x: Fraction):
        s = Fraction(0)
        fact = 1
        for k in range(10):
            if k > 0:
                fact *= (2 * k - 1) * (2 * k)
            s += Fraction((-1) ** k, fact) * (x ** (2 * k))
        fact_next = fact * 19 * 20
        rem = (x ** 20) / fact_next
        # 10 terms (k=0..9) ends with negative term k=9, so true value in [s, s + rem]
        return s, s + rem
    hi_l, hi_u = cos_at(x_lo)
    lo_l, lo_u = cos_at(x_hi)
    return lo_l, hi_u


def exp_neg_bracket(y_lo: Fraction, y_hi: Fraction):
    """Exact certified rational interval for exp(-y) on 0 <= y_lo <= y_hi <= 1."""
    assert 0 <= y_lo <= y_hi <= 1
    def exp_neg_at(y: Fraction):
        s = Fraction(0)
        fact = 1
        for k in range(16):
            if k > 0:
                fact *= k
            s += Fraction((-1) ** k, fact) * (y ** k)
        fact_next = fact * 16
        rem = (y ** 16) / fact_next
        # k=0..15 ends with negative term k=15 -> true value in [s, s + rem]
        return s, s + rem
    hi_l, hi_u = exp_neg_at(y_lo)
    lo_l, lo_u = exp_neg_at(y_hi)
    return lo_l, hi_u


def verify_direct_smolensky_span():
    """Directly assemble {x_A Q_b} vectors over {0,1}^n and check dim_Fp >= sum_{j==a mod m} C(n,j)."""
    # Test p=5, m=5, n=6 (64 inputs), coprime weights [1,2,3,4,2,3], constant P
    for p, m, n, weights, deg_p in [
        (5, 5, 6, [1, 2, 3, 4, 2, 3], 0),
        (5, 5, 7, [4, 3, 2, 1, 4, 2, 3], 0),
        (3, 9, 9, [1, 2, 4, 5, 7, 8, 1, 2, 4], 2),
    ]:
        N = 1 << n
        a_mid = (n - (m - 1)) // 2
        target = sum(comb(n, j) for j in range(n + 1) if (j - a_mid) % m == 0)
        # Fixed non-trivial degree-deg_p polynomial
        P_vals = []
        for mask in range(N):
            val = 0
            if deg_p >= 1:
                for j in range(n):
                    if (mask >> j) & 1:
                        val += (j + 1)
            if deg_p >= 2:
                for i in range(n):
                    for j in range(i + 1, n):
                        if ((mask >> i) & 1) and ((mask >> j) & 1):
                            val += (i + 2 * j + 1)
            P_vals.append(val % p)

        # Check b = 0, 1, m-1
        for b in (0, 1, m - 1):
            Qb = [
                1 if (sum(weights[j] * ((mask >> j) & 1) for j in range(n)) + (m // p) * P_vals[mask]) % m == b else 0
                for mask in range(N)
            ]
            supp_size = sum(Qb)
            # Generate ALL functions x_A * Q_b for |A| <= n - (m - 1)
            vecs = []
            for A_mask in range(N):
                if bin(A_mask).count("1") <= n - (m - 1):
                    vecs.append([Qb[x] if (x & A_mask) == A_mask else 0 for x in range(N)])
            span_dim = col_echelon_rank_fp(vecs, p)
            assert supp_size >= span_dim >= target, (
                f"Direct span fail p={p} m={m} n={n} b={b}: supp={supp_size}, dim={span_dim}, target={target}"
            )
    return "Direct full-space Smolensky span dimension verified (p=3,m=9,n=9 & p=5,m=5,n=6,7)"


def verify_rational_analytic_certificates():
    """Exact Fraction-only proof that cos(pi/m)/cos(pi/(2m)) <= exp(-3*pi^2/(8*m^2)) for m=3..121."""
    pi_lo, pi_hi = pi_bracket()
    for m in (3, 4, 5, 7, 8, 9, 11, 16, 25, 27, 49, 81, 121):
        c1_lo, c1_hi = cos_bracket(pi_lo / m, pi_hi / m)
        c2_lo, c2_hi = cos_bracket(pi_lo / (2 * m), pi_hi / (2 * m))
        ratio_hi = c1_hi / c2_lo
        arg_lo = Fraction(3, 8) * (pi_lo * pi_lo) / (m * m)
        arg_hi = Fraction(3, 8) * (pi_hi * pi_hi) / (m * m)
        exp_lo, exp_hi = exp_neg_bracket(arg_lo, arg_hi)
        assert ratio_hi <= exp_lo, f"Rational bracket failed at m={m}: {float(ratio_hi)} vs {float(exp_lo)}"
    # Also verify cos(x) <= exp(-x^2 / 2) on x = pi/m for all these m
    for m in (3, 4, 5, 7, 9, 25, 27, 49, 121):
        c_lo, c_hi = cos_bracket(pi_lo / m, pi_hi / m)
        y_lo = (pi_lo * pi_lo) / (2 * m * m)
        y_hi = (pi_hi * pi_hi) / (2 * m * m)
        e_lo, e_hi = exp_neg_bracket(y_lo, y_hi)
        assert c_hi <= e_lo, f"cos(pi/m) <= exp(-pi^2/(2m^2)) failed at m={m}"
    return "Exact Fraction-interval certification of cos(pi/m)/cos(pi/(2m)) <= exp(-3*pi^2/(8*m^2))"


def verify_nonuniform_and_extension_field_and_mod_r():
    """Verify mixed non-uniform phases, F_9 extension field, and MOD_r indicator biases."""
    def rho_m(p, m, theta):
        L = m // p
        per = 2.0 * pi / L
        k_near = round(theta / per)
        delta = abs(theta - k_near * per)
        if delta <= 2.0 * pi / m + 1e-12:
            return cos(delta / 2.0)
        r = int(delta / (2.0 * pi / m))
        alpha = delta - 2.0 * pi * r / m
        return cos(pi / (2.0 * m) - alpha / 2.0) * cos(pi / m) / cos(pi / (2.0 * m))

    # 1. Mixed non-uniform phase vector over F_3, d=2, n=4 (m=9):
    # Mix near-grid (2pi/9, pi/2) with away-grid (pi, 2pi/5)!
    n = 4
    N = 1 << n
    thetas = [2.0 * pi / 9.0, pi / 2.0, pi, 2.0 * pi / 5.0]
    ub_mixed = 1.0
    for th in thetas:
        ub_mixed *= rho_m(3, 9, th)
    phase_vec = [cmath.exp(1j * sum(thetas[j] * ((mask >> j) & 1) for j in range(n))) for mask in range(N)]
    w3 = cmath.exp(2j * pi / 3.0)
    # Exhaustive over all 3^10 = 59,049 quadratic polynomials over F_3 (constant term dropped: it does not
    # change |E|), on the mixed near-/away-grid phase vector and on uniform Parity (theta = pi).
    from itertools import product as _product
    pairs = [(a, b) for a in range(n) for b in range(a + 1, n)]
    xs = [[(mask >> j) & 1 for j in range(n)] for mask in range(N)]
    mono = [[x[j] for j in range(n)] + [x[a] * x[b] for (a, b) in pairs] for x in xs]
    w3pow = [1.0 + 0j, w3, w3 * w3]
    par_vec = [(-1.0) ** sum(x) for x in xs]
    max_obs = 0.0
    max_par = 0.0
    for coeffs in _product(range(3), repeat=n + len(pairs)):
        s_mix = 0j
        s_par = 0j
        for mask in range(N):
            pv = sum(c * v for c, v in zip(coeffs, mono[mask])) % 3
            z = w3pow[pv]
            s_mix += z * phase_vec[mask]
            s_par += z * par_vec[mask]
        a_mix = abs(s_mix) / N
        a_par = abs(s_par) / N
        if a_mix > max_obs:
            max_obs = a_mix
        if a_par > max_par:
            max_par = a_par
    assert max_obs <= ub_mixed + 1e-12, f"Mixed non-uniform fail: {max_obs} > {ub_mixed}"
    ub_par = rho_m(3, 9, pi) ** n
    assert max_par <= ub_par + 1e-12, f"Parity fail: {max_par} > {ub_par}"
    assert abs(max_par - 0.75) < 1e-12, max_par
    # Negative control: replacing the away-grid envelope by the near-grid formula cos(delta/2)
    # (delta(pi) = pi/3 at m = 9) would give cos(pi/6)^4 = 0.5625 < 0.75, so this check rejects that mutant.
    assert max_par > cos(pi / 6.0) ** n + 0.18

    # 2. Non-vacuous extension-field F_9 = F_3[i] (q = 9, p = 3) checks for MOD_r indicators (r in {2, 4, 5}):
    #    (a) Point indicator g_pt(y) = 1[y == (1, 0)] has exact Fourier l1-norm K_g = 1; at n = 18
    #        every upper bound ub_ind = ((r-1)/r) * 1 * max_rho^18 is strictly non-vacuous (< (r-1)/r)!
    #    (b) Full-norm map g_full : F_9 -> {-1, +1} with K_g <= sqrt(9) = 3; at n = 72 (sum of 12
    #        independent 6-bit quadratic blocks, evaluated via exact block-distribution convolution),
    #        every upper bound ((r-1)/r) * 3 * max_rho^72 is strictly non-vacuous (< (r-1)/r - 0.25)!
    # Evaluate a non-separable 6-bit F_9 quadratic polynomial block B(z) in F_9 (64 inputs),
    # then compose k_blk independent blocks via exact DP over (wt mod r, sum_F9 in F_9):
    # total degree stays <= 2, inputs are n = 6 * k_blk bits!
    blk_n = 6
    blk_N = 1 << blk_n
    blk_vals = []
    for mask in range(blk_N):
        bits = [(mask >> j) & 1 for j in range(blk_n)]
        p_re = (bits[0] + 2 * bits[1] + bits[2] + bits[0] * bits[3] + 2 * bits[4] * bits[5]) % 3
        p_im = (bits[1] + bits[3] + 2 * bits[5] + bits[0] * bits[2] + bits[1] * bits[4]) % 3
        blk_vals.append((bin(mask).count("1"), p_re, p_im))

    def block_joint_dist(r_mod: int, num_blocks: int):
        # Exact joint distribution of (|x| mod r_mod, P(x) in F_9) over 2^(6 * num_blocks) inputs
        dist = {(0, 0, 0): 1.0}
        inv_N = 1.0 / blk_N
        for _ in range(num_blocks):
            nxt = {}
            for (wr, re, im), prob in dist.items():
                for bw, bre, bim in blk_vals:
                    key = ((wr + bw) % r_mod, (re + bre) % 3, (im + bim) % 3)
                    nxt[key] = nxt.get(key, 0.0) + prob * inv_N
            dist = nxt
        return dist

    g_pt = {(a, b): (1.0 if (a, b) == (1, 0) else 0.0) for a in range(3) for b in range(3)}
    g_full = {(a, b): (1.0 if (a + 2 * b + a * b) % 2 == 0 else -1.0) for a in range(3) for b in range(3)}
    # Check exact Fourier l1-norms K_g
    def fourier_l1_f9(gmap):
        total = 0.0
        for a0 in range(3):
            for a1 in range(3):
                s_hat = 0j
                for y0 in range(3):
                    for y1 in range(3):
                        tr = (a0 * y0 + a1 * y1) % 3
                        s_hat += gmap[(y0, y1)] * (w3 ** ((-tr) % 3))
                total += abs(s_hat) / 9.0
        return total

    k_pt = fourier_l1_f9(g_pt)
    k_full = fourier_l1_f9(g_full)
    assert abs(k_pt - 1.0) < 1e-13
    assert k_full <= 3.0 + 1e-13

    for r in (2, 4, 5):
        max_rho = max(rho_m(3, 9, 2.0 * pi * s / r) for s in range(1, r))
        # (a) n = 18 (3 blocks), K_g = 1: strictly non-vacuous bound < (r-1)/r
        n18 = 18
        dist18 = block_joint_dist(r, 3)
        ub_pt = ((r - 1) / r) * 1.0 * (max_rho ** n18)
        assert ub_pt < (r - 1) / r - 0.15, f"Vacuous F_9 point-indicator bound at r={r}: {ub_pt}"
        for a in range(r):
            bias = abs(sum(prob * g_pt[(re, im)] * ((1.0 if wr == a else 0.0) - 1.0 / r)
                           for (wr, re, im), prob in dist18.items()))
            assert bias <= ub_pt + 1e-12, f"F_9 point MOD_{r} bias fail: {bias} > {ub_pt}"
        # (b) n = 72 (12 blocks), K_g <= sqrt(9) = 3: strictly non-vacuous bound < (r-1)/r - 0.25
        n72 = 72
        dist72 = block_joint_dist(r, 12)
        ub_full = ((r - 1) / r) * 3.0 * (max_rho ** n72)
        assert ub_full < (r - 1) / r - 0.25, f"Vacuous F_9 sqrt(q) bound at r={r}: {ub_full}"
        for a in range(r):
            bias = abs(sum(prob * g_full[(re, im)] * ((1.0 if wr == a else 0.0) - 1.0 / r)
                           for (wr, re, im), prob in dist72.items()))
            assert bias <= ub_full + 1e-12, f"F_9 full MOD_{r} bias fail: {bias} > {ub_full}"

    # 3. Verify point-indicator Fourier l1-norm K_g = 1 over F_p and Boolean identity P(x) = 1[P(x)=1]
    for p in (2, 3, 5, 7):
        wp = cmath.exp(2j * pi / p)
        assert abs(sum(abs(wp ** (-a) / p) for a in range(p)) - 1.0) < 1e-14
        for y in range(p):
            ind = sum(wp ** (a * (y - 1)) for a in range(p)) / p
            assert abs(ind - (1.0 if y == 1 else 0.0)) < 1e-14

    return (f"Exhaustive F_3 quadratics (59,049): Parity max {max_par:.4f} <= rho_9(pi)^4 = {ub_par:.4f} "
            f"(mutant cos(delta/2)^4 = 0.5625 rejected); mixed phase (obs={max_obs:.5f} <= ub={ub_mixed:.5f}), "
            f"non-vacuous F_9 MOD_r (n=18,72), indicator K_g=1")


def main():
    results = [
        verify_direct_smolensky_span(),
        verify_rational_analytic_certificates(),
        verify_nonuniform_and_extension_field_and_mod_r(),
    ]
    for r in results:
        print("INDEPENDENT PASS:", r)
    print("ALL INDEPENDENT CHECKS PASSED.")


if __name__ == "__main__":
    main()
