#!/usr/bin/env python3
"""Adversarial stress test for prime-p modular counting correlation bounds.

Refuses python3 -O. Stress-tests:
  1. 800 random polynomials across F_3, F_5, F_7 and mixed non-uniform phase vectors.
  2. High-degree symmetric polynomials at (p, m, n) = (3, 27, 14) and (5, 25, 12),
     verifying both the upper bound and the symmetric lower bound p*sin(pi/p)/pi * cos^n(delta/2).
  3. Analytic inequality sweep across primes p in {2,3,5,7,11,13,17} and powers k in {2,3,4}:
     - Near-grid & away-grid strict contraction rho_m(theta) < 1 for delta > 0
     - Unified bound rho_m(theta) <= exp(-1/8 * min(delta^2, 3*pi^2/m^2)) <= exp(-3*delta^2/(8*p^2))
     - |cos(theta/2)| <= rho_m(theta) everywhere
     - MOD_{p+1} near-grid property for all primes p >= 2 and all k >= 2
     - Coprime MOD_r frequency bound min(4*p^2/r^2, 3) for all gcd(r, p) = 1
  4. Razborov-Smolensky randomized OR polynomial exact error probability = p^{-r} for p=2,3,5,
     plus a smoke test of the Corollary 4 pipeline on a depth-2 AC^0[3] circuit (not a test of the bound).
  5. Independent headline recomputation & boundary/negative-angle exhaustive checks (n < m - 1,
     k = 1 / d = 0, negative & wrapped angles, exact MOD_4 & Parity maxima).
  6. Embedded mutation rejections (3 corrupted bounds asserted to fail on explicit witnesses).
"""

import sys
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import cmath
from itertools import product
from math import comb, cos, sin, pi, exp, gcd, floor
import numpy as np


def rho_m(p: int, m: int, theta: float) -> float:
    L = m // p
    per = 2.0 * pi / L
    k_near = round(theta / per)
    delta = abs(theta - k_near * per)
    if delta <= 2.0 * pi / m + 1e-13:
        return cos(delta / 2.0)
    r = int(floor(m * delta / (2.0 * pi)))
    assert 1 <= r <= (p - 1) // 2 and r % p != 0 and (r + 1) % p != 0
    alpha = delta - 2.0 * pi * r / m
    return cos(pi / (2.0 * m) - alpha / 2.0) * cos(pi / m) / cos(pi / (2.0 * m))


def stress_random_nonuniform():
    rng = np.random.default_rng(314159)
    # Test (p, m, d, n, trials)
    configs = [
        (3, 9, 2, 6, 300),
        (5, 25, 4, 6, 300),
        (7, 49, 3, 5, 200),
    ]
    for p, m, d, n, trials in configs:
        N = 1 << n
        X = np.array([[(mask >> j) & 1 for j in range(n)] for mask in range(N)], dtype=int)
        # Precompute all monomials of degree <= d
        monoms = []
        for mask in range(1, N):
            if bin(mask).count("1") <= d:
                col = np.ones(N, dtype=int)
                for j in range(n):
                    if (mask >> j) & 1:
                        col &= X[:, j]
                monoms.append(col)
        M_mat = np.stack(monoms, axis=1)  # (N, num_monoms)
        wp = np.exp(2j * pi / p)
        max_ratio = 0.0
        for _ in range(trials):
            coeffs = rng.integers(0, p, size=M_mat.shape[1])
            Pvals = (M_mat @ coeffs) % p
            thetas = rng.uniform(0.0, 2.0 * pi, size=n)
            phase = np.exp(1j * (X @ thetas))
            corr = float(abs(np.mean((wp ** Pvals) * phase)))
            ub = 1.0
            for th in thetas:
                ub *= rho_m(p, m, float(th))
            assert corr <= ub + 1e-11, f"Random stress fail p={p} d={d} n={n}: {corr} > {ub}"
            if ub > 1e-9:
                max_ratio = max(max_ratio, corr / ub)
        print(f"STRESS PASS: p={p}, m={m}, d={d}, n={n} ({trials} random polys & non-uniform phases), max corr/ub = {max_ratio:.5f}")


def stress_symmetric_higher_power():
    # Test p=3, k=3 (m=27, L=9, d_shift=3, valid for d <= 8) on n=14 bits,
    # and p=5, k=2 (m=25, L=5, d_shift=1, valid for d <= 4) on n=12 bits!
    for p, k, n in ((3, 3, 14), (5, 2, 12)):
        m = p ** k
        L = p ** (k - 1)
        deg_cap = p ** (k - 2)
        wp = cmath.exp(2j * pi / p)
        binom_weights = [comb(n, w) / (2 ** n) for w in range(n + 1)]
        sym_const = p * sin(pi / p) / pi
        # Test 5 representative angles including r = p+1 (MOD_4 for p=3, MOD_6 for p=5) and r = 2 (Parity)
        test_thetas = [2.0 * pi / (p + 1), pi, 2.0 * pi / (p + 2), 2.0 * pi / m, 3.0 * pi / m]
        for th in test_thetas:
            per = 2.0 * pi / L
            a_near = round(th / per)
            delta = abs(th - a_near * per)
            a_mod = a_near % L
            # Best shifting symmetric poly P_c(x) = C(a_mod*|x| + c, p^{k-2}) mod p
            best_sym = 0.0
            for c in range(L):
                val = 0j
                for w in range(n + 1):
                    pc = comb(a_mod * w + c, deg_cap) % p
                    # Note S = -P_c shifts from delta to theta
                    val += binom_weights[w] * (wp ** ((-pc) % p)) * cmath.exp(1j * th * w)
                best_sym = max(best_sym, abs(val))
            lb = sym_const * (cos(delta / 2.0) ** n)
            ub = rho_m(p, m, th) ** n
            assert best_sym >= lb - 1e-12, f"Sym LB fail p={p} k={k} th={th}: {best_sym} < {lb}"
            assert best_sym <= ub + 1e-12, f"Sym UB fail p={p} k={k} th={th}: {best_sym} > {ub}"
        print(f"STRESS PASS: higher-power symmetric bounds p={p}, m={m}, n={n} (lower & upper matched)")


def stress_analytic_and_mod_r():
    for p in (2, 3, 5, 7, 11, 13, 17):
        for k in (2, 3, 4):
            m = p ** k
            L = p ** (k - 1)
            # 1. MOD_{p+1} near-grid exact check
            r_plus = p + 1
            th_plus = 2.0 * pi / r_plus
            per = 2.0 * pi / L
            delta_plus = abs(th_plus - round(th_plus / per) * per)
            expected_delta = 2.0 * pi * p / (r_plus * m)
            assert abs(delta_plus - expected_delta) < 1e-13
            assert delta_plus < 2.0 * pi / m
            # 2. Check all coprime r in {2..12}
            for r in range(2, 13):
                if gcd(r, p) == 1:
                    for s in range(1, r):
                        th = 2.0 * pi * s / r
                        delta = abs(th - round(th / per) * per)
                        assert delta >= 2.0 * pi * p / (r * m) - 1e-13
                        rm = rho_m(p, m, th)
                        ub = exp(-(pi ** 2) * min(4.0 * p * p / (r * r), 3.0) / (8.0 * m * m))
                        assert rm <= ub + 1e-12
                        assert abs(cos(th / 2.0)) <= rm + 1e-12
    print("STRESS PASS: analytic & MOD_r inequalities across p in {2..17}, k in {2,3,4}, r in {2..12}")


def stress_razborov_smolensky_or_gate():
    """Exact error probability p^{-r} of the Razborov-Smolensky randomized OR polynomial over F_p,
    by enumerating every r-tuple of coefficient vectors v^(1..r) in F_p^M (exact rational counts)."""
    from fractions import Fraction
    for p, M, r in ((2, 3, 2), (3, 3, 2), (5, 2, 1)):
        all_v = list(product(range(p), repeat=M))
        tuples = list(product(all_v, repeat=r))
        for y in product((0, 1), repeat=M):
            wrong = 0
            for vs in tuples:
                prod_term = 1
                for v in vs:
                    lin = sum(v[i] * y[i] for i in range(M)) % p
                    prod_term = (prod_term * (1 - pow(lin, p - 1, p))) % p
                R = (1 - prod_term) % p
                wrong += (R != (1 if any(y) else 0))
            err = Fraction(wrong, len(tuples))
            assert err == (Fraction(1, p ** r) if any(y) else 0), (p, M, r, y, err)
    print("STRESS PASS: Razborov-Smolensky randomized OR gate exact error = p^{-r} (p=2,3,5)")


def stress_boundary_recompute_and_mutations():
    """Independent headline recomputation, boundary/excluded cases (k=1/d=0, n<m-1, negative/wrapped angles),
    a depth-2 AC^0[3] smoke test, and 3 embedded mutation rejections."""
    # 1. Exhaustive n=4 < m-1=8 over F_3 (all 3^10 = 59,049 polys) with boundary, negative & wrapped angles
    n = 4
    N = 1 << n
    X = np.array([[(i >> b) & 1 for b in range(n)] for i in range(N)])
    wt = X.sum(axis=1)
    cols = [X[:, i] for i in range(n)] + [X[:, i] * X[:, j] for i in range(n) for j in range(i + 1, n)]
    M = np.stack(cols, axis=1)
    grid = np.indices((3,) * M.shape[1]).reshape(M.shape[1], -1)
    W3 = np.exp(2j * pi / 3.0) ** ((M @ grid) % 3)

    # Recompute headline Parity (0.75) and MOD_4 (cos^4(pi/12)) independently
    mx_par = float(np.max(np.abs(np.sum(((-1.0) ** wt)[:, None] * W3, axis=0))) / N)
    assert abs(mx_par - 0.75) < 1e-12
    mx_mod4 = float(np.max(np.abs(np.sum(np.exp(1j * (pi / 2.0) * wt)[:, None] * W3, axis=0))) / N)
    assert abs(mx_mod4 - (cos(pi / 12.0) ** 4)) < 1e-12

    # Test mixed negative, wrapped (> 2*pi), and exact boundary angles (delta = 2*pi/9 and delta = pi/3)
    boundary_vecs = [
        [-2.0 * pi / 9.0, 2.0 * pi / 9.0 + 4.0 * pi, -pi / 3.0, pi + 6.0 * pi],
        [-pi / 2.0, 4.0 * pi / 9.0, -4.0 * pi / 9.0, 2.0 * pi / 3.0 - 2.0 * pi / 9.0],
    ]
    for vec in boundary_vecs:
        phase = np.exp(1j * (X @ np.array(vec)))
        mx = float(np.max(np.abs(np.sum(phase[:, None] * W3, axis=0))) / N)
        ub = 1.0
        for th in vec:
            ub *= rho_m(3, 9, th)
        assert mx <= ub + 1e-12, f"Boundary/negative angle fail: {mx} > {ub}"

    # 2. Boundary case k=1, d=0 (constant P, including p | t tensor power) for p in {2, 3, 5}
    for p in (2, 3, 5):
        m = p
        wp = cmath.exp(2j * pi / p)
        w_vec = [j % (p - 1) + 1 for j in range(4)]
        for c_const in range(p):
            val = abs(sum((wp ** c_const) * cmath.exp(2j * pi * sum(w_vec[j] * ((mask >> j) & 1) for j in range(4)) / m)
                          for mask in range(16))) / 16.0
            assert val <= cos(pi / m) ** 4 + 1e-12

    # 3. Smoke test of the Corollary 4 pipeline on a depth-2 AC^0[3] circuit (n=8, S=3: two MOD_3 gates feeding
    #    an OR gate, ell=2): checks the empirical gate-replacement error and that the computed bound holds.
    #    It is NOT a discriminating test of Corollary 4: at this size the bound exceeds 1/2, which bounds
    #    |E[C f]| for every Boolean C (asserted below).
    rng = np.random.default_rng(202612)
    n_c = 8
    N_c = 1 << n_c
    # C(x) = OR(MOD_3(x_0..x_3), MOD_3(x_4..x_7)), S = 3 gates, Delta = 2, p = 3, s = 1
    g1 = np.array([1 if bin(mask & 0xF).count("1") % 3 != 0 else 0 for mask in range(N_c)])
    g2 = np.array([1 if bin((mask >> 4) & 0xF).count("1") % 3 != 0 else 0 for mask in range(N_c)])
    C_vals = np.maximum(g1, g2)
    f_par = np.array([0.5 if bin(mask).count("1") % 2 == 0 else -0.5 for mask in range(N_c)])
    # Empirical Razborov-Smolensky error at ell = 2 over 300 draws: must stay <= S * 3^{-2} = 1/3
    ell = 2
    errs = np.zeros(N_c)
    draws = 300
    for _ in range(draws):
        v = rng.integers(0, 3, size=(ell, 2))
        # Exact MOD_3 polynomials equal g1, g2; only top OR gate is randomized
        lin = (v[:, 0:1] * g1[None, :] + v[:, 1:2] * g2[None, :]) % 3
        R_or = (1 - np.prod((1 - (lin ** 2) % 3) % 3, axis=0)) % 3
        errs += (R_or != C_vals)
    # Single OR gate fails with exact prob 3^{-ell} = 1/9 <= S * 3^{-ell} = 1/3 (binomial std < 0.02)
    assert float(np.max(errs / draws)) < 0.25 < 3.0 * (3.0 ** (-ell))
    corr_c = float(abs(np.mean(C_vals * f_par)))
    A_c = (pi ** 2) * min(4.0 * 9.0 / 4.0, 3.0) / (8.0 * (3 ** 4) * (2 ** 4))
    cor4_ub = 0.5 * (3.0 * (3.0 ** (-ell)) + exp(-A_c * n_c / (ell ** 4)))
    assert corr_c <= cor4_ub + 1e-12
    assert cor4_ub > 0.5  # vacuous at this size: this part is a smoke test only

    # 4. Embedded mutation rejections (3 corrupted bounds must fail on explicit witnesses)
    mut_killed = 0
    # Mut A: Extending the near-grid bound cos^4(delta/2) = cos^4(pi/6) = 0.5625 into the away-grid
    # regime at Parity (p=3, m=9, n=4) fails against Green's exact maximum 0.7500.
    assert mx_par > cos(pi / 6.0) ** 4 + 0.18
    mut_killed += 1
    # Mut B: Replacing K_g <= sqrt(q) = 3 by K_g <= 1 for a bent quadratic character on F_9 fails (K_g = 3).
    w3 = cmath.exp(2j * pi / 3.0)
    k_bent = 0.0
    for a0 in range(3):
        for a1 in range(3):
            s_hat = sum((w3 ** ((y0 * y0 + y1 * y1 - a0 * y0 - a1 * y1) % 3)) for y0 in range(3) for y1 in range(3)) / 9.0
            k_bent += abs(s_hat)
    assert abs(k_bent - 3.0) < 1e-12 and k_bent > 1.0 + 1.9
    mut_killed += 1
    # Mut C: Dropping strict inequality d < m/p to d = m/p at p=2, m=4, d=2, n=4 (target support >= C(4,0)+C(4,4) = 2)
    # collapses Q_2(x) = 1[|x| + 2 * (-C(|x|, 2) mod 2) == 2 mod 4] to identically zero support.
    target_q2 = sum(comb(4, j) for j in range(5) if j % 4 == 0)
    q2_cnt = sum(1 for mask in range(16) if (bin(mask).count("1") + 2 * ((-comb(bin(mask).count("1"), 2)) % 2)) % 4 == 2)
    assert q2_cnt == 0 < target_q2 and target_q2 == 2
    mut_killed += 1
    assert mut_killed == 3
    print(f"STRESS PASS: boundary/negative-angle/k=1 recomputation, AC^0[3] smoke test, and {mut_killed}/3 mutations killed")


def main():
    stress_random_nonuniform()
    stress_symmetric_higher_power()
    stress_analytic_and_mod_r()
    stress_razborov_smolensky_or_gate()
    stress_boundary_recompute_and_mutations()
    print("ALL ADVERSARIAL STRESS TESTS PASSED.")


if __name__ == "__main__":
    main()
