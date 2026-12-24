#!/usr/bin/env python3
"""Primary exact & high-precision verifier for prime-p modular counting correlation bounds.

Refuses python3 -O so assertions can never be stripped.
Supports:
  default   : full verification of Theorems 1-2 & Corollaries 3-4
  --base    : solved base-case controls (Hosseini-Viola p=2 & Green p=3, d=2)
  --mutate  : negative controls (must kill all 4 independent mutants and exit nonzero)
"""

import sys
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import argparse
from decimal import Decimal, getcontext
from itertools import combinations
from math import comb
import numpy as np

getcontext().prec = 50


def dec_pi() -> Decimal:
    # Machin's formula to 50 digits: pi/4 = 4*atan(1/5) - atan(1/239)
    def atan_inv(m: int) -> Decimal:
        m2 = Decimal(m * m)
        term = Decimal(1) / Decimal(m)
        total = term
        k = 1
        while True:
            term = -term / m2
            add = term / Decimal(2 * k + 1)
            if abs(add) < Decimal("1e-48"):
                break
            total += add
            k += 1
        return total
    return Decimal(4) * (Decimal(4) * atan_inv(5) - atan_inv(239))


PI = dec_pi()


def dec_cos(x: Decimal) -> Decimal:
    # Reduce modulo 2*pi
    two_pi = Decimal(2) * PI
    x = x % two_pi
    if x > PI:
        x -= two_pi
    term = Decimal(1)
    total = term
    x2 = x * x
    k = 1
    while True:
        term = -term * x2 / Decimal((2 * k - 1) * (2 * k))
        if abs(term) < Decimal("1e-48"):
            break
        total += term
        k += 1
    return total


def dec_sin(x: Decimal) -> Decimal:
    two_pi = Decimal(2) * PI
    x = x % two_pi
    if x > PI:
        x -= two_pi
    term = x
    total = term
    x2 = x * x
    k = 1
    while True:
        term = -term * x2 / Decimal((2 * k) * (2 * k + 1))
        if abs(term) < Decimal("1e-48"):
            break
        total += term
        k += 1
    return total


def dec_exp(x: Decimal) -> Decimal:
    term = Decimal(1)
    total = term
    k = 1
    while True:
        term = term * x / Decimal(k)
        if abs(term) < Decimal("1e-48"):
            break
        total += term
        k += 1
    return total


def gf_rank_mod_p(mat, p: int) -> int:
    """Exact Gaussian elimination rank over F_p (integer arithmetic only)."""
    rows = len(mat)
    cols = len(mat[0]) if rows else 0
    M = [[v % p for v in row] for row in mat]
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], p - 2, p)
        row_r = [(x * inv) % p for x in M[r]]
        M[r] = row_r
        for i in range(r + 1, rows):
            factor = M[i][c]
            if factor != 0:
                M[i] = [(M[i][j] - factor * row_r[j]) % p for j in range(cols)]
        r += 1
    return r


def mobius_transform_fp(f_vals, n: int, p: int):
    """Exact multilinear polynomial coefficients over F_p via fast Mobius transform."""
    c = [int(v) % p for v in f_vals]
    for b in range(n):
        step = 1 << b
        for mask in range(1 << n):
            if mask & step:
                c[mask] = (c[mask] - c[mask ^ step]) % p
    return c


def check_wilson_and_conjugation():
    """Verify the Wilson-Frankl mod-p rank formula over F_p and weighted diagonal conjugation."""
    for p in (2, 3, 5):
        for n in (4, 5, 6, 7):
            for s in range(n + 1):
                for t in range(s, n - s + 1):
                    s_sets = list(combinations(range(n), s))
                    t_sets = list(combinations(range(n), t))
                    W = [[1 if set(A).issubset(T) else 0 for T in t_sets] for A in s_sets]
                    rk = gf_rank_mod_p(W, p)
                    wilson = sum(
                        comb(n, i) - (comb(n, i - 1) if i > 0 else 0)
                        for i in range(s + 1)
                        if comb(t - i, s - i) % p != 0
                    )
                    assert rk == wilson, f"Wilson rank mismatch p={p} n={n} s={s} t={t}"
    # Verify weighted diagonal conjugation for p=3,5 with arbitrary coprime weights
    for p, m, n in ((3, 9, 9), (5, 5, 6)):
        d0 = m - 1
        weights = [(2 * j + 1) % p or 1 for j in range(n)]
        for s in range(n - d0 + 1):
            t = s + d0
            s_sets = list(combinations(range(n), s))
            t_sets = list(combinations(range(n), t))
            W_unw = [[1 if set(A).issubset(T) else 0 for T in t_sets] for A in s_sets]
            W_wt = []
            for A in s_sets:
                sA = set(A)
                row = []
                for T in t_sets:
                    if sA.issubset(T):
                        prod = 1
                        for j in T:
                            if j not in sA:
                                prod = (prod * weights[j]) % p
                        row.append(prod)
                    else:
                        row.append(0)
                W_wt.append(row)
            assert gf_rank_mod_p(W_wt, p) == gf_rank_mod_p(W_unw, p)
    return "Wilson + weighted diagonal conjugation exact (p=2,3,5)"


def check_weighted_indicator_and_support():
    """Verify generating-function degree-(m-1) extraction and exact integer support bound."""
    rng = np.random.default_rng(20261223)
    cases = [
        (2, 4, 8, 1),
        (3, 9, 10, 2),
        (3, 9, 11, 2),
        (5, 5, 7, 0),
    ]
    for p, m, n, d in cases:
        N = 1 << n
        coprime = [w for w in range(1, m) if w % p != 0]
        weights = [int(rng.choice(coprime)) for _ in range(n)]
        X = [[(mask >> j) & 1 for j in range(n)] for mask in range(N)]
        # Build explicit degree-d polynomial over F_p
        lin = [int(rng.integers(0, p)) for _ in range(n)] if d >= 1 else [0] * n
        quad = [
            (i, j, int(rng.integers(0, p)))
            for i in range(n)
            for j in range(i + 1, n)
        ] if d >= 2 else []
        a_mid = (n - (m - 1)) // 2
        target_count = sum(comb(n, j) for j in range(n + 1) if (j - a_mid) % m == 0)
        for b in range(m):
            Qb = []
            for mask in range(N):
                bits = X[mask]
                wsum = sum(weights[j] * bits[j] for j in range(n))
                pval = sum(lin[j] * bits[j] for j in range(n))
                for i, j, coeff in quad:
                    if bits[i] and bits[j]:
                        pval += coeff
                pval %= p
                Qb.append(1 if (wsum + (m // p) * pval) % m == b else 0)
            assert sum(Qb) >= target_count, (
                f"Support bound failed p={p} m={m} n={n} b={b}: {sum(Qb)} < {target_count}"
            )
            coeffs = mobius_transform_fp(Qb, n, p)
            for mask, cval in enumerate(coeffs):
                deg = bin(mask).count("1")
                if deg > m - 1:
                    assert cval == 0, f"Unexpected degree {deg} > {m-1}"
                elif deg == m - 1:
                    prod_w = 1
                    for j in range(n):
                        if (mask >> j) & 1:
                            prod_w = (prod_w * weights[j]) % p
                    assert cval == prod_w, f"Top coeff mismatch mask={mask}: {cval} != {prod_w}"
    return "Weighted Q_b degree-(m-1) exact coefficients + integer support bound"


def rho_m_dec(p: int, m: int, theta: Decimal) -> Decimal:
    L = m // p
    per = Decimal(2) * PI / Decimal(L)
    k_near = int((theta / per).to_integral_value())
    delta = abs(theta - Decimal(k_near) * per)
    two_pi_m = Decimal(2) * PI / Decimal(m)
    if delta <= two_pi_m:
        return dec_cos(delta / Decimal(2))
    r = int(delta / two_pi_m)
    assert 1 <= r <= (p - 1) // 2 and r % p != 0 and (r + 1) % p != 0
    alpha = delta - Decimal(r) * two_pi_m
    return (
        dec_cos(PI / Decimal(2 * m) - alpha / Decimal(2))
        * dec_cos(PI / Decimal(m))
        / dec_cos(PI / Decimal(2 * m))
    )


def check_vector_interpolation_and_closed_form():
    """50-digit check of 2x2 vector interpolation, |cos(theta/2)|<=rho_m, and closed form."""
    for p in (2, 3, 5, 7, 11):
        for k in (2, 3):
            m = p ** k
            L = m // p
            # Check 60 angles across [0, pi*p/m]
            for idx in range(1, 61):
                delta = (Decimal(idx) / Decimal(60)) * (PI * Decimal(p) / Decimal(m))
                rm = rho_m_dec(p, m, delta)
                assert rm < Decimal(1), f"rho_m >= 1 at p={p} m={m}"
                # Check |cos(delta/2)| <= rho_m
                assert abs(dec_cos(delta / Decimal(2))) <= rm + Decimal("1e-42")
                # Check unified closed form
                min_arg = min(delta * delta, Decimal(3) * PI * PI / Decimal(m * m))
                cf1 = dec_exp(-min_arg / Decimal(8))
                cf2 = dec_exp(-Decimal(3) * delta * delta / Decimal(8 * p * p))
                assert rm <= cf1 + Decimal("1e-42"), f"cf1 failed p={p} m={m}"
                assert rm <= cf2 + Decimal("1e-42"), f"cf2 failed p={p} m={m}"
            # Verify exact 2x2 interpolation |c1|+|c2| formula on representative away-grid point
            if p >= 3:
                for r in range(1, (p - 1) // 2 + 1):
                    phi1 = Decimal(2 * r) * PI / Decimal(m)
                    phi2 = Decimal(2 * (r + 1)) * PI / Decimal(m)
                    for frac_num in (1, 3, 5):
                        alpha = (Decimal(frac_num) / Decimal(6)) * (Decimal(2) * PI / Decimal(m))
                        phi = phi1 + alpha
                        # |e^{i b} - e^{i a}| = 2 * |sin((b-a)/2)|
                        delta_int = phi2 - phi1
                        denom = Decimal(2) * abs(dec_sin(delta_int / Decimal(2)))
                        c1_abs = Decimal(2) * abs(dec_sin((phi2 - phi) / Decimal(2))) / denom
                        c2_abs = Decimal(2) * abs(dec_sin((phi - phi1) / Decimal(2))) / denom
                        closed = dec_cos((delta_int - Decimal(2) * alpha) / Decimal(4)) / dec_cos(delta_int / Decimal(4))
                        assert abs((c1_abs + c2_abs) - closed) < Decimal("1e-42")
    return "50-digit 2x2 interpolation & closed-form analytic bounds (p=2,3,5,7,11)"


def check_angle_shifting_identity():
    """Verify exact F_p degree <= p^{k-2} and 50-digit Fourier constant |gamma_{p,k}| >= p*sin(pi/p)/pi."""
    for p, k, n in ((2, 3, 6), (3, 2, 5), (3, 3, 6), (5, 2, 4)):
        L = p ** (k - 1)
        deg_cap = p ** (k - 2)
        a_vec = [(j % (L - 1)) + 1 for j in range(n)]
        N = 1 << n
        X = [[(mask >> j) & 1 for j in range(n)] for mask in range(N)]
        # 50-digit target gamma_{p,k} = (1 - e^{2pi i/p}) / (deg_cap * (1 - e^{2pi i/L}))
        two_pi_p = Decimal(2) * PI / Decimal(p)
        two_pi_L = Decimal(2) * PI / Decimal(L)
        num_re = Decimal(1) - dec_cos(two_pi_p)
        num_im = -dec_sin(two_pi_p)
        den_re = Decimal(deg_cap) * (Decimal(1) - dec_cos(two_pi_L))
        den_im = -Decimal(deg_cap) * dec_sin(two_pi_L)
        den_norm2 = den_re * den_re + den_im * den_im
        gam_re = (num_re * den_re + num_im * den_im) / den_norm2
        gam_im = (num_im * den_re - num_re * den_im) / den_norm2
        gam_abs = (gam_re * gam_re + gam_im * gam_im).sqrt()
        lower_bound = Decimal(p) * dec_sin(PI / Decimal(p)) / PI
        assert gam_abs >= lower_bound - Decimal("1e-42")
        if k == 2:
            assert abs(gam_abs - Decimal(1)) < Decimal("1e-42")
        # Exact modular degree <= p^{k-2} and 50-digit averaging identity at every input x
        P_table = []
        for c in range(L):
            vals = [comb(sum(a_vec[j] * X[mask][j] for j in range(n)) + c, deg_cap) % p for mask in range(N)]
            coeffs = mobius_transform_fp(vals, n, p)
            for mask, cv in enumerate(coeffs):
                if bin(mask).count("1") > deg_cap:
                    assert cv == 0, f"Shifting poly degree exceeded {deg_cap}"
            P_table.append(vals)
        # Precompute 50-digit unit roots omega_L^t and omega_p^{-u}
        wL_tab = [(dec_cos(Decimal(t) * two_pi_L), dec_sin(Decimal(t) * two_pi_L)) for t in range(L)]
        wp_inv_tab = [(dec_cos(-Decimal(u) * two_pi_p), dec_sin(-Decimal(u) * two_pi_p)) for u in range(p)]
        for mask in range(N):
            Ax = sum(a_vec[j] * X[mask][j] for j in range(n))
            acc_re = Decimal(0)
            acc_im = Decimal(0)
            for c in range(L):
                r1, i1 = wL_tab[(Ax + c) % L]
                r2, i2 = wp_inv_tab[P_table[c][mask]]
                acc_re += r1 * r2 - i1 * i2
                acc_im += r1 * i2 + i1 * r2
            acc_re /= Decimal(L)
            acc_im /= Decimal(L)
            assert abs(acc_re - gam_re) < Decimal("1e-42") and abs(acc_im - gam_im) < Decimal("1e-42")
    return "Exact F_p degree & 50-digit angle-shifting identity (non-uniform weights, p=2,3,5)"


def check_exhaustive_correlations():
    """Exhaustive correlation checks over ALL degree<=2 F_3 polys (n=4) and linear F_5 polys (n=4)."""
    # 1. p=3, d=2, n=4 (all 3^10 = 59,049 polynomials), m=9
    n = 4
    N = 1 << n
    X = np.array([[(i >> b) & 1 for b in range(n)] for i in range(N)])
    wt = X.sum(axis=1)
    cols = [X[:, i] for i in range(n)] + [X[:, i] * X[:, j] for i in range(n) for j in range(i + 1, n)]
    M = np.stack(cols, axis=1)
    grid = np.indices((3,) * M.shape[1]).reshape(M.shape[1], -1)
    Pvals = (M @ grid) % 3
    W3 = np.exp(2j * np.pi / 3) ** Pvals

    # Near-grid exact equality checks: theta = 2*pi/9 and theta = pi/2 (MOD_4!)
    for name, th_dec, exact_sym in [
        ("2pi/9", Decimal(2) * PI / Decimal(9), True),
        ("pi/2 (MOD_4)", PI / Decimal(2), True),
        ("2pi/5 (MOD_5)", Decimal(2) * PI / Decimal(5), False),
        ("pi (Parity)", PI, False),
    ]:
        th = float(th_dec)
        mx = float(np.max(np.abs(np.sum(np.exp(1j * th * wt)[:, None] * W3, axis=0))) / N)
        ub = float(rho_m_dec(3, 9, th_dec) ** n)
        assert mx <= ub + 1e-12, f"F_3 bound violated at {name}: {mx} > {ub}"
        if exact_sym:
            # For k=2 (m=9), shifting constant is 1, so near-grid equality holds!
            assert abs(mx - ub) < 1e-12, f"Expected exact equality at {name}: {mx} vs {ub}"

    # 2. p=5, d=1, n=4 (all 5^4 = 625 linear polys), m=25
    grid5 = np.indices((5,) * n).reshape(n, -1)
    P5 = (X @ grid5) % 5
    W5 = np.exp(2j * np.pi / 5) ** P5
    for name, th_dec, exact_sym in [
        ("2pi/25", Decimal(2) * PI / Decimal(25), True),
        ("pi/3 (MOD_6)", PI / Decimal(3), True),
        ("2pi/7 (MOD_7)", Decimal(2) * PI / Decimal(7), False),
        ("pi (Parity)", PI, False),
    ]:
        th = float(th_dec)
        mx = float(np.max(np.abs(np.sum(np.exp(1j * th * wt)[:, None] * W5, axis=0))) / N)
        ub = float(rho_m_dec(5, 25, th_dec) ** n)
        assert mx <= ub + 1e-12, f"F_5 bound violated at {name}: {mx} > {ub}"
        if exact_sym:
            assert abs(mx - ub) < 1e-12, f"Expected exact equality at {name}: {mx} vs {ub}"

    # 3. MOD_{p^s} gate exact degree = p^s - 1 over F_p
    for p, s in ((2, 2), (3, 2), (5, 1)):
        ps = p ** s
        n_g = ps + 1
        Ng = 1 << n_g
        f_mod = [0 if (bin(mask).count("1") % ps == 0) else 1 for mask in range(Ng)]
        coeffs = mobius_transform_fp(f_mod, n_g, p)
        max_deg = max(bin(mask).count("1") for mask, c in enumerate(coeffs) if c != 0)
        assert max_deg == ps - 1, f"MOD_{ps} gate degree {max_deg} != {ps - 1}"
    return "Exhaustive F_3 (59,049 polys) & F_5 (625 polys) + MOD_{p^s} degree checks"


def run_base_control():
    """Solved base-case controls: Hosseini-Viola p=2 and Green 2004 p=3, d=2."""
    n = 4
    N = 1 << n
    X = np.array([[(i >> b) & 1 for b in range(n)] for i in range(N)])
    wt = X.sum(axis=1)
    # 1. p=2, d=2, m=8: Hosseini-Viola exact M_2^{(2)}(4, 2pi/8) = cos^4(pi/8)
    cols = [X[:, i] for i in range(n)] + [X[:, i] * X[:, j] for i in range(n) for j in range(i + 1, n)]
    M = np.stack(cols, axis=1)
    grid2 = np.indices((2,) * M.shape[1]).reshape(M.shape[1], -1)
    P2 = (M @ grid2) % 2
    W2 = (-1.0) ** P2
    for th_dec in (Decimal(2) * PI / Decimal(8), Decimal(2) * PI / Decimal(3)):
        mx = float(np.max(np.abs(np.sum(np.exp(1j * float(th_dec) * wt)[:, None] * W2, axis=0))) / N)
        ub = float(rho_m_dec(2, 8, th_dec) ** n)
        assert mx <= ub + 1e-12
    mx_8 = float(np.max(np.abs(np.sum(np.exp(1j * (2 * np.pi / 8) * wt)[:, None] * W2, axis=0))) / N)
    assert abs(mx_8 - float(dec_cos(PI / Decimal(8)) ** 4)) < 1e-12

    # 2. Green (2004): p=3, d=2, n=4 vs Parity exact max = 3/4 = 0.75 < (cos(pi/9)/cos(pi/18))^4
    grid3 = np.indices((3,) * M.shape[1]).reshape(M.shape[1], -1)
    P3 = (M @ grid3) % 3
    W3 = np.exp(2j * np.pi / 3) ** P3
    mx_green = float(np.max(np.abs(np.sum(((-1.0) ** wt)[:, None] * W3, axis=0))) / N)
    assert abs(mx_green - 0.75) < 1e-12
    ub_parity = float((dec_cos(PI / Decimal(9)) / dec_cos(PI / Decimal(18))) ** 4)
    assert mx_green < ub_parity
    print(f"BASE CONTROL PASS: HV p=2 exact={mx_8:.6f}; Green p=3 d=2 exact={mx_green:.6f} < {ub_parity:.6f}")


def run_mutants():
    """Negative controls: 4 independent mutated claims MUST all be killed, then exit 1."""
    kills = []

    # Mutant 1: Drop strict degree inequality d < m/p to d = m/p (p=3, m=9, d=3)
    # Take P(x) = -S_3(x) mod 3 on n=9 bits; then |x| + 3*P(x) mod 9 has top digit 0 everywhere,
    # so Q_3(x) = 1[|x| + 3*P(x) == 3 mod 9] is IDENTICALLY ZERO, violating support bound!
    n = 9
    m = 9
    p = 3
    N = 1 << n
    a_mid = (n - (m - 1)) // 2
    target_count = sum(comb(n, j) for j in range(n + 1) if (j - a_mid) % m == 0)
    q3_count = sum(
        1 for mask in range(N)
        if (bin(mask).count("1") + 3 * ((-comb(bin(mask).count("1"), 3)) % 3)) % 9 == 3
    )
    assert q3_count == 0 < target_count
    kills.append(f"M1_deg_eq_m_div_p KILLED (support=0 < {target_count})")

    # Mutant 2: Drop coprime weight hypothesis (set w_0 = 3 == 0 mod 3 for p=3, m=9, n=9)
    weights_bad = [3, 1, 1, 1, 1, 1, 1, 1, 1]
    Qb_bad = [
        1 if sum(weights_bad[j] * ((mask >> j) & 1) for j in range(n)) % 9 == 0 else 0
        for mask in range(N)
    ]
    coeffs_bad = mobius_transform_fp(Qb_bad, n, p)
    # Mask with bit 0 set and 7 other bits set has deg 8 = m-1, but coeff must be 0 (not invertible!)
    mask_test = (1 << 8) - 1  # bits 0..7
    assert coeffs_bad[mask_test] == 0
    # Weighted inclusion matrix W^{(w)}_{1,8} drops strictly below the Wilson rank when 3 | w_0!
    s_sets = list(combinations(range(n), 1))
    t_sets = list(combinations(range(n), 8))
    W_bad = []
    for A in s_sets:
        sA = set(A)
        row = []
        for T in t_sets:
            if sA.issubset(T):
                prod = 1
                for j in T:
                    if j not in sA:
                        prod = (prod * weights_bad[j]) % p
                row.append(prod)
            else:
                row.append(0)
        W_bad.append(row)
    rk_bad = gf_rank_mod_p(W_bad, p)
    rk_wilson = sum(comb(n, i) - (comb(n, i - 1) if i > 0 else 0) for i in range(2) if comb(8 - i, 1 - i) % p != 0)
    assert rk_bad < rk_wilson
    kills.append(f"M2_non_coprime_weight KILLED (rank={rk_bad} < Wilson={rk_wilson})")

    # Mutant 3: Falsely apply near-grid bound cos^n(delta/2) inside away-grid regime (p=3, d=2, Parity).
    # At theta = pi, delta = pi/3, cos^4(pi/6) = 9/16 = 0.5625, while Green's non-symmetric quadratic
    # polynomial P(x) = x0 + x1 + x2 + x3 + x0*x3 + x1*x2 (mod 3) achieves correlation 3/4 = 0.75.
    w3 = np.exp(2j * np.pi / 3)
    s_val = 0j
    for mask in range(16):
        x0, x1, x2, x3 = (mask & 1), ((mask >> 1) & 1), ((mask >> 2) & 1), ((mask >> 3) & 1)
        pval = (x0 + x1 + x2 + x3 + x0 * x3 + x1 * x2) % 3
        s_val += (w3 ** pval) * ((-1) ** (x0 + x1 + x2 + x3))
    corr_green = abs(s_val) / 16.0
    false_ub = float(dec_cos(PI / Decimal(6)) ** 4)  # 9/16 = 0.5625
    assert corr_green > false_ub + 0.18
    kills.append(f"M3_away_grid_near_bound KILLED (exact={corr_green:.4f} > false_ub={false_ub:.4f})")

    # Mutant 4: Falsely apply cos^n(pi/m) at angle 2*pi*r/m with p | r (p=3, m=9, r=3 -> theta = 2*pi/3)
    # Linear polynomial P(x) = (-|x|) mod 3 achieves correlation 1.0 > cos^4(pi/9)!
    corr_div = abs(sum((w3 ** ((-bin(mask).count("1")) % 3)) * np.exp(2j * np.pi * bin(mask).count("1") / 3) for mask in range(16))) / 16.0
    false_ub4 = float(dec_cos(PI / Decimal(9)) ** 4)
    assert abs(corr_div - 1.0) < 1e-12 and corr_div > false_ub4 + 0.2
    kills.append(f"M4_p_divides_r KILLED (exact={corr_div:.4f} > false_ub={false_ub4:.4f})")

    print("MUTANT KILL SUMMARY (all 4 mutants independently killed):")
    for k_msg in kills:
        print("  -", k_msg)
    sys.exit(1)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", action="store_true")
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    if args.base:
        run_base_control()
        return
    if args.mutate:
        run_mutants()
        return
    reports = [
        check_wilson_and_conjugation(),
        check_weighted_indicator_and_support(),
        check_vector_interpolation_and_closed_form(),
        check_angle_shifting_identity(),
        check_exhaustive_correlations(),
    ]
    for r in reports:
        print("PASS:", r)
    print("ALL MICRO_TEST CHECKS PASSED.")


if __name__ == "__main__":
    main()
