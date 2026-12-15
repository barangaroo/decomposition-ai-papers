#!/usr/bin/env python3
"""
Generate exact rational Laguerre-Fourier Laplacian positivity certificates
for dimensions n = 5 and n = 6, together with exact rational Sum-of-Squares (SOS)
decompositions over Q.

Outputs:
  02_DISCOVERIES/campaigns/rsd-gaussian-mass/proof_n3/certificates_n5_n6.json
"""

import json
import os
from fractions import Fraction
from math import factorial, floor, ceil
import numpy as np
from scipy.optimize import linprog
from scipy.special import eval_genlaguerre

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(OUT_DIR, "certificates_n5_n6.json")


def frac_to_str(f: Fraction) -> str:
    return f"{f.numerator}/{f.denominator}" if f.denominator != 1 else str(f.numerator)


def eval_poly_lag(c, alpha, x):
    K = len(c) - 1
    x2 = 2.0 * x
    L0 = np.ones_like(x2)
    if K == 0:
        return c[0] * L0
    L1 = (alpha + 1.0) - x2
    res = c[0] * L0 + c[1] * L1
    Lm2, Lm1 = L0, L1
    for k in range(2, K + 1):
        Lk = ((2 * k - 1 + alpha - x2) * Lm1 - (k - 1 + alpha) * Lm2) / k
        res = res + c[k] * Lk
        Lm2, Lm1 = Lm1, Lk
    return res


def laguerre_monomials(k: int, alpha_frac: Fraction):
    coeffs = []
    for j in range(k + 1):
        m = k - j
        num = Fraction(1)
        for i in range(m):
            num *= (k + alpha_frac - i)
        binom_val = num / factorial(m)
        c = ((-1) ** j) * binom_val * (2 ** j) / factorial(j)
        coeffs.append(c)
    return coeffs


def poly_shift_exact(coeffs, a: Fraction):
    d = len(coeffs) - 1
    out = [Fraction(0)] * (d + 1)
    for j, c in enumerate(coeffs):
        binom_c = 1
        for i in range(j + 1):
            out[i] += c * binom_c * (a ** (j - i))
            binom_c = binom_c * (j - i) // (i + 1)
    return out


def poly_mul(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if y == 0:
                continue
            out[i + j] += x * y
    return out


def poly_sub(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(n)]


def sturm_count_roots_ge(coeffs, a: Fraction):
    p = poly_shift_exact(coeffs, a)
    while len(p) > 1 and p[-1] == 0:
        p.pop()

    def p_deriv(q):
        return [q[i] * i for i in range(1, len(q))] if len(q) > 1 else [Fraction(0)]

    def p_rem(A, B):
        A = list(A)
        while len(B) > 1 and B[-1] == 0:
            B.pop()
        while len(A) >= len(B) and any(x != 0 for x in A):
            if A[-1] != 0:
                fac = A[-1] / B[-1]
                dd = len(A) - len(B)
                for i in range(len(B)):
                    A[dd + i] -= fac * B[i]
            A.pop()
        while len(A) > 1 and A[-1] == 0:
            A.pop()
        return A if A else [Fraction(0)]

    seq = [p, p_deriv(p)]
    while len(seq[-1]) > 1 or seq[-1][0] != 0:
        r = p_rem(seq[-2], seq[-1])
        if len(r) == 1 and r[0] == 0:
            break
        seq.append([-x for x in r])

    def sc(vals):
        nz = [1 if v > 0 else -1 for v in vals if v != 0]
        return sum(1 for i in range(len(nz) - 1) if nz[i] != nz[i + 1])

    return sc([q[0] for q in seq]) - sc([1 if q[-1] > 0 else (-1 if q[-1] < 0 else 0) for q in seq]), p[0], p[-1]


def exact_ldlt(M):
    m = len(M)
    L = [[Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]
    D = [Fraction(0)] * m
    for j in range(m):
        s = M[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        if s <= 0:
            return None
        D[j] = s
        for i in range(j + 1, m):
            L[i][j] = (M[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]
    return L, D


def sos_even_poly_exact(P):
    """Exact rational SOS decomposition P(x) = sum w_i q_i(x)^2 with w_i > 0."""
    P = list(P)
    while len(P) > 1 and P[-1] == 0:
        P.pop()
    d = len(P) - 1
    if d % 2 != 0:
        return None
    m = d // 2
    if m == 0:
        return [(P[0], [Fraction(1)])] if P[0] > 0 else None

    # Rescale x -> s*y so coefficients of P(s*y) are well-balanced for np.roots!
    # Pick s = (P[0] / P[-1])^(1 / (2m))
    pf_raw = np.array([float(x) for x in P])
    if pf_raw[0] <= 0 or pf_raw[-1] <= 0:
        return None
    s_float = (pf_raw[0] / pf_raw[-1]) ** (1.0 / (2 * m))
    # Choose simple power-of-2 rational scale s_q close to s_float
    exp2 = int(round(np.log2(max(1e-6, s_float))))
    s_q = Fraction(2 ** exp2) if exp2 >= 0 else Fraction(1, 2 ** (-exp2))
    # Work on scaled polynomial Ps(y) = P(s_q * y) / P[-1] / s_q^(2m)  (monic!)
    lead_orig = P[-1]
    scale_tot = lead_orig * (s_q ** (2 * m))
    Ps = [P[j] * (s_q ** j) / scale_tot for j in range(2 * m + 1)]
    pf = np.array([float(x) for x in Ps])

    xs = np.concatenate([np.linspace(-20, 20, 6000), np.linspace(-3, 3, 3000)])
    pvals = np.polyval(pf[::-1], xs)
    # Use balanced diagonal weight sum_{k=0}^{m-1} y^{2k}
    diag_vals = sum(xs ** (2 * k) for k in range(m))
    eps_max = float(np.min(pvals / diag_vals))
    if eps_max <= 0:
        return None

    for frac in [0.3, 0.15, 0.05, 0.01, 0.002]:
        eps = frac * eps_max
        p_sub = pf.copy()
        for k in range(m):
            p_sub[2 * k] -= eps
        roots = np.roots(p_sub[::-1])
        uhp = [r for r in roots if r.imag > 0]
        if len(uhp) != m:
            continue
        poly_c = np.array([1.0 + 0j])
        for r in uhp:
            poly_c = np.convolve(poly_c, [-r, 1.0])
        U_f = poly_c.real
        V_f = poly_c.imag
        for denom in [10 ** 5, 10 ** 8, 10 ** 12, 10 ** 15]:
            U_q = [Fraction(int(round(x * denom)), denom) for x in U_f[:-1]] + [Fraction(1)]
            V_q = [Fraction(int(round(x * denom)), denom) for x in V_f[:-1]] + [Fraction(0)]
            # Fix U_q[m-1] exact so y^{2m-1} cancels identically!
            U_q[m - 1] = Ps[2 * m - 1] / 2
            UV2 = [a + b for a, b in zip(poly_mul(U_q, U_q), poly_mul(V_q, V_q))]
            R = poly_sub(Ps, UV2)
            assert R[2 * m] == 0 and R[2 * m - 1] == 0
            M = [[Fraction(0)] * m for _ in range(m)]
            for k in range(m):
                M[k][k] = R[2 * k]
            for k in range(m - 1):
                M[k][k + 1] = R[2 * k + 1] / 2
                M[k + 1][k] = R[2 * k + 1] / 2
            res = exact_ldlt(M)
            if res is not None:
                L, D = res
                # Transform back y = x / s_q: Ps(x/s_q) = sum w * q(x/s_q)^2 -> P(x) = scale_tot * sum w * q(x/s_q)^2
                inv_s = Fraction(1) / s_q
                terms = []
                for w_raw, poly_y in [(Fraction(1), U_q), (Fraction(1), V_q)] + [
                    (D[j], [L[i][j] if i >= j else Fraction(0) for i in range(m)]) for j in range(m)
                ]:
                    poly_x = [poly_y[i] * (inv_s ** i) for i in range(len(poly_y))]
                    # Strip trailing zeros
                    while len(poly_x) > 1 and poly_x[-1] == 0:
                        poly_x.pop()
                    if any(v != 0 for v in poly_x):
                        terms.append((scale_tot * w_raw, poly_x))
                # Verify exact identity
                tot = [Fraction(0)] * (2 * m + 1)
                for w, q in terms:
                    sq = poly_mul(q, q)
                    for idx, val in enumerate(sq):
                        tot[idx] += w * val
                assert tot == P, "SOS exact check failed!"
                return terms
    return None


def sos_odd_halfline_exact(g):
    """Given odd-degree g(x) > 0 on [0, infty), return exact rational (sos_A, sos_B) with g(x) = x*A(x) + B(x)."""
    d = len(g) - 1
    assert d % 2 == 1
    m = d // 2
    # Rescale x -> s*y for accurate root finding!
    gf_raw = np.array([float(x) for x in g])
    s_float = (abs(gf_raw[0]) / abs(gf_raw[-1])) ** (1.0 / d)
    exp2 = int(round(np.log2(max(1e-6, s_float))))
    s_q = Fraction(2 ** exp2) if exp2 >= 0 else Fraction(1, 2 ** (-exp2))
    gs = [g[j] * (s_q ** j) / (g[-1] * (s_q ** d)) for j in range(d + 1)]
    gf = np.array([float(x) for x in gs])
    roots = np.roots(gf[::-1])
    real_pos = [-r.real for r in roots if abs(r.imag) < 1e-6]
    if not real_pos or not all(r > 0 for r in real_pos):
        return None
    uhp = [r for r in roots if r.imag >= 1e-6]
    if len(real_pos) + 2 * len(uhp) != d:
        return None
    pr = np.array([1.0])
    for r in real_pos:
        pr = np.convolve(pr, [r, 1.0])
    pr_odd = np.array([pr[k] if k % 2 == 1 else 0.0 for k in range(len(pr))])[1:]
    mc = np.array([1.0])
    for r in uhp:
        mc = np.convolve(mc, [r.real ** 2 + r.imag ** 2, -2 * r.real, 1.0])
    A0_f = np.convolve(pr_odd, mc)
    A0_f = np.pad(A0_f, (0, max(0, 2 * m + 1 - len(A0_f))))[:2 * m + 1]
    # Transform A0 back to unscaled x: A(x) = g[-1] * s^{d-1} * A0(x/s)
    inv_s = Fraction(1) / s_q
    for denom in [10 ** 4, 10 ** 6, 10 ** 9, 10 ** 12]:
        A_y = [Fraction(int(round(x * denom)), denom) for x in A0_f[:-1]] + [Fraction(1)]
        scale_A = g[-1] * (s_q ** (d - 1))
        A_q = [scale_A * A_y[j] * (inv_s ** j) for j in range(2 * m + 1)]
        A_q[-1] = g[-1]
        xA = [Fraction(0)] + A_q
        B_q = poly_sub(g, xA)[:2 * m + 1]
        sos_A = sos_even_poly_exact(A_q)
        if sos_A is None:
            continue
        sos_B = sos_even_poly_exact(B_q)
        if sos_B is None:
            continue
        return sos_A, sos_B
    return None


def solve_lp_interval(n, t_lo, t_hi, K=13, eps_rel=1e-5, max_iters=25):
    alpha = n / 2.0 - 1.0
    u_min = np.pi * t_lo
    v_min = np.pi / t_hi
    u_pts = list(np.concatenate([
        np.linspace(u_min, 16.0, 220),
        np.linspace(16.0, 45.0, 140),
        np.geomspace(45.0, 1200.0, 90)
    ]))
    v_pts = list(np.concatenate([
        np.linspace(v_min, 16.0, 220),
        np.linspace(16.0, 45.0, 140),
        np.geomspace(45.0, 1200.0, 90)
    ]))
    signs = np.array([(-1.0) ** k for k in range(K + 1)])
    u_fine = np.concatenate([
        np.linspace(u_min, 25.0, 4000),
        np.linspace(25.0, 80.0, 1500),
        np.geomspace(80.0, 5000.0, 800)
    ])
    v_fine = np.concatenate([
        np.linspace(v_min, 25.0, 4000),
        np.linspace(25.0, 80.0, 1500),
        np.geomspace(80.0, 5000.0, 800)
    ])
    col_s = np.zeros(K + 1)
    for k in range(K + 1):
        val = max(abs(eval_genlaguerre(k, alpha, 0.0)), abs(eval_genlaguerre(k, alpha, 24.0)) * 0.01)
        col_s[k] = 1.0 / max(1.0, val)

    for _ in range(max_iters):
        ug = np.array(u_pts)
        vg = np.array(v_pts)
        Bp = np.column_stack([col_s[k] * eval_genlaguerre(k, alpha, 2 * ug) for k in range(K + 1)])
        Bq = np.column_stack([col_s[k] * signs[k] * eval_genlaguerre(k, alpha, 2 * vg) for k in range(K + 1)])
        ru = np.max(np.abs(Bp), axis=1)
        rv = np.max(np.abs(Bq), axis=1)
        Bp_n = Bp / ru[:, None]
        Bq_n = Bq / rv[:, None]
        Hu_n = (ug * (ug - (n + 2) / 2.0)) / ru
        b0_p = np.array([col_s[k] * eval_genlaguerre(k, alpha, 0.0) for k in range(K + 1)])
        b0_q = b0_p * signs

        c_obj = b0_p - (t_hi ** (-n / 2.0)) * b0_q
        A_ub = np.vstack([Bp_n, -Bq_n, -b0_q[None, :]])
        b_ub = np.concatenate([Hu_n - eps_rel, -eps_rel * np.ones(len(vg)), [0.0]])
        bounds = [(-1e4, 1e4)] * K + [(1e-8, 1e4)]
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method='highs',
                      options={'primal_feasibility_tolerance': 1e-10, 'dual_feasibility_tolerance': 1e-10})
        if not res.success:
            return None, None
        c_raw = res.x * col_s
        hp_val = u_fine * (u_fine - (n + 2) / 2.0) - eval_poly_lag(c_raw, alpha, u_fine)
        q_val = eval_poly_lag(c_raw * signs, alpha, v_fine)
        if np.min(hp_val) > 0 and np.min(q_val) > 0 and c_raw[-1] > 0:
            return -res.fun, c_raw
        added = 0
        for arr, grid, pts in [(hp_val, u_fine, u_pts), (q_val, v_fine, v_pts)]:
            idx_min = int(np.argmin(arr))
            if arr[idx_min] <= 0:
                pts.append(float(grid[idx_min]))
                added += 1
            loc = np.where((arr[1:-1] <= arr[:-2]) & (arr[1:-1] <= arr[2:]) & (arr[1:-1] <= 0))[0] + 1
            for j in loc[:20]:
                pts.append(float(grid[j]))
                added += 1
        if added == 0:
            return -res.fun, c_raw
    return None, None


def build_exact_entry(n, K, t_lo_q, t_hi_q, u_lo_q, v_lo_q, c_rat, L_mon):
    P = [Fraction(0)] * (K + 1)
    Q = [Fraction(0)] * (K + 1)
    for k in range(K + 1):
        for j, coef in enumerate(L_mon[k]):
            P[j] += c_rat[k] * coef
            Q[j] += ((-1) ** k) * c_rat[k] * coef
    H = [Fraction(0), Fraction(-(n + 2), 2), Fraction(1)] + [Fraction(0)] * (K - 2)
    HP = [H[j] - P[j] for j in range(K + 1)]

    rhp, vhp, lhp = sturm_count_roots_ge(HP, u_lo_q)
    rq, vq, lq = sturm_count_roots_ge(Q, v_lo_q)
    assert rhp == 0 and vhp > 0 and lhp > 0, f"Sturm failed HP: {(rhp, float(vhp), float(lhp))}"
    assert rq == 0 and vq > 0 and lq > 0, f"Sturm failed Q: {(rq, float(vq), float(lq))}"
    assert Q[0] > 0

    g_HP = poly_shift_exact(HP, u_lo_q)
    g_Q = poly_shift_exact(Q, v_lo_q)
    sos_HP = sos_odd_halfline_exact(g_HP)
    sos_Q = sos_odd_halfline_exact(g_Q)
    assert sos_HP is not None, "SOS failed for H-P"
    assert sos_Q is not None, "SOS failed for Q"

    def ser_sos(pair):
        sos_A, sos_B = pair
        return {
            "A": [{"w": frac_to_str(w), "p": [frac_to_str(x) for x in p]} for w, p in sos_A],
            "B": [{"w": frac_to_str(w), "p": [frac_to_str(x) for x in p]} for w, p in sos_B],
        }

    return {
        "n": n,
        "degree": K,
        "t_lo": frac_to_str(t_lo_q),
        "t_hi": frac_to_str(t_hi_q),
        "u_lo": frac_to_str(u_lo_q),
        "v_lo": frac_to_str(v_lo_q),
        "c_laguerre": [frac_to_str(x) for x in c_rat],
        "P0": frac_to_str(P[0]),
        "Q0": frac_to_str(Q[0]),
        "sos_HP_shifted": ser_sos(sos_HP),
        "sos_Q_shifted": ser_sos(sos_Q),
    }


def main():
    # ==================== n = 5 ====================
    print("=== Building exact certificate for n = 5 ===")
    L5 = [laguerre_monomials(k, Fraction(3, 2)) for k in range(6)]
    c5 = [Fraction(-143, 200), Fraction(23, 200), Fraction(7, 50), Fraction(-7, 100), Fraction(3, 200), Fraction(1, 100)]
    # Bounds: pi > 314/100 = 157/50  =>  7/(2*pi) < 350/314 = 175/157 < 1115/1000 = 223/200
    # And 2*pi^2/7 > 2*(314/100)^2/7 = 24649/8750 > 281/100
    # Even simpler: pi_lo = 314159/100000 gives 7/(2*pi) < 111409/100000, and pi/t_hi > 281/100!
    # Wait: using pi_lo = 314/100 = 157/50 directly:
    # t in [1, 7/(2*pi)] subset [1, 175/157]:
    #   u = pi*t >= pi > 157/50 = 3.14
    #   v = pi/t >= 2*pi^2/7 > 2*(157/50)^2/7 = 24649/8750 > 281/100 = 2.81
    entry_n5 = build_exact_entry(
        n=5, K=5,
        t_lo_q=Fraction(1), t_hi_q=Fraction(175, 157),
        u_lo_q=Fraction(157, 50), v_lo_q=Fraction(281, 100),
        c_rat=c5, L_mon=L5
    )
    print(f"n=5 PASS! P(0)={entry_n5['P0']}, Q(0)={entry_n5['Q0']}")

    # ==================== n = 6 ====================
    print("\n=== Building minimal exact rational covering for n = 6 ===")
    # Use pi_lo = 314159/100000 < pi  =>  4/pi < 400000/314159 = 1.2732406... < 5093/4000 = 1.27325
    pi_lo_6 = Fraction(314159, 100000)
    t_end_q = Fraction(5093, 4000)
    L6 = [laguerre_monomials(k, Fraction(2)) for k in range(14)]

    # Greedy binary-search subintervals with K = 13!
    t_cur = Fraction(1)
    entries_n6 = []
    while t_cur < t_end_q:
        # Binary search largest step dt (multiple of 1/10000) that passes BOTH LP and exact Sturm + SOS!
        rem = float(t_end_q - t_cur)
        dt_lo, dt_hi = 0.0, min(0.16, rem)
        best = None
        # Test full remaining interval first
        for trial in range(1):
            t_try_q = min(t_end_q, t_cur + Fraction(int(ceil(dt_hi * 10000)), 10000))
            m, c = solve_lp_interval(6, float(t_cur), float(t_try_q), K=13, eps_rel=1e-5)
            if m is not None and m > 2e-3:
                dt_lo, best = float(t_try_q - t_cur), (t_try_q, m, c)
        if best is None:
            for _ in range(9):
                mid = 0.5 * (dt_lo + dt_hi)
                t_try_q = min(t_end_q, t_cur + Fraction(max(1, int(floor(mid * 10000))), 10000))
                if t_try_q <= t_cur:
                    dt_lo = mid
                    continue
                m, c = solve_lp_interval(6, float(t_cur), float(t_try_q), K=13, eps_rel=1e-5)
                if m is not None and m > 2e-3:
                    dt_lo, best = float(t_try_q - t_cur), (t_try_q, m, c)
                else:
                    dt_hi = mid
        assert best is not None, f"Failed at t={float(t_cur)}"
        t_next_q, m, c = best
        # Try smallest rational denominator for c_rat that passes exact Sturm + SOS!
        u_lo_q = pi_lo_6 * t_cur
        v_lo_q = pi_lo_6 / t_next_q
        built = None
        for denom in [10 ** 5, 10 ** 6, 10 ** 7, 10 ** 8]:
            c_rat = [Fraction(int(round(x * denom)), denom) for x in c]
            try:
                e = build_exact_entry(6, 13, t_cur, t_next_q, u_lo_q, v_lo_q, c_rat, L6)
                # Check exact rational gap Q(0) / t_next_q^3 - P(0) > 0
                q0 = Fraction(e["Q0"])
                p0 = Fraction(e["P0"])
                gap = q0 / (t_next_q ** 3) - p0
                if gap > 0:
                    e["gap_lower_bound"] = frac_to_str(gap)
                    built = (e, denom, float(gap))
                    break
            except AssertionError:
                continue
        assert built is not None, f"Exact Sturm/SOS failed for [{float(t_cur)}, {float(t_next_q)}]"
        e, denom, gap_f = built
        entries_n6.append(e)
        print(f"  n=6 Int {len(entries_n6):2d}: [{frac_to_str(t_cur)} ({float(t_cur):.5f}), "
              f"{frac_to_str(t_next_q)} ({float(t_next_q):.5f})] denom={denom} gap={gap_f:+.5e} -> STURM+SOS PASS!")
        t_cur = t_next_q

    print(f"\nTOTAL n=6 subintervals: {len(entries_n6)} (covering [1, {frac_to_str(t_end_q)}])")

    payload = {
        "description": "Exact rational Laguerre-Fourier Laplacian positivity certificates for general stable lattices in dimensions n=5 and n=6.",
        "pi_bounds_used": {
            "n5_pi_lo": "157/50",
            "n6_pi_lo": "314159/100000",
        },
        "n5": [entry_n5],
        "n6": entries_n6,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(payload, f, indent=2)
    print("Wrote", OUT_JSON, f"({os.path.getsize(OUT_JSON)} bytes)")


if __name__ == "__main__":
    main()
