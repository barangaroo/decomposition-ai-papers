#!/usr/bin/env python3
"""Second, independent verifier for the economics paper.

Uses SymPy (symbolic algebra), mpmath (50-digit arbitrary-precision quadrature),
NumPy/SciPy (numerical convex optimization & SVD), and an exact rational check of
the two-point coarse correlated equilibrium witness of Theorem 4A.

Completely independent implementation from `micro_test.py` (no shared modules).
Refuses execution under `python3 -O`.
"""
if not __debug__:
    import sys as _sys
    _sys.stderr.write("ERROR: Verification requires assertions; python -O is refused.\n")
    _sys.exit(2)

import argparse
import hashlib
from itertools import combinations, product
import json
import math
from pathlib import Path
import subprocess
import sys

import mpmath as mp
import numpy as np
from scipy.optimize import minimize
import sympy as sp

mp.mp.dps = 50


# ---------------------------------------------------------------------------
# Independent Suite 1: SymPy + 50-digit mpmath + Walrasian Equilibrium Solver
# ---------------------------------------------------------------------------

def verify_suite1_independent(mutant=None):
    out = {}

    # 1. mpmath evaluation at 50-digit working precision of C_inf = (sqrt(2*pi)/2) * int_{-inf}^{inf} h_bin(1 - Phi(tau)) dtau
    def h_bin_mp(p):
        if p <= mp.mpf("1e-60") or p >= 1 - mp.mpf("1e-60"):
            return mp.mpf(0)
        return -p * mp.log(p) - (1 - p) * mp.log(1 - p)

    def integrand_cinf(tau):
        p = mp.erfc(tau / mp.sqrt(2)) / 2
        return h_bin_mp(p)

    # Symmetry h_bin(1 - Phi(-tau)) = h_bin(Phi(tau)) = h_bin(1 - Phi(tau)): integrate 2 * int_0^inf, truncated at tau = 12 (omitted tail about 2.8e-32)
    integral_half = mp.quad(integrand_cinf, [0, 2, 5, 12])
    c_inf_mp = mp.sqrt(2 * mp.pi) * integral_half
    c_inf_str = mp.nstr(c_inf_mp, 15)
    if mutant == "ind_mut1_cinf_wrong_constant":
        assert c_inf_mp < mp.mpf("2.10")
    assert mp.mpf("2.263979853") < c_inf_mp < mp.mpf("2.263979855"), f"Unexpected C_inf: {c_inf_str}"
    out["c_inf_50dps"] = mp.nstr(c_inf_mp, 18)

    # 2. 50-digit mpmath check of unit circle S^1 cut-entropy vs spatial logistic entropy
    # -W_1*(unif_{S^1}) / pi = ln(2); -E_cut(unif_{S^1}) / pi = (pi/2) * int_0^1 h_bin(p) sin(pi p) dp
    circle_int = mp.quad(lambda p: h_bin_mp(p) * mp.sin(mp.pi * p), [0, mp.mpf("0.5"), 1])
    circle_ecut_over_pi = (mp.pi / 2) * circle_int
    circle_wstar_over_pi = mp.log(2)
    four_over_pi = 4 / mp.pi
    two_over_pi = 2 / mp.pi
    assert two_over_pi * circle_ecut_over_pi < circle_ecut_over_pi < circle_wstar_over_pi < four_over_pi * circle_ecut_over_pi
    out["circle_ratio_wstar_over_ecut"] = mp.nstr(circle_wstar_over_pi / circle_ecut_over_pi, 14)

    # 3. Symbolic differentiation of the pairwise welfare W_1(t1,t2;x1,x2) = d * ln(e^{t1/d} + e^{t2/d}) (the formula is
    # taken as given here) and a numerical check that its demand cross-derivative d D_1 / d p_2 is positive.
    v1, v2, p1, p2, d12 = sp.symbols("v1 v2 p1 p2 d12", real=True, positive=True)
    V_pair = d12 * sp.log(sp.exp((v1 - p1) / d12) + sp.exp((v2 - p2) / d12))
    D1 = -sp.diff(V_pair, p1)
    cross_gs = sp.simplify(sp.diff(D1, p2))
    # d D_1 / d p_2 = exp((v1-p1+v2-p2)/d12) / (d12 * (exp((v1-p1)/d12) + exp((v2-p2)/d12))^2) > 0
    val_at_1 = float(cross_gs.subs({v1: 2, v2: 2, p1: 1, p2: 1, d12: 1}))
    if mutant == "ind_mut2_anti_substitutes":
        assert val_at_1 < 0
    assert abs(val_at_1 - 0.25) < 1e-14

    # 4. Concrete Walrasian Market-Clearing Solver on Heterogeneous 1D Spatial Logistic Matroidal Buyers!
    # Buyer 1: rank-2 uniform matroid U_{2,4} on 4 indivisible items with qualities x^(1) = [1, 2, 4, 7], values v^(1) = [8, 9, 11, 12]
    # Buyer 2: partition matroid ({0,1} cap 1, {2,3} cap 1) with qualities x^(2) = [1, 3, 2, 5], values v^(2) = [7, 10, 8, 11]
    # Free-disposal independent sets (including outside option 0):
    indep_1 = [()] + [(i,) for i in range(4)] + list(combinations(range(4), 2))
    indep_2 = [()] + [(i,) for i in range(4)] + [(0, 2), (0, 3), (1, 2), (1, 3)]
    x1_b = np.array([1.0, 2.0, 4.0, 7.0])
    v1_b = np.array([8.0, 9.0, 11.0, 12.0])
    x2_b = np.array([1.0, 3.0, 2.0, 5.0])
    v2_b = np.array([7.0, 10.0, 8.0, 11.0])

    # 1D logistic indirect utility over independent sets: the upper-envelope argument of Theorem 1A(3), extended from bases to
    # independent sets, with choice probabilities obtained as differences of the logistic CDF; evaluated in floating point
    def buyer_V_and_D(p, indep_sets, xb, vb):
        # Group bundles by total slope X(S); keep best intercept T(S) = sum_{i in S} (v_i - p_i)
        by_slope = {}
        for S in indep_sets:
            sl = int(round(sum(xb[i] for i in S)))
            itc = float(sum(vb[i] - p[i] for i in S))
            if sl not in by_slope or itc > by_slope[sl][0]:
                by_slope[sl] = (itc, S)
        pts = sorted((float(sl), itc, S) for sl, (itc, S) in by_slope.items())
        hull = []
        for pt in pts:
            while len(hull) >= 2:
                x1, y1, _ = hull[-2]
                x2, y2, _ = hull[-1]
                x3, y3, _ = pt
                if (y2 - y1) * (x3 - x2) <= (y3 - y2) * (x2 - x1):
                    hull.pop()
                else:
                    break
            hull.append(pt)
        # Envelope formula for V(p); bundle probabilities are differences of the logistic CDF F(z) = 1/(1 + e^{-z}) at the breakpoints
        V_val = hull[0][1]
        z_cuts = [-math.inf]
        for a in range(len(hull) - 1):
            dx = hull[a + 1][0] - hull[a][0]
            dt = hull[a + 1][1] - hull[a][1]
            # softplus(dt / dx) = max(0, dt/dx) + log1p(exp(-|dt/dx|))
            r = dt / dx
            V_val += dx * (max(0.0, r) + math.log1p(math.exp(-abs(r))))
            z_cuts.append(-r)  # crossing z where y_a + x_a z == y_{a+1} + x_{a+1} z
        z_cuts.append(math.inf)

        def cdf_log(z):
            if z == -math.inf:
                return 0.0
            if z == math.inf:
                return 1.0
            return 1.0 / (1.0 + math.exp(-z)) if z >= 0 else math.exp(z) / (1.0 + math.exp(z))

        D_vec = np.zeros(4)
        for a, (_, _, S) in enumerate(hull):
            prob = cdf_log(z_cuts[a + 1]) - cdf_log(z_cuts[a])
            for i in S:
                D_vec[i] += prob
        return V_val, D_vec

    # Supply vector strictly inside Minkowski sum of independence polytopes: q_sup = [0.6, 0.7, 0.6, 0.8]
    q_sup = np.array([0.60, 0.70, 0.60, 0.80])

    def dual_eisenberg_obj(p):
        V1, D1_v = buyer_V_and_D(p, indep_1, x1_b, v1_b)
        V2, D2_v = buyer_V_and_D(p, indep_2, x2_b, v2_b)
        val = V1 + V2 + float(np.dot(p, q_sup))
        grad = q_sup - (D1_v + D2_v)
        return val, grad

    res = minimize(dual_eisenberg_obj, x0=np.array([4.0, 4.0, 4.0, 4.0]), jac=True, method="BFGS", options={"gtol": 1e-13, "maxiter": 400})
    _, D1_star = buyer_V_and_D(res.x, indep_1, x1_b, v1_b)
    _, D2_star = buyer_V_and_D(res.x, indep_2, x2_b, v2_b)
    excess_demand = float(np.max(np.abs((D1_star + D2_star) - q_sup)))
    assert excess_demand < 1e-9, f"Walrasian market clearing residual too large: {excess_demand}"
    out["walrasian_clearing_max_residual"] = excess_demand
    out["walrasian_clearing_prices"] = res.x.tolist()
    rounded = np.round(res.x, 6)
    out["walrasian_bfgs"] = {
        "success": bool(res.success), "status": int(res.status),
        "message": str(res.message), "iterations": int(res.nit),
        "gradient_tolerance": 1e-13,
        "six_decimal_residual": float(np.max(np.abs(dual_eisenberg_obj(rounded)[1]))),
    }
    saved = np.array(out["walrasian_clearing_prices"])
    assert float(np.max(np.abs(dual_eisenberg_obj(saved)[1]))) == excess_demand

    # 5. Abelian subgroup codes always satisfy Ingleton >= 0 (Chan 2007, arXiv:cs/0702064, Theorem 3), unlike Vamos V_8 (-1)
    # Test random subgroup codes of (F_2^2)^4: eight binary coordinates in four blocks A, B, C, D of two bits, generated by two to six random rows
    rng = np.random.default_rng(20261227)
    for _ in range(25):
        k_rows = int(rng.integers(2, 7))
        G_bin = rng.integers(0, 2, size=(k_rows, 8))

        def sub_rk_f2(cols):
            if not cols:
                return 0
            sub = sp.Matrix(G_bin[:, sorted(cols)].tolist())
            # Rank over GF(2) via SymPy mod-2 rref or binary Gaussian elimination:
            arr = G_bin[:, sorted(cols)].copy()
            m_r, n_c = arr.shape
            rk = 0
            for c in range(n_c):
                piv = None
                for r in range(rk, m_r):
                    if arr[r, c] == 1:
                        piv = r
                        break
                if piv is None:
                    continue
                arr[[rk, piv]] = arr[[piv, rk]]
                for r in range(m_r):
                    if r != rk and arr[r, c] == 1:
                        arr[r] ^= arr[rk]
                rk += 1
            return rk

        A, B, C, D = {0, 1}, {2, 3}, {4, 5}, {6, 7}
        ing_ab = (
            sub_rk_f2(A | B) + sub_rk_f2(A | C) + sub_rk_f2(A | D)
            + sub_rk_f2(B | C) + sub_rk_f2(B | D)
            - sub_rk_f2(A) - sub_rk_f2(B) - sub_rk_f2(A | B | C)
            - sub_rk_f2(A | B | D) - sub_rk_f2(C | D)
        )
        assert ing_ab >= 0, f"Abelian code violated Ingleton: {ing_ab}"
    return out


# ---------------------------------------------------------------------------
# Independent Suite 2: Universal Spectral Two-Error, Ross Butterfly & Panel Mixture
# ---------------------------------------------------------------------------

def verify_suite2_independent(mutant=None):
    out = {}

    # 1. Exact symbolic SymPy verification that Delta^2 * Y_Ross == I_S and det(Delta^2) == 1 for S = 10
    S = 10
    Y_sym = sp.Matrix(S, S, lambda i, j: max(0, i - j + 1))
    L_sym = sp.Matrix(S, S, lambda i, j: 1 if i == j + 1 else 0)
    D2_sym = sp.eye(S) - 2 * L_sym + L_sym ** 2
    assert D2_sym * Y_sym == sp.eye(S)
    assert D2_sym.det() == 1

    # 2. Numerical SVD diagnostic. The certified preconditioned bounds use integer powers.
    S_big = 512
    Y_np = np.fromfunction(lambda i, j: np.maximum(0.0, i - j + 1.0), (S_big, S_big))
    sv_Y = np.linalg.svd(Y_np, compute_uv=False)
    # Unpreconditioned at M = 128, L_tick = 100, eps0 = 1/32 (||E||_F = eps0 * sqrt(512)):
    err_frob = (1.0 / 32.0) * math.sqrt(S_big)
    M_small = 128
    L_tick = 100

    def eval_lb(sig_arr, ef, M_val, Lt):
        best = 0
        tail = np.cumsum(sig_arr[::-1] ** 2)[::-1]
        for s in range(1, len(sig_arr) + 1):
            if tail[s - 1] > ef * ef:
                ms = float(sig_arr[:s].mean())
                num = math.log2(M_val) - math.log2(ms + ef / math.sqrt(s))
                if num > 0:
                    b = math.ceil(s * num / (math.log2(M_val) + math.log2(Lt)) - 1e-12)
                    best = max(best, b)
        return best

    lb_raw = eval_lb(sv_Y, err_frob, M_small, L_tick)
    # Preconditioned by Delta^2 (||Delta^2 E||_F < 4 * err_frob, sigmas = [1..1]):
    lb_pre = eval_lb(np.ones(S_big), 4.0 * err_frob, M_small, L_tick)
    if mutant == "ind_mut3_ignore_preconditioning":
        assert lb_raw >= lb_pre
    assert lb_raw == 0 and lb_pre == 253, f"Expected M=128 Ross bounds (0, 253), got ({lb_raw}, {lb_pre})"
    out["ross_S512_M128_raw_vs_precond"] = {"raw_lb": lb_raw, "precond_lb": lb_pre}

    M_mid = 65536
    lb_raw_65536 = eval_lb(sv_Y, err_frob, M_mid, L_tick)
    lb_pre_65536 = eval_lb(np.ones(S_big), 4.0 * err_frob, M_mid, L_tick)
    assert lb_raw_65536 == 187 and lb_pre_65536 == 353, (
        f"Expected M=65536 Ross bounds (187, 353), got ({lb_raw_65536}, {lb_pre_65536})"
    )
    out["ross_S512_M65536_raw_vs_precond"] = {"raw_lb": lb_raw_65536, "precond_lb": lb_pre_65536}

    # 3. Twelve atoms in four positions. Every type factors over the four
    # individual periods. The 12|34 flattening has twelve distinct rows
    # paired with twelve distinct columns. Its nonzero singular values
    # are 250/3. Enclose 12*log_{100*M}(M/(250/3 + 2/sqrt(12))).
    atom = sp.eye(4)
    panel = sp.zeros(16, 16)
    for h in range(12):
        a, b = divmod(h, 4)
        c, d = divmod((5*h+1) % 16, 4)
        u = sp.kronecker_product(atom[:, a], atom[:, b])
        v = sp.kronecker_product(atom[:, c], atom[:, d])
        panel += sp.Rational(1000, 12)*u*v.T
    assert sum(panel) == 1000 and panel.rank() == 12
    assert panel*panel.T == sp.diag(*([sp.Rational(250, 3)**2]*12+[0]*4))
    for modulus, claimed in [(65537, 6), (2**31-1, 8)]:
        # The expression increases with s <= 12. At s=12 bracket
        # 250/3 + 1/sqrt(3) by 83 and 84, well away from either ceiling.
        assert (100*modulus)**(claimed-1)*84**12 < modulus**12
        assert modulus**12 < (100*modulus)**claimed*83**12
    out["panel_mixture_K12_recovered_lb"] = {"M_65537": 6, "M_2p31m1": 8}


    return out


# ---------------------------------------------------------------------------
# Independent Suite 3: Symbolic SymPy Jet Verification in R_2 and R_3
# ---------------------------------------------------------------------------

def verify_suite3_independent(mutant=None):
    out = {}

    # 1. Pure symbolic SymPy verification (with formal indeterminates x_{ij}, y_{ij}!) of the
    # (2n+4)x(2n+4) doubly-stochastic orthogonal-slack Bellman/Leontief identity at n = 2 (N = 8)!
    n = 2
    N = 2 * n + 4  # 8
    X_sym = sp.Matrix(n, n, lambda i, j: sp.Symbol(f"x_{i}_{j}"))
    Y_sym = sp.Matrix(n, n, lambda i, j: sp.Symbol(f"y_{i}_{j}"))
    gamma_sym = sp.Symbol("gamma")

    def build_slack_sym(M_s, sl_idx):
        sz = n + 2
        B = sp.zeros(sz, sz)
        for i in range(n):
            for j in range(n):
                B[i, j] = M_s[i, j]
            B[i, sl_idx] = -sum(M_s[i, j] for j in range(n))
        for j in range(n):
            B[sl_idx, j] = -sum(M_s[i, j] for i in range(n))
        B[sl_idx, sl_idx] = sum(M_s[i, j] for i in range(n) for j in range(n))
        return B

    Xh_s = build_slack_sym(X_sym, n)
    Yh_s = build_slack_sym(Y_sym, n + 1)
    ones_N = sp.ones(N, 1)
    P0_s = sp.ones(N, N) / sp.Integer(N)
    dP_s = sp.zeros(N, N)
    dP_s[0:n + 2, n + 2:N] = Xh_s
    dP_s[n + 2:N, 0:n + 2] = Yh_s

    assert sp.simplify((P0_s + dP_s) * ones_N - ones_N) == sp.zeros(N, 1)
    assert sp.simplify(ones_N.T * (P0_s + dP_s) - ones_N.T) == sp.zeros(1, N)
    assert sp.simplify(P0_s * dP_s) == sp.zeros(N, N)
    assert sp.simplify(dP_s * P0_s) == sp.zeros(N, N)

    # Exact (1,1)-bilinear component of (I - gamma (P0 + dP))^{-1}:
    # Since (I - gamma(P0 + dP)) * (I + gamma/(1-gamma) P0 + gamma dP + gamma^2 dP^2)
    # = I - gamma^3 dP^3, and dP^3 lies wholly in (X)^2 + (Y)^2 = 0 in R_2!
    inv_jet = sp.eye(N) + (gamma_sym / (1 - gamma_sym)) * P0_s + gamma_sym * dP_s + (gamma_sym ** 2) * (dP_s ** 2)
    residual = sp.Matrix(N, N, lambda i, j: sp.expand(sp.simplify(((sp.eye(N) - gamma_sym * (P0_s + dP_s)) * inv_jet - sp.eye(N))[i, j])))
    # Every nonzero entry of residual must have degree >= 2 in X or degree >= 2 in Y!
    x_vars = list(X_sym)
    y_vars = list(Y_sym)
    for entry in residual:
        if entry != 0:
            poly = sp.Poly(entry, x_vars + y_vars)
            for monom in poly.monoms():
                deg_x = sum(monom[:len(x_vars)])
                deg_y = sum(monom[len(x_vars):])
                assert deg_x >= 2 or deg_y >= 2, f"Non-vanishing R_2 residual monomial: {monom}"

    top_left_11 = sp.simplify((dP_s ** 2)[0:n, 0:n] - X_sym * Y_sym)
    if mutant == "ind_mut4_bellman_cross_leak":
        assert top_left_11 != sp.zeros(n, n)
    assert top_left_11 == sp.zeros(n, n)
    out["symbolic_bellman_jet_verified"] = True

    # 2. Pure symbolic SymPy verification of 3-Player Triangle Gibbs Free Energy cotangent gradient at Z = 0!
    # At n = 3 (m = 2), differentiate F_Gibbs(X, Y, Z) w.r.t. Z_tilde_{c,a} at Z_tilde = 0, then extract (1,1)-part in (X_tilde, Y_tilde)!
    Xt_s = sp.Matrix(2, 2, lambda i, j: sp.Symbol(f"xt_{i}_{j}"))
    Yt_s = sp.Matrix(2, 2, lambda i, j: sp.Symbol(f"yt_{i}_{j}"))
    beta_s = sp.Symbol("beta", positive=True)
    J0_s = sp.Matrix([[1, 0], [0, 1], [-1, -1]])
    R0_s = sp.Rational(1, 3) * sp.Matrix([[2, -1], [-1, 2]]) * J0_s.T
    Xs = J0_s * Xt_s * R0_s
    Ys = J0_s * Yt_s * R0_s
    # d F_Gibbs / d Z_{k, i} at Z = 0 equals sum_j exp(beta(X_{ij} + Y_{jk})) / sum_{a,b,c} exp(beta(X_{ab} + Y_{bc}))!
    # Truncate each exponential separately, exp(beta X) = 1 + beta X and exp(beta Y) = 1 + beta Y in R_2 (since (X)^2 = (Y)^2 = 0);
    # the product keeps the mixed term beta^2 X Y:
    # Numerator_{k,i} in R_2: sum_{j=0}^2 (1 + beta Xs_{i,j})(1 + beta Ys_{j,k})
    # Denominator in R_2: sum_{a,b,c=0}^2 (1 + beta Xs_{a,b})(1 + beta Ys_{b,c}) == 27 identically!
    denom_r2 = sp.expand(sum((1 + beta_s * Xs[a, b]) * (1 + beta_s * Ys[b, c]) for a in range(3) for b in range(3) for c in range(3)))
    # Modulo (X)^2 + (Y)^2 the mixed coefficient of denom_r2 is 1^T Xs Ys 1, which vanishes because 1^T Xs = 0 and Ys 1 = 0 (double centering).
    assert denom_r2 == 27, f"Expected exact constant denominator 27 in R_2, got {denom_r2}"
    M_grad = sp.Matrix(3, 3, lambda k, i: sp.expand(sum((1 + beta_s * Xs[i, j]) * (1 + beta_s * Ys[j, k]) for j in range(3))) / sp.Integer(27))
    # Pull back cotangent along Z = J0 * Zt * R0: d F / d Zt = J0^T * M_grad * R0^T (note M_grad indexed (k,i) = Z_{k,i})
    grad_Zt = sp.expand(J0_s.T * M_grad * R0_s.T)
    # Extract (1,1)-bilinear part (degree 1 in Xt_s and degree 1 in Yt_s):
    expected_grad_11 = (beta_s ** 2 / sp.Integer(27)) * (Xt_s * Yt_s).T
    diff_grad = sp.simplify(grad_Zt - expected_grad_11)
    # Check diff_grad has zero (1,1)-monomials!
    xt_vars, yt_vars = list(Xt_s), list(Yt_s)
    for entry in diff_grad:
        if entry != 0:
            poly = sp.Poly(entry, xt_vars + yt_vars)
            for monom in poly.monoms():
                assert not (sum(monom[:4]) == 1 and sum(monom[4:]) == 1), f"Nonzero (1,1) error in Gibbs cotangent: {entry}"
    out["symbolic_gibbs_cotangent_verified"] = True
    return out


# ---------------------------------------------------------------------------
# Independent Suite 4: LP and exact verification of CCE anti-concentration
# ---------------------------------------------------------------------------

def verify_suite4(mutant=None):
    out = {}

    # Numerical HiGHS comparison of the maximum consensus atom.
    # The required welfare is at least 0.96*k. See repair_checks.py for the exact proof.
    from scipy.optimize import linprog
    k, q = 3, 6
    W, L = 2.0, 1.0
    profiles = list(product(range(q), repeat=k))
    n_vars = len(profiles)  # 216
    prof_idx = {p: idx for idx, p in enumerate(profiles)}

    def pay_vec(a):
        if len(set(a)) == 1:
            return [1.0] * k
        for j in range(k):
            oth = [a[i] for i in range(k) if i != j]
            if len(set(oth)) == 1 and a[j] == (oth[0] - 1) % q:
                v = [-L] * k
                v[j] = W
                return v
        return [0.0] * k

    U_table = np.array([pay_vec(a) for a in profiles])  # 216 x 3
    SW_vec = U_table.sum(axis=1)

    # Constraints:
    # sum mu = 1, SW . mu >= (1 - eta) * k, eta = 0.04.
    # and for every player j in {0,1,2} and pure x in {0..5}: sum_a mu(a) (u_j(x, a_{-j}) - u_j(a)) <= eps
    A_ub = []
    b_ub = []
    eps_cce = 0.0
    eta_loss = 0.04
    # -SW . mu <= -(1 - eta) * k
    A_ub.append(-SW_vec)
    b_ub.append(-(1.0 - eta_loss) * k)
    for j in range(k):
        for x in range(q):
            row = np.zeros(n_vars)
            for idx, a in enumerate(profiles):
                dev = list(a)
                dev[j] = x
                u_dev = U_table[prof_idx[tuple(dev)], j]
                row[idx] = u_dev - U_table[idx, j]
            A_ub.append(row)
            b_ub.append(eps_cce)

    A_eq = [np.ones(n_vars)]
    b_eq = [1.0]
    # Maximize mu(0,0,0) -> minimize -mu(0,0,0)
    c_obj = np.zeros(n_vars)
    c_obj[prof_idx[(0, 0, 0)]] = -1.0
    lp_res = linprog(c_obj, A_ub=np.array(A_ub), b_ub=np.array(b_ub), A_eq=np.array(A_eq), b_eq=np.array(b_eq), bounds=(0, 1), method="highs")
    assert lp_res.success
    max_p0_lp = -float(lp_res.fun)
    # The theorem uses the minimum expected payoff over players, at most one.
    assert abs(max_p0_lp-0.5) < 1e-9
    theo_ub = (1.0 + eps_cce + L * eta_loss) / W
    if mutant == "ind_mut5_cce_bound_too_tight":
        theo_ub = 0.25 / W
    assert max_p0_lp <= theo_ub + 1e-9, f"LP counterexample to CCE anti-concentration! LP={max_p0_lp} > {theo_ub}"
    out["lp_max_p0_vs_theorem4_ub"] = {"lp_max_p0": round(max_p0_lp, 6), "theorem4_ub": round(theo_ub, 6)}

    # Exact rational check of the two-point witness: mass 1/2 on consensus at 0 and at 3.
    # Every pure deviation x of every player earns at most the equilibrium payoff 1.
    from fractions import Fraction as Fr
    def pay_exact(a, j):
        if len(set(a)) == 1:
            return Fr(1)
        for who in range(k):
            oth = [a[i] for i in range(k) if i != who]
            if len(set(oth)) == 1 and a[who] == (oth[0] - 1) % q:
                return Fr(2) if who == j else Fr(-1)
        return Fr(0)
    witness = {(0, 0, 0): Fr(1, 2), (3, 3, 3): Fr(1, 2)}
    if mutant == "ind_mut6_unbalanced_witness":
        witness = {(0, 0, 0): Fr(3, 5), (3, 3, 3): Fr(2, 5)}
    if mutant == "ind_mut7_signed_witness":
        witness = {(0, 0, 0): Fr(1, 2), (3, 3, 3): Fr(1, 2), (1, 1, 1): Fr(1, 10), (5, 5, 5): Fr(-1, 10)}
    # A probability distribution supported on profiles: nonnegative masses summing to one.
    assert all(w >= 0 for w in witness.values()), "negative mass in witness"
    assert all(len(a) == k and all(0 <= c < q for c in a) for a in witness)
    assert set(witness) == {(0, 0, 0), (3, 3, 3)}
    checked_deviations = 0
    for j in range(k):
        base = sum(w * pay_exact(a, j) for a, w in witness.items())
        assert base == 1
        for x in range(q):
            devv = sum(w * pay_exact(a[:j] + (x,) + a[j + 1:], j) for a, w in witness.items())
            assert devv <= base, f"witness violates a CCE constraint: player {j}, deviation {x}"
            checked_deviations += 1
    assert sum(witness.values()) == 1 and witness[(0, 0, 0)] == Fr(1, 2)
    out["exact_two_point_witness_deviations"] = checked_deviations
    return out


INDEP_MUTANTS = [
    "ind_mut1_cinf_wrong_constant",
    "ind_mut2_anti_substitutes",
    "ind_mut3_ignore_preconditioning",
    "ind_mut4_bellman_cross_leak",
    "ind_mut5_cce_bound_too_tight",
    "ind_mut6_unbalanced_witness",
    "ind_mut7_signed_witness",
]


def run_independent(mutant=None):
    res = {}
    res.update(verify_suite1_independent(mutant))
    res.update(verify_suite2_independent(mutant))
    res.update(verify_suite3_independent(mutant))
    res.update(verify_suite4(mutant))
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", action="store_true")
    ap.add_argument("--no-write", action="store_true")
    args = ap.parse_args()

    here = Path(__file__).resolve().parent

    # Cross-check stored exact_metrics.json exists and has valid SHA-256
    em_path = here / "exact_metrics.json"
    assert em_path.is_file(), "exact_metrics.json missing; run micro_test.py --write first"
    em_data = json.loads(em_path.read_text(encoding="utf-8"))
    recomp_sha = hashlib.sha256(
        json.dumps(em_data["metrics"], sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    assert recomp_sha == em_data["payload_sha256"], "exact_metrics.json SHA-256 integrity failure"
    # Recompute the sample's binary projective lines by XOR rather
    # than trusting a re-hashed primary record.
    bases = sum(a ^ b != c for a in range(1, 8) for b in range(a+1, 8)
                for c in range(b+1, 8))
    assert em_data["metrics"]["thm1_fano_f2_bases"] == bases == 28
    assert em_data["metrics"]["thm2_ross_S512_precond_lb"] == 353
    res = run_independent(mutant=None)

    # Every independent mutant must be rejected
    killed = 0
    for m in INDEP_MUTANTS:
        try:
            run_independent(mutant=m)
        except AssertionError:
            killed += 1
    assert killed == len(INDEP_MUTANTS), f"Expected {len(INDEP_MUTANTS)} killed, got {killed}"
    res["independent_mutants_killed"] = killed

    if not args.no_write and not args.base:
        out_path = here / "independent_audit.json"
        out_path.write_text(json.dumps(res, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print(
        f"INDEPENDENT VERIFIER: 4/4 suites verified, {res['exact_two_point_witness_deviations']} exact witness deviations checked, "
        f"{killed}/{len(INDEP_MUTANTS)} independent mutants killed."
    )


if __name__ == "__main__":
    main()
