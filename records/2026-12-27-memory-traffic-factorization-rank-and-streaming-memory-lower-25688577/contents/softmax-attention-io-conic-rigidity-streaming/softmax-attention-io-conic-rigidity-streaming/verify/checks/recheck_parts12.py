#!/usr/bin/env python3
"""Independent recomputation and boundary checks for Parts I and II of
`softmax-attention-io-conic-rigidity-streaming`.

Tests:
  1. Independent recomputation of all Part I & Part II constants, tables, and
     algebraic identities (symbolically with sympy or in exact Fractions; numerical constants in 60-digit mpmath,
     which is high-precision floating point, not exact arithmetic).
  2. Adversarial counterexample tests attempting to break stated claims, edge cases,
     crossovers, and missing hypotheses across Parts I and II.
"""
from __future__ import annotations

import sys

if not __debug__:
    sys.stderr.write("REFUSED: recheck_parts12.py requires assertions (do not run with -O).\n")
    sys.exit(2)

import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import sympy as sp

mp.mp.dps = 60

VERIFY_DIR = Path(__file__).resolve().parents[1]
METRICS = json.loads((VERIFY_DIR / "exact_metrics.json").read_text())


def r_(x, nd: int) -> str:
    """Round-half-even of an mpmath value or Fraction to nd decimals (via Decimal)."""
    from decimal import Decimal, ROUND_HALF_EVEN
    if isinstance(x, Fraction):
        d = Decimal(x.numerator) / Decimal(x.denominator)
    else:
        d = Decimal(mp.nstr(mp.mpf(x), 45, min_fixed=-mp.inf, max_fixed=mp.inf))
    return f"{d.quantize(Decimal(1).scaleb(-nd), rounding=ROUND_HALF_EVEN):.{nd}f}"


IV = mp.iv
IV.dps = 50


def ln_R_star(B, d: int) -> mp.mpf:
    """ln R_* of Theorem II.4A, from its definition: the bound of Theorem II.2A(1), (delta/2) exp(kappa_d sqrt d), at
    average row-l1 tolerance 0.018 (eps = 0.009 there), delta = 0.01, u = 1.26 (60-digit mpmath, numerical)."""
    B_, u_, eps_, dl_ = mp.mpf(B), mp.mpf("1.26"), mp.mpf("0.009"), mp.mpf("0.01")
    c_h = (1 + 2 * eps_) / (1 - mp.exp(-u_ ** 2 / 2) - dl_ - 10 * eps_)
    kappa_d = (mp.sqrt(d) * mp.tanh(B_ ** 2 / mp.sqrt(d)) - u_) / 2 - mp.sqrt(mp.log(c_h) / 2)
    return mp.log(dl_ / 2) + kappa_d * mp.sqrt(d)


def iv_tanh(x):
    e2 = IV.exp(2 * x)
    return (e2 - 1) / (e2 + 1)


def iv_cosh(x):
    return (IV.exp(x) + IV.exp(-x)) / 2


def iv_rank_lower_bound(rows):
    """Certified lower bound on the rank of a matrix of mpmath intervals: float partial pivoting chooses the
    pivots, then interval elimination must keep every pivot interval away from 0."""
    A = [[x for x in r] for r in rows]
    R, C = len(A), len(A[0])
    rk, col = 0, 0
    while rk < R and col < C:
        p = max(range(rk, R), key=lambda i: abs(float(mp.mpf(A[i][col].mid))))
        if not (A[p][col].a > 0 or A[p][col].b < 0):
            col += 1
            continue
        A[rk], A[p] = A[p], A[rk]
        for i in range(rk + 1, R):
            f = A[i][col] / A[rk][col]
            A[i] = [A[i][j] - f * A[rk][j] for j in range(C)]
        rk += 1
        col += 1
    return rk


def header(title: str) -> None:
    print(f"\n=== {title} ===")


# ---------------------------------------------------------------------------
# 1. PART I: Adversarial Counterexamples & Edge Cases
# ---------------------------------------------------------------------------

def audit_part1_counterexamples() -> dict:
    header("PART I: BOUNDARY CASES")
    findings = {}
    C_gen = mp.mpf(16) / (mp.mpf(864) ** (mp.mpf(3) / 8))
    assert abs(C_gen - mp.mpf(METRICS["part1_analytic_jet"]["C_gen"])) < mp.mpf("1e-9")

    # CE-1a: Theorem I.1(1) crossover claim at N = d (finite d factor (1 - 1/d)^(3/4) dropped)
    # Claim: exceeds 4Nd whenever d/sqrt(M) > 99.365194 at N=d (M < d^2/9873.442).
    N, d, M = 100, 100, 1
    u = d / math.sqrt(M)
    lb_thm1_1 = C_gen * (N // d) * (mp.mpf(d * d * (d - 1)) ** (mp.mpf(3) / 4)) / (mp.mpf(M) ** (mp.mpf(1) / 8)) - 16 * M
    floor_4Nd = 4 * N * d
    assert u > 99.365194 and M < d * d / 9873.442
    assert lb_thm1_1 < floor_4Nd, "Expected counterexample at N=d=100, M=1"
    print(f"[BOUNDARY B-1a] Thm I.1(1) at N=d=100, M=1: d/sqrt(M)={u:.1f} > 99.365194, "
          f"yet LB={float(lb_thm1_1):.2f} < 4Nd={floor_4Nd} (ratio={float(lb_thm1_1)/floor_4Nd:.6f})")

    # Even for N/d -> inf at fixed d=100, M=1:
    asymp_ratio_d100 = C_gen * (mp.mpf(100 * 100 * 99) ** (mp.mpf(3) / 4)) / (4 * 100 * 100)
    assert asymp_ratio_d100 < 1
    print(f"[BOUNDARY B-1b] Thm I.1(1) as N/d -> inf with fixed d=100, M=1: "
          f"d/sqrt(M)=100 > 99.204335, yet lim LB/(4Nd)={float(asymp_ratio_d100):.6f} < 1")

    # CE-1c: Non-divisible N = 2d - 1 at large d = 10000, M = 10000 (d/sqrt(M) = 100 > 99.37)
    d2, M2, N2 = 10000, 10000, 19999
    lb2 = C_gen * (N2 // d2) * (mp.mpf(d2 * d2 * (d2 - 1)) ** (mp.mpf(3) / 4)) / (mp.mpf(M2) ** (mp.mpf(1) / 8)) - 16 * M2
    floor2 = 4 * N2 * d2
    assert d2 / math.sqrt(M2) > 99.365194 and M2 < d2 * d2 / 9874
    assert lb2 < floor2
    print(f"[BOUNDARY B-1c] Thm I.1(1) at N=19999, d=10000, M=10000: d/sqrt(M)=100 > 99.365194, "
          f"yet floor(N/d)=1 => LB={float(lb2):.2f} < 4Nd={floor2} (ratio={float(lb2)/floor2:.4f})")

    # CE-1d: the square-attention 3d^2 cutoff.  LB - 3d^2 = d^2 (C u^{1/4} - 16/u^2 - 3) with u = d/sqrt(M), so the
    # cutoff is the root u0 = 32.0460264...; the earlier printed value 32.046026 lies below it.
    f3 = lambda uu: C_gen * uu ** (mp.mpf(1) / 4) - 16 / uu ** 2 - 3
    u0 = mp.findroot(f3, mp.mpf("32.046"))
    assert mp.mpf("32.046026") < u0 < mp.mpf("32.046027") and f3(mp.mpf("32.046027")) > 0
    d3, M3 = 56010, 3054800
    lb3 = C_gen * mp.mpf(d3) ** (mp.mpf(9) / 4) / mp.mpf(M3) ** (mp.mpf(1) / 8) - 16 * M3
    assert d3 / mp.sqrt(M3) > mp.mpf("32.046026") and lb3 < 3 * d3 * d3
    print(f"[BOUNDARY B-1d] Thm I.1(2) at d={d3}, M={M3}: d/sqrt(M)={mp.nstr(d3 / mp.sqrt(M3), 12)} > 32.046026, yet "
          f"LB - 3d^2 = {mp.nstr(lb3 - 3 * d3 * d3, 8)} < 0; root u0 = {mp.nstr(u0, 12)}, so the sufficient cutoff is 32.046027.")
    # CE-1e: necessary condition for beating 4Nd at every N, d: C u^{1/4} > 4, i.e. M < 2 d^2 / 3^9 = d^2 / 9841.5.
    assert abs((4 / C_gen) ** 8 - mp.mpf("9841.5")) < mp.mpf("1e-40")
    print("[BOUNDARY B-1e] necessary condition for exceeding 4Nd: M < (C_gen/4)^8 d^2 = d^2/9841.5 exactly; "
          "B-1c shows it is not sufficient.")

    # Exact threshold of d at M=1 where N=d actually beats 4d^2:
    d_min_M1 = next(
        dd for dd in range(100, 110)
        if C_gen * (mp.mpf(dd * dd * (dd - 1)) ** (mp.mpf(3) / 4)) - 16 > 4 * dd * dd
    )
    print(f"  -> True minimum d for N=d, M=1 to beat 4d^2 is d = {d_min_M1} (not d = 100).")
    findings["ce1_thm1_crossovers"] = {
        "N100_d100_M1_lb": round(float(lb_thm1_1), 2),
        "N100_d100_M1_4Nd": floor_4Nd,
        "asymp_ratio_d100_M1": round(float(asymp_ratio_d100), 6),
        "N19999_d10000_M10000_ratio": round(float(lb2) / floor2, 4),
        "d_min_at_M1": d_min_M1,
    }

    # B-2: order-(2,1) jets (a contrast to Proposition I.3(2), which concerns order (2,2)).  In
    # R_{2,1} = Q[X1,X2,X3,Y1,Y2,Y3]/((X)^3 + (Y)^2) the (2,1)-part lives in Sym^2(X) x Y, of dimension 6 * 3 = 18.
    # For one generator w1 the span W21 + U2*V1 + W11*U1 + U1^2*V1 has dimension 4, and three sampled polynomials of w1
    # stay inside it; with two generators the analogous span has dimension below 18 and three sampled polynomials of
    # (w1, w2) stay inside it.  This is a finite sample of polynomials, not a proof of closure under all operations.
    x1, x2, x3, y1, y2, y3 = sp.symbols("x1 x2 x3 y1 y2 y3")
    def trunc_21(expr):
        poly = sp.Poly(sp.expand(expr), x1, x2, x3, y1, y2, y3)
        res = sp.Integer(0)
        for (a1, a2, a3, b1, b2, b3), coeff in poly.terms():
            if (a1 + a2 + a3) <= 2 and (b1 + b2 + b3) <= 1:
                res += coeff * (x1**a1) * (x2**a2) * (x3**a3) * (y1**b1) * (y2**b2) * (y3**b3)
        return sp.expand(res)

    def comp_21(expr, dx, dy):
        poly = sp.Poly(sp.expand(expr), x1, x2, x3, y1, y2, y3)
        res = sp.Integer(0)
        for (a1, a2, a3, b1, b2, b3), coeff in poly.terms():
            if (a1 + a2 + a3) == dx and (b1 + b2 + b3) == dy:
                res += coeff * (x1**a1) * (x2**a2) * (x3**a3) * (y1**b1) * (y2**b2) * (y3**b3)
        return sp.expand(res)

    w1 = (2 + (x1 - 3*x2 + 2*x3) + (2*y1 + y2 - y3)
          + (x1**2 + 4*x1*x2 - x2*x3 + 3*x3**2)
          + (3*x1*y1 - x1*y2 + 2*x2*y3 + 5*x3*y1 - x3*y2)
          + (x1**2*y1 - 2*x1*x2*y2 + 3*x2*x3*y3))
    w2 = (-1 + (2*x1 + x2 - x3) + (-y1 + 3*y2 + 2*y3)
          + (-2*x1**2 + x1*x3 + 3*x2**2)
          + (-x1*y1 + 4*x2*y2 + x3*y3)
          + (4*x1**2*y2 + x1*x3*y1 - x2**2*y3))
    gens = [w1, w2]
    U1 = [comp_21(g, 1, 0) for g in gens]
    V1 = [comp_21(g, 0, 1) for g in gens]
    U2 = [comp_21(g, 2, 0) for g in gens]
    W11 = [comp_21(g, 1, 1) for g in gens]
    W21 = [comp_21(g, 2, 1) for g in gens]

    mon_x2 = [x1**2, x1*x2, x1*x3, x2**2, x2*x3, x3**2]
    mon_y1 = [y1, y2, y3]
    mon21 = [mx * my for mx in mon_x2 for my in mon_y1]  # 18 monomials
    def vec21(expr):
        poly = sp.Poly(sp.expand(expr), x1, x2, x3, y1, y2, y3)
        return [poly.coeff_monomial(m) for m in mon21]

    # Test with 1 generator (proper subspace dim <= 4 < 18) AND 2 generators (dim <= 14 < 18):
    allowed_1 = [W21[0], U2[0]*V1[0], W11[0]*U1[0], U1[0]*U1[0]*V1[0]]
    B21_1 = sp.Matrix([vec21(e) for e in allowed_1])
    rk1 = B21_1.rank()
    assert rk1 == 4 < 18
    for test_expr in [trunc_21(w1**2), trunc_21(w1**3), trunc_21(w1**4 - 5*w1**2 + 7*w1)]:
        v = vec21(comp_21(test_expr, 2, 1))
        assert sp.Matrix(B21_1.tolist() + [v]).rank() == rk1

    allowed_2 = (
        W21
        + [u2 * v1 for u2 in U2 for v1 in V1]
        + [w11 * u1 for w11 in W11 for u1 in U1]
        + [u1a * u1b * v1 for u1a in U1 for u1b in U1 for v1 in V1]
    )
    B21_2 = sp.Matrix([vec21(e) for e in allowed_2])
    rk2 = B21_2.rank()
    assert rk2 < 18
    for test_expr in [trunc_21(w1 * w2), trunc_21(w1**2 * w2), trunc_21((w1 + 2*w2)**3)]:
        v = vec21(comp_21(test_expr, 2, 1))
        assert sp.Matrix(B21_2.tolist() + [v]).rank() == rk2
    print("[BOUNDARY B-2] Prop I.3(2) contrast at order (2,1): for the sampled polynomials (three of w1, three of (w1, w2)) "
          f"the (2,1)-parts stay in the proper span (1-gen dim={rk1}/18, 2-gen dim={rk2}/18); a finite sample, not a closure proof.")
    findings["ce2_order21_closed"] = {"dim_1gen": int(rk1), "dim_2gen": int(rk2), "ambient_dim": 18}

    # B-3: Proposition I.3(1) for the split (X, Y) = (K, V) with Q fixed (one of the three splits it covers).
    # The (1,1)-jet tensor is T[(j,a),(j',r),(i,r')] = beta q_{i,a} P_{i,j'} (delta_{j j'} - P_{i,j}) delta_{r r'};
    # the proof writes it as N same-index slices (j = j', each of rank <= d^2) plus N output-row terms (each of
    # rank <= d).  60-digit check at a random rational base point that the two pieces add up to T entry by entry.
    import random as _random
    rngq = _random.Random(42)
    N_b, d_b = 6, 2
    beta_b = mp.mpf(1)
    Q0 = [[mp.mpf(rngq.randint(-9, 9)) / 7 for _ in range(d_b)] for _ in range(N_b)]
    K0 = [[mp.mpf(rngq.randint(-9, 9)) / 7 for _ in range(d_b)] for _ in range(N_b)]
    E0 = [[mp.exp(beta_b * mp.fsum(Q0[i][a] * K0[j][a] for a in range(d_b))) for j in range(N_b)] for i in range(N_b)]
    P0 = [[E0[i][j] / mp.fsum(E0[i]) for j in range(N_b)] for i in range(N_b)]
    max_diff = mp.mpf(0)
    for i in range(N_b):
        for rr in range(d_b):
            for j in range(N_b):
                for a in range(d_b):
                    for jp in range(N_b):
                        for r in range(d_b):
                            full = beta_b * Q0[i][a] * P0[i][jp] * ((1 if j == jp else 0) - P0[i][j]) * (1 if r == rr else 0)
                            slice_part = (beta_b * Q0[i][a] * P0[i][j] * (1 if r == rr else 0)) if j == jp else 0
                            row_part = -beta_b * Q0[i][a] * P0[i][j] * P0[i][jp] * (1 if r == rr else 0)
                            max_diff = max(max_diff, abs(full - slice_part - row_part))
    assert max_diff < mp.mpf("1e-50")
    rank_bound = N_b * d_b * d_b + N_b * d_b
    assert rank_bound <= 2 * N_b * d_b * d_b
    print(f"[CHECK B-3] Prop I.3(1), split (K, V) with Q fixed, N={N_b}, d={d_b}: the jet tensor equals the sum of the "
          f"{N_b} same-index slices (rank <= d^2 each) and {N_b} output-row terms (rank <= d each) of the proof "
          f"(max entry difference {mp.nstr(max_diff, 3)} at 60 digits), so its tensor rank is <= Nd^2 + Nd = {rank_bound} "
          f"<= 2Nd^2 = {2 * N_b * d_b * d_b}.")
    findings["ce3_propI3_KV_split_decomposition"] = {"N": N_b, "d": d_b, "rank_bound": rank_bound,
                                                     "two_N_d2": 2 * N_b * d_b * d_b}

    # B-4: Theorem I.1(3) with a leftover token (r = N - md = 1) needs the base-point denominator Z_c to be nonzero.
    # Example: d = 2, m = 2, r = 1, t_0 = 1, t_1 = 2, beta = tau = 1 and the smooth kernel
    # kappa(u) = e^u - c0 e^{-10 u^2}, with c0 = (2e + 2e^2 + 1)/(1 + 2e^{-10} + 2e^{-40}) ~ 21.21 chosen so that
    # Z_0 = 2(kappa(1) + kappa(2)) + kappa(0) = 0, while kappa(1), kappa(2), kappa(4) > 0, kappa' > 0 at 1, 2, 4 and
    # det([kappa'(1), kappa'(2); kappa'(2), kappa'(4)]) != 0.  The normalized attention is undefined at this base point.
    c0_bad = (2 * mp.e + 2 * mp.exp(2) + 1) / (1 + 2 * mp.exp(-10) + 2 * mp.exp(-40))
    kap = lambda u: mp.exp(u) - c0_bad * mp.exp(-10 * u * u)
    kap_p = lambda u: mp.exp(u) + 20 * u * c0_bad * mp.exp(-10 * u * u)
    Z0_bad = 2 * (kap(1) + kap(2)) + 1 * kap(0)
    assert kap(1) > mp.mpf("2.7") and kap(2) > mp.mpf("7.3") and kap(4) > 54
    assert kap_p(1) > 0 and kap_p(2) > 0 and kap_p(4) > 0
    assert abs(kap_p(1) * kap_p(4) - kap_p(2) ** 2) > 10
    assert abs(Z0_bad) < mp.mpf("1e-50")
    print(f"[BOUNDARY B-4] Thm I.1(3) with r=1 leftover token & smooth kappa(u)=e^u - c0*e^(-10u^2): "
          f"all kappa(t_c t_c')>0, kappa'>0, det!=0, yet c0 is chosen so that Z_0 = 0 exactly (|computed Z_0| < 1e-50 at "
          f"60 digits, rounding only): the base-point denominator vanishes and the normalized attention is undefined there, "
          f"so the condition Z_c != 0 cannot be dropped (this example concerns nonvanishing only, not the sign of Z_c).")
    findings["ce4_thm1_3_zero_denom"] = {"c0": r_(c0_bad, 6), "abs_Z0_below": "1e-50", "kap1": r_(kap(1), 4)}

    # Also check invertibility of M_{c,c'} for claimed examples (exp, e^{-u^2}, Cauchy, softplus, sigmoid, GELU) at m=4
    def gelu_p(u):
        return mp.mpf("0.5") * (1 + mp.erf(u / mp.sqrt(2))) + (u / mp.sqrt(2 * mp.pi)) * mp.exp(-u * u / 2)

    kernels = {
        "exp": lambda u: mp.exp(u),
        "gauss_dot_e_neg_u2": lambda u: -2 * u * mp.exp(-u * u),
        "cauchy_1_over_1_plus_u2": lambda u: -2 * u / ((1 + u * u) ** 2),
        "softplus": lambda u: 1 / (1 + mp.exp(-u)),
        "sigmoid": lambda u: mp.exp(-u) / ((1 + mp.exp(-u)) ** 2),
        "gelu": gelu_p,
    }
    ts = [mp.mpf("0.3"), mp.mpf("0.7"), mp.mpf("1.1"), mp.mpf("1.5")]
    kern_dets = {}
    for name, kp in kernels.items():
        det_v = mp.det(mp.matrix([[kp(t1 * t2) for t2 in ts] for t1 in ts]))
        assert abs(det_v) > mp.mpf("1e-20"), f"Kernel {name} singular at m=4"      # 60-digit arithmetic
        kern_dets[name] = det_v
    print(f"  -> Sanity: all 6 named kernels give nonsingular 4x4 kappa'(t_c t_c') (dets: "
          + ", ".join(f"{k}={mp.nstr(v, 3)}" for k, v in kern_dets.items()) + ") [the paper's Cauchy-Binet argument covers every m; m = 1..5 is checked below].")
    findings["thm1_3_kernel_dets_m4"] = {k: mp.nstr(v, 4) for k, v in kern_dets.items()}

    # Independent verification of Tables 2 and 3 of the paper (Theorems I.1 and I.2) from scratch: the parameter
    # triples are fixed here (not read from the metrics), and every printed column is recomputed and compared.
    T2_PARAMS = [(4096, 4096, 1024), (16384, 4096, 1024), (65536, 4096, 1024),
                 (16384, 16384, 16384), (65536, 16384, 16384), (262144, 16384, 16384)]
    T3_PARAMS = [(4096, 64, 4096), (16384, 64, 16384), (65536, 64, 16384),
                 (16384, 128, 16384), (16384, 128, 65536), (65536, 128, 65536)]
    assert [(r["N"], r["d"], r["M"]) for r in METRICS["part1_analytic_jet"]["table_thm1"]] == T2_PARAMS
    assert [(r["N"], r["d"], r["M"]) for r in METRICS["part1_analytic_jet"]["table_thm2"]] == T3_PARAMS
    for row in METRICS["part1_analytic_jet"]["table_thm1"]:
        Nv, dv, Mv = row["N"], row["d"], row["M"]
        sqM = math.isqrt(Mv)
        assert sqM * sqM == Mv
        assert r_(Fraction(dv, sqM), 1) == row["d_over_sqrtM"]
        assert row["floor_4Nd"] == 4 * Nv * dv
        lb = C_gen * (Nv // dv) * (mp.mpf(dv * dv * (dv - 1)) ** (mp.mpf(3) / 4)) / (mp.mpf(Mv) ** (mp.mpf(1) / 8)) - 16 * Mv
        assert r_(lb, 2) == row["thm1_lb_norm"]
        assert r_(lb / (4 * Nv * dv), 4) == row["ratio_over_4Nd"]
        assert r_(Fraction(Nv * (Nv - 1), 4 * Mv) - Mv, 2) == row["mausberg_nn1_over_4M_minus_M"]
        assert r_((Fraction(Nv * dv) + Fraction(Nv * Nv, Mv)) / 32, 2) == row["mausberg_thm11"]
    for row in METRICS["part1_analytic_jet"]["table_thm2"]:
        Nv, dv, Mv = row["N"], row["d"], row["M"]
        sv = min(Nv, dv * dv)
        lb = Fraction(Nv * (Nv - 1) * sv, 2 * Mv) - 2 * Mv
        assert lb == row["thm2_lb"] and row["floor_6Nd"] == 6 * Nv * dv
        assert r_(lb / (6 * Nv * dv), 2) == row["ratio_over_6Nd"]
        assert row["s_min_N_d2"] == sv
        assert r_(Fraction(Mv, dv * dv), 1) == row["M_over_d2"]
        assert r_(Fraction(Nv * (Nv - 1), 2 * Mv) - 2 * Mv, 2) == row["std_1simp_lb"]
    print("  -> Tables 2 and 3 of the paper independently confirmed digit-for-digit (every column recomputed from fixed parameters).")
    return findings


# ---------------------------------------------------------------------------
# 2. PART II: Adversarial Counterexamples & Edge Cases
# ---------------------------------------------------------------------------

def audit_part2_counterexamples() -> dict:
    header("PART II: BOUNDARY CASES")
    findings = {}

    # CE-5: the ORIGINAL Theorem II.2C(2) (now withdrawn) is false.  Take beta = ln 3 (t = 0.8), delta = 1.799998,
    # eps = 0.01, d = 100000: h0 = h2((1 - t + delta)/2) = h2(0.999999).  The degree-k squared Walsh truncation with
    # k = 0.21 d has row-l1 error <= 2 sqrt(P(Bin(d, 0.2) > 0.21 d)) <= 2 sqrt(exp(-2 (0.01)^2 d)) = 2 exp(-(0.01)^2 d)
    # (Theorem II.2B and Hoeffding) and rank <= 2^{h2(0.42) d} (products of characters of degree <= k have degree
    # <= 2k = 0.42 d), below the claimed 2^{(1 - 2 h0) d}.  The revised statement (Shannon coding) gives the exponent
    # 1 - h2(p), p = (1 - tanh beta)/2, for every fixed beta > 0 and eps < 1.
    def h2_m(p):
        return -p * mp.log(p, 2) - (1 - p) * mp.log(1 - p, 2)
    d_ce, t_ce, delta_ce = 100000, mp.mpf("0.8"), mp.mpf("1.799998")
    assert abs(mp.tanh(mp.log(3)) - t_ce) < mp.mpf("1e-50")
    h0_ce = h2_m((1 - t_ce + delta_ce) / 2)
    # Theorem II.2B: row-l1 error <= 2 sqrt(P(Bin(d, s^2/(1+s^2)) > k)); Hoeffding P(Bin(d, 0.2) > 0.21 d) <= e^{-2 (0.01)^2 d}.
    err_ub = 2 * mp.sqrt(mp.exp(-2 * mp.mpf("0.01") ** 2 * d_ce))
    # high-precision (60-digit mpmath) check, with a rigorous bound on the omitted terms: the true tail at d = 1e5,
    # k = 0.42 d / 2 = 21000 is below the Hoeffding bound
    s_ce = mp.tanh(mp.log(3) / 2)
    pb_ce = s_ce ** 2 / (1 + s_ce ** 2)
    assert abs(pb_ce - mp.mpf("0.2")) < mp.mpf("1e-50")
    k_ce = 21000
    j_hi = k_ce + 3000
    lt = [mp.log(mp.binomial(d_ce, j)) + j * mp.log(pb_ce) + (d_ce - j) * mp.log(1 - pb_ce) for j in range(k_ce + 1, j_hi)]
    tail_part = mp.fsum(mp.exp(x) for x in lt)
    # rigorous bound on the omitted terms j >= j_hi: consecutive term ratios are (d - j) p / ((j + 1)(1 - p)), which is
    # decreasing in j and at j = j_hi is rho < 1, so the omitted tail is at most term(j_hi) / (1 - rho)
    rho = (d_ce - j_hi) * pb_ce / ((j_hi + 1) * (1 - pb_ce))
    assert rho < 1
    term_hi = mp.exp(mp.log(mp.binomial(d_ce, j_hi)) + j_hi * mp.log(pb_ce) + (d_ce - j_hi) * mp.log(1 - pb_ce))
    omitted_ub = term_hi / (1 - rho)
    assert omitted_ub < mp.mpf("6.43e-210")
    tail_ub = tail_part + omitted_ub          # upper bound for the full tail P(Bin(d, 0.2) > 21000)
    assert tail_ub <= mp.exp(-2 * mp.mpf("0.01") ** 2 * d_ce) and 2 * mp.sqrt(tail_ub) <= err_ub
    log2_rank_ub = d_ce * h2_m(mp.mpf("0.42"))
    log2_claim = (1 - 2 * h0_ce) * d_ce
    assert err_ub < mp.mpf("0.01") and log2_rank_ub < log2_claim - 1000
    print(f"[BOUNDARY B-5] withdrawn Thm II.2C(2): beta=ln3, delta=1.799998, eps=0.01, d=1e5: degree-0.42d squared Walsh "
          f"approximation (error <= {mp.nstr(err_ub, 3)}) has log2 rank <= {mp.nstr(log2_rank_ub, 8)} < claimed {mp.nstr(log2_claim, 8)}.")
    for b_s in ("0.2", "0.5", "1.0", "1.5"):
        tv = mp.tanh(mp.mpf(b_s))
        pv = (1 - tv) / 2
        cw = 1 + h2_m(pv) - 2 * h2_m((1 - mp.sqrt(tv)) / 2)
        # revised exponents are positive, and Wyner's common information is at least the mutual information 1 - h2(p)
        assert 1 - h2_m(pv) > 0 and cw >= 1 - h2_m(pv) > 0
    findings["ce5_old_thm2_2c2_counterexample"] = {"log2_rank_ub": r_(log2_rank_ub, 2), "log2_claimed": r_(log2_claim, 2),
                                                   "err_ub": mp.nstr(err_ub, 4)}

    # B-6: Theorem II.4A(2) at M = 1.  The proved bound is H_total >= (N/20) sqrt(R_*/M) exp(-(1/2) B^2 sqrt(2 ln(R_*/M)));
    # relative to N sqrt(R_*/M) it loses the factor exp(-(1/2) B^2 sqrt(2 ln(R_*/M))), i.e. O_B(d^{1/4}) in the exponent.
    # ln R_* is computed from its definition (ln_R_star).  At B = 2, d = 10^4 it is 67.52, and the exponent lost is
    # 23.24 (the value for the displayed formula).  A proxy ln R_* = 0.72 sqrt(d) (a round coefficient near the limit
    # B^2/2 - 1.2707... = 0.7293 of Theorem II.4A) would give 24.00 instead; the proxy rows are labelled as such.
    B_v = 2.0
    loss_rows = {}
    for d_v in [10_000, 100_000, 1_000_000]:
        ln_Rstar = float(ln_R_star(B_v, d_v))
        ln_loss = 0.5 * B_v ** 2 * math.sqrt(2.0 * ln_Rstar)          # M = 1
        ln_Rstar_proxy = 0.72 * math.sqrt(d_v)
        loss_rows[d_v] = {"ln_Rstar": round(ln_Rstar, 2), "ln_loss_on_H": round(ln_loss, 2),
                          "ln_loss_over_d_quarter": round(ln_loss / d_v ** 0.25, 4),
                          "proxy_ln_Rstar_0.72_sqrt_d": round(ln_Rstar_proxy, 2),
                          "proxy_ln_loss_on_H": round(0.5 * B_v ** 2 * math.sqrt(2.0 * ln_Rstar_proxy), 2)}
    assert loss_rows[10_000]["ln_Rstar"] == 67.52 and loss_rows[10_000]["ln_loss_on_H"] == 23.24
    assert abs(loss_rows[10_000]["proxy_ln_loss_on_H"] - 24.0) < 1e-9
    print("[CHECK B-6] Thm II.4A(2) at B=2, M=1, ln R_* from its definition: bound (N/20) sqrt(R_*) exp(-(1/2) B^2 sqrt(2 ln R_*)):")
    for dv, info in loss_rows.items():
        print(f"    d={dv:>7d}: ln(R_*)={info['ln_Rstar']:7.2f}, exponent lost (1/2)B^2 sqrt(2 ln R_*) = {info['ln_loss_on_H']:.2f} "
              f"= {info['ln_loss_over_d_quarter']} d^(1/4)  [proxy ln R_* = 0.72 sqrt(d): {info['proxy_ln_loss_on_H']:.2f}]")
    findings["ce6_thm2_4a2_splitk_loss"] = loss_rows

    # Check Theorem II.2A(2): Does g(lam) = (lam*t - ln cosh lam)*(1 + tanh lam)/(2 tanh lam)
    # actually stay <= t/2 for ALL lam > 0 at t = 1/2 (beta = atanh(1/2))?
    t_half = mp.mpf("0.5")
    max_excess = mp.mpf("-1")
    for i in range(1, 5000):
        lam = mp.mpf(i) / mp.mpf(200)  # 0.005 to 25.0
        g_val = (lam * t_half - mp.log(mp.cosh(lam))) * (1 + mp.tanh(lam)) / (2 * mp.tanh(lam))
        diff = g_val - t_half / 2
        if diff > max_excess:
            max_excess = diff
    assert max_excess < 0, f"Found counterexample to lambda->0+ max at t=0.5: excess={max_excess}"
    # The grid only samples lam in [0.005, 25]; the supremum over all lam > 0 is the proof in the paper:
    # g(lam) <= t/2 for t <= 1/2  <=>  G(lam) = 2 ln cosh lam - lam + (1 - e^{-2 lam})/2 >= 0, and
    # G(0) = 0, G'(lam) = (1 - x)^2/(1 + x) with x = e^{-2 lam}.  Check the derivative identity symbolically.
    import sympy as _sp
    _lam = _sp.symbols("lam", positive=True)
    _G = 2 * _sp.log(_sp.cosh(_lam)) - _lam + (1 - _sp.exp(-2 * _lam)) / 2
    _x = _sp.exp(-2 * _lam)
    assert _sp.simplify((_sp.diff(_G, _lam) - (1 - _x) ** 2 / (1 + _x)).rewrite(_sp.exp)) == 0
    print(f"  -> Thm II.2A(2) at t=0.5: grid max of g(lam) - t/2 over lam in [0.005, 25] is {mp.nstr(max_excess, 6)} < 0 "
          f"(a sample, not a supremum); G'(lam) = (1-x)^2/(1+x) checked symbolically, which proves sup = t/2 for t <= 1/2.")

    # Independent interval (mpmath.iv) recomputation of the Theorem II.2B crossovers with DIRECTED rounding:
    # lower bounds on ln rank_+ floored, upper bounds on ln rank_psd ceiled.
    eps_i, delta_i, u_i = IV.mpf("0.01"), IV.mpf("0.01"), IV.mpf("1.26")
    C_i = (1 + 2 * eps_i) / (1 - IV.exp(-u_i**2 / 2) - delta_i - 10 * eps_i)

    def fl2(x):
        a_, b_ = mp.floor(mp.mpf(x.a) * 100), mp.floor(mp.mpf(x.b) * 100)
        assert a_ == b_
        return r_(Fraction(int(a_), 100), 2)

    def ce2(x):
        a_, b_ = mp.ceil(mp.mpf(x.a) * 100), mp.ceil(mp.mpf(x.b) * 100)
        assert a_ == b_
        return r_(Fraction(int(a_), 100), 2)

    for label, B_s, d_v, exp_k, exp_lb, exp_lb_opt, exp_ub in [
        ("B2_d30000", "2.0", 30000, 13, "120.24", "120.24", "111.47"),
        ("B25_d10000", "2.5", 10000, 23, "181.17", "181.22", "160.21"),
    ]:
        mkey = "crossover_" + label
        mrow = METRICS["part2_conic_rank_monotone_io"][mkey]
        B_i = IV.mpf(B_s)
        beta_i = B_i**2 / IV.sqrt(IV.mpf(d_v))
        theta_i = d_v * iv_tanh(beta_i) - u_i * IV.sqrt(IV.mpf(d_v))

        def lb_i(lam):
            tl = iv_tanh(lam)
            return ((1 + tl) / (2 * tl)) * (lam * theta_i - d_v * IV.log(iv_cosh(lam)) - IV.log(C_i)) + IV.log(delta_i / 2)
        val_c = lb_i(IV.sqrt(2 * IV.log(C_i) / d_v))
        val_opt = lb_i(IV.mpf(mrow["lam_opt"]))
        s_i = iv_tanh(beta_i / 2)
        p_i = s_i**2 / (1 + s_i**2)
        cdf = IV.mpf(0)
        k_found = None
        for j in range(60):
            cdf += IV.exp(IV.log(IV.mpf(math.comb(d_v, j))) + j * IV.log(p_i) + (d_v - j) * IV.log(1 - p_i))
            tail = 1 - cdf
            if tail.b <= mp.mpf("1e-4"):
                k_found = j
                break
            assert tail.a > mp.mpf("1e-4")
        assert k_found == exp_k == mrow["k_psd"]
        ln_ub = IV.log(IV.mpf(sum(math.comb(d_v, j) for j in range(k_found + 1))))
        assert fl2(val_c) == exp_lb == mrow["ln_rank_plus_lb_floor2"]
        assert fl2(val_opt) == exp_lb_opt == mrow["ln_rank_plus_lb_opt_floor2"]
        assert ce2(ln_ub) == exp_ub == mrow["ln_rank_psd_ub_ceil2"]
        assert val_c.a > ln_ub.b
        print(f"  -> Crossover {label} confirmed (interval, directed rounding): ln rank_+ >= {exp_lb} "
              f"({exp_lb_opt} at lam*={mrow['lam_opt']}) > {exp_ub} >= ln rank_psd (k={k_found})")

    # Independent check of Table 4 of the paper (all 7 rows, all 11 columns).  The temperatures are fixed here; the
    # listed q (found numerically, not claimed optimal) must be > 1 and a local maximizer of eta(q) on its 1e-4 grid.
    BETAS_T4 = ["0.2", "0.3", "0.5", "0.7", "1.0", "1.2", "1.5"]
    assert [r["beta"] for r in METRICS["part2_conic_rank_monotone_io"]["table_beta"]] == BETAS_T4
    for row in METRICS["part2_conic_rank_monotone_io"]["table_beta"]:
        bv = mp.mpf(row["beta"])
        tv = mp.tanh(bv)
        pv = (1 - tv) / 2
        hp = h2_m(pv)
        if tv <= mp.mpf("0.5"):
            ah = tv / (2 * mp.log(2))
        else:
            lo, hi = mp.mpf("1e-6"), mp.mpf("5.0")
            gr = (mp.sqrt(5) - 1) / 2

            def f_ah(l):
                tl = mp.tanh(l)
                return ((1 + tl) / (2 * tl)) * (l * tv - mp.log(mp.cosh(l))) / mp.log(2)
            for _ in range(200):
                c1, c2 = hi - gr * (hi - lo), lo + gr * (hi - lo)
                if f_ah(c1) < f_ah(c2):
                    lo = c1
                else:
                    hi = c2
            ah = f_ah((lo + hi) / 2)
        q_used = mp.mpf(row["q_used"])
        assert q_used > 1 and len(row["q_used"].split(".")[1]) == 4

        def eta_of(qq):
            gg = mp.log(mp.cosh(qq * bv), 2) / qq - mp.log(mp.cosh(bv), 2)
            return ((1 - 1 / qq) * ah - gg) / (2 - 1 / qq)
        g = mp.log(mp.cosh(q_used * bv), 2) / q_used - mp.log(mp.cosh(bv), 2)
        eta_q = ((1 - 1 / q_used) * ah - g) / (2 - 1 / q_used)
        assert eta_q >= eta_of(q_used - mp.mpf("1e-4")) and eta_q >= eta_of(q_used + mp.mpf("1e-4"))
        m_exp = (1 - 1 / q_used) / (2 - 1 / q_used)
        cw = 1 + hp - 2 * h2_m((1 - mp.sqrt(tv)) / 2)
        assert eta_q > 0 and cw > ah
        assert r_(tv, 4) == row["t"]
        assert r_(pv, 4) == row["p"]
        assert r_(hp, 4) == row["h2_p"]
        assert r_(ah, 4) == row["alpha_hyp"]
        assert r_(hp + ah, 4) == row["single_write_exp"]
        assert r_(eta_q, 4) == row["splitk_eta"]
        assert r_(m_exp, 4) == row["splitk_M_exp"]
        assert r_(1 - hp, 4) == row["signed_exp_shannon"]
        assert r_(cw, 4) == row["wyner_CW"]
    print("  -> Table 4 of the paper (all 7 rows x 11 columns) independently confirmed digit-for-digit (fixed temperatures; "
          "each listed q is > 1 and a local maximizer of eta on its 1e-4 grid).")

    # Theorem II.2A(3) comparison for every beta > 0: (i) C''(t) equals the displayed closed form (SymPy, exact: the
    # difference simplifies to 0 after writing artanh as logarithms), and the closed form is negative on (0, 1) because
    # sqrt(t)/(1+t) < sqrt(t) <= artanh(sqrt(t)); C(0) = 0, C(1) = 1.  (ii) f_lambda(1) <= 1 reduces to
    # ln(1+x) >= x ln 2 on [0, 1] (concave, equality at 0 and 1), checked symbolically at the endpoints and by the
    # sign of the second derivative.  (iii) 60-digit spot checks of alpha_hyp(beta) <= tanh(beta) < C_W(p).
    t_s = sp.symbols("t", positive=True)
    def h2_s(x):
        return -(x * sp.log(x) + (1 - x) * sp.log(1 - x)) / sp.log(2)
    C_s = 1 + h2_s((1 - t_s) / 2) - 2 * h2_s((1 - sp.sqrt(t_s)) / 2)
    C2_closed = (sp.sqrt(t_s) / (1 + t_s) - sp.atanh(sp.sqrt(t_s))) / (2 * t_s ** sp.Rational(3, 2) * sp.log(2))
    diff_s = sp.diff(C_s, t_s, 2) - C2_closed
    diff_s = diff_s.rewrite(sp.log)
    assert sp.simplify(sp.expand_log(sp.together(diff_s), force=True)) == 0, "C'' closed form mismatch"
    assert sp.limit(C_s, t_s, 0, "+") == 0 and sp.limit(C_s, t_s, 1, "-") == 1
    x_s = sp.symbols("x")
    g_s = sp.log(1 + x_s) - x_s * sp.log(2)
    assert g_s.subs(x_s, 0) == 0 and sp.simplify(g_s.subs(x_s, 1)) == 0 and sp.diff(g_s, x_s, 2) == -1 / (1 + x_s) ** 2
    for tv in ["0.01", "0.2", "0.5", "0.8", "0.99"]:
        tvm = mp.mpf(tv)
        c2v = C2_closed.subs(t_s, sp.Rational(tv)).evalf(50)
        assert c2v < 0
        cwv = 1 + h2_m((1 - tvm) / 2) - 2 * h2_m((1 - mp.sqrt(tvm)) / 2)
        f_al = lambda l: ((1 + mp.tanh(l)) / (2 * mp.tanh(l))) * (l * tvm - mp.log(mp.cosh(l))) / mp.log(2)
        al = max(f_al(mp.mpf(k) / 100) for k in range(1, 3000))
        assert al <= tvm < cwv
    print("  -> [check] Thm II.2A(3): C''(t) closed form verified symbolically, C(0)=0, C(1)=1, ln(1+x) >= x ln2 on [0,1]; "
          "spot checks alpha_hyp <= tanh(beta) < C_W at t = 0.01, 0.2, 0.5, 0.8, 0.99 (60-digit, numerical).")
    findings["thm2_2A3_wyner_comparison"] = "C'' closed form exact; alpha_hyp <= t < C_W (spot checks)"

    # Theorem II.2B choice of k: mu = d s^2/(1+s^2) <= B^4/4, j = ceil(max(2 e mu, log2(4/eps^2))), k = min(d, j-1),
    # Pr(Bin(d, q) > k) <= eps^2/4 (exact binomial tail, 60-digit mpmath, numerical) on a grid of (B, d, eps).
    for Bv in ("2", "2.5", "3"):
        for dv in (50, 1000, 10000):
            for ev in ("0.02", "0.001", "1e-6"):
                B_, e_ = mp.mpf(Bv), mp.mpf(ev)
                s_ = mp.tanh(B_ ** 2 / mp.sqrt(dv) / 2)
                q_ = s_ ** 2 / (1 + s_ ** 2)
                mu_ = dv * q_
                assert mu_ <= B_ ** 4 / 4
                j_ = int(mp.ceil(max(2 * mp.e * mu_, mp.log(4 / e_ ** 2, 2))))
                k_ = min(dv, j_ - 1)
                with mp.workdps(90):
                    tail = 0 if k_ == dv else 1 - mp.fsum(mp.binomial(dv, i) * q_ ** i * (1 - q_) ** (dv - i) for i in range(k_ + 1))
                tail = max(mp.mpf(tail), mp.mpf(0))     # rounding noise below 1e-80 only
                assert tail <= e_ ** 2 / 4 and 2 * mp.sqrt(tail) <= e_
                if k_ < dv:
                    assert (mp.e * mu_ / j_) ** j_ <= e_ ** 2 / 4
                # the exponent of the feature-count bound r <= (d+1)^k <= (d+1)^(e B^4/2 + 2 log2(2/eps)), 0 < eps < 1
                expo = mp.e * B_ ** 4 / 2 + 2 * mp.log(2 / e_, 2)
                assert 0 <= k_ <= expo
                with mp.workdps(90):
                    r_feat = mp.fsum(mp.binomial(dv, i) for i in range(k_ + 1))
                    assert r_feat <= mp.mpf(dv + 1) ** k_ <= mp.mpf(dv + 1) ** expo
    # eps < 1 is a sufficient condition for the exponent bound (the proof also works at eps = 1); it fails for
    # unrestricted eps: at B = 2, eps = 4096 the exponent is 8e - 22 < 0 while r >= 1
    assert mp.e * 16 / 2 + 2 * mp.log(mp.mpf(2) / 4096, 2) < 0
    print("  -> [check] Thm II.2B: k = min(d, j-1), j = ceil(max(2e mu, log2(4/eps^2))) gives row error <= eps on a "
          "27-point grid of (B, d, eps) (binomial tails summed in 90-digit mpmath, numerical); k <= e B^4/2 + 2 log2(2/eps) "
          "and r <= (d+1)^k there; at B = 2, eps = 4096 the exponent is negative (unrestricted eps fails; 0 < eps < 1 is sufficient).")
    findings["thm2_2B_k_choice_grid"] = 27

    # Independent check of Theorem II.1B perturbation rescaling algebra
    # Verify delta_{beta, eta} < 1/2 for all beta > 0 and 0 < eta < 1/2
    for bv in [mp.mpf("0.01"), mp.mpf("0.5"), mp.mpf(1), mp.mpf(2), mp.mpf(10)]:
        for ev in [mp.mpf("0.001"), mp.mpf("0.1"), mp.mpf("0.25"), mp.mpf("0.49")]:
            d_be = (1 - mp.exp(-bv * ev / 2)) / (2 * (mp.exp(bv * (1 - ev)) - 1))
            assert 0 < d_be < 0.5
            eps_M = d_be / (4 * 2**1)
            assert eps_M < mp.mpf(1) / 8
            assert 3 / (4 * (1 + eps_M)) > mp.mpf("0.5")
    print("  -> Theorem II.1B perturbation rescaling (eps_M < 1/8, 3/(4(1+eps_M)) > 1/2) verified.")

    # Independent check of the Theorem II.1B Walsh tail inequality and signed_pieces bound on the finite [7,3] code:
    # its dual distance is 3, so it is 2-wise uniform (d = 1, 2d = 2), and signed(phi, psi, 1, s, M) can be summed directly.
    A_code = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1)]
    xs = list(itertools.product([0, 1], repeat=3))
    D_vec = (1, 1, 0, 0, 0, 0, 0)
    def ev_c(y):
        return tuple(sum(A_code[i][j] * y[j] for j in range(3)) % 2 for i in range(7))
    u_bits = [tuple((D_vec[i] + ev_c(x)[i]) % 2 for i in range(7)) for x in xs]
    v_bits = [ev_c(y) for y in xs]
    # Verify 2-wise uniformity of u_bits and v_bits (i.e. d = 1 => 2d = 2):
    for S_size in (1, 2):
        for S in itertools.combinations(range(7), S_size):
            eu = sum(math.prod(1 if u[i] == 0 else -1 for i in S) for u in u_bits)
            ev_s = sum(math.prod(1 if v[i] == 0 else -1 for i in S) for v in v_bits)
            assert eu == 0 and ev_s == 0
    # Compute signed(phi, psi, d=1, s, M) directly (60-digit mpmath, numerical, not exact) and check that it agrees with
    # the degree-<=1 part F^(<=1) within the proved tail bound, and is negative.
    beta_t, eta_t = mp.mpf("0.1"), mp.mpf(1) / 7
    s_t = 1 - eta_t / 2
    Zmax_t = mp.exp(beta_t * (1 - eta_t)) - 1
    M_mat = [[(mp.exp(beta_t * (mp.mpf(sum(u[i] != v[i] for i in range(7))) / 7 - eta_t)) - 1) / Zmax_t
              for v in v_bits] for u in u_bits]
    assert all(0 < M_mat[i][j] <= 1 for i in range(8) for j in range(8))
    signed_direct = mp.mpf(0)
    for k_sz in (0, 1):
        for S in itertools.combinations(range(7), k_sz):
            tot = mp.mpf(0)
            for i in range(8):
                cu = math.prod(1 if u_bits[i][idx] == 0 else -1 for idx in S)
                for j in range(8):
                    cv = math.prod(1 if v_bits[j][idx] == 0 else -1 for idx in S)
                    tot += M_mat[i][j] * cu * cv
            signed_direct += (s_t ** (2 * k_sz)) * (tot / 64)
    # Compare with exact F^(<=1) + tail bounds from Theorem II.1B proof
    a_t = (1 + mp.exp(beta_t / 7)) / 2
    b_t = (1 - mp.exp(beta_t / 7)) / 2
    main_term = (mp.exp(-beta_t * eta_t) * ((a_t + (s_t**2) * b_t) ** 7) - 1) / Zmax_t
    f_le1 = (mp.exp(-beta_t * eta_t) * (a_t**7) * (1 + 7 * (s_t**2) * (b_t / a_t)) - 1) / Zmax_t
    R_inf_ub = mp.exp(beta_t * (1 - eta_t) + beta_t**2 / 56) / Zmax_t * ((beta_t / 2) ** 2) / 2
    assert signed_direct < 0
    assert abs(signed_direct - f_le1) <= (1 + 7 * s_t**2) * R_inf_ub
    assert abs(f_le1 - main_term) <= R_inf_ub
    print(f"  -> Finite [7,3] code (2-wise uniform, d=1, beta=0.1), 60-digit numerical: signed(M) = {mp.nstr(signed_direct, 8)} "
          f"(f_le1 = {mp.nstr(f_le1, 8)}, main = {mp.nstr(main_term, 8)}) < 0; both tail bounds strictly hold.")

    # Independent Lemma I.3(2) check over finite field F_101 at k = 3 (distinct from micro_test.py's Q, k=2)
    p_ff = 101
    # Border rank-2 W-state tensor T0 = e001 + e010 + e100 = lim_{u->0} u^{-1}((e0+u e1)^3 - e0^3)
    # P(u) = (e0 + u e1)^{otimes 3} - e0^{otimes 3} = u T0 + u^2 R1 + u^3 R2; deg Q_3(u) = (3-1)*3 = 6 => 7 pts
    def P_mod(u):
        v = [1, u % p_ff]
        return [[[((v[i] * v[j] * v[k]) - (1 if i == j == k == 0 else 0)) % p_ff
                  for k in range(2)] for j in range(2)] for i in range(2)]
    def kron3_mod(A, B):
        nA, nB = len(A), len(B)
        return [[[(A[i1][j1][k1] * B[i2][j2][k2]) % p_ff
                  for k1 in range(nA) for k2 in range(nB)]
                 for j1 in range(nA) for j2 in range(nB)]
                for i1 in range(nA) for i2 in range(nB)]
    T0_mod = [[[1 if i + j + k == 1 else 0 for k in range(2)] for j in range(2)] for i in range(2)]
    target_k3 = kron3_mod(kron3_mod(T0_mod, T0_mod), T0_mod)
    pts_ff = list(range(1, 8))  # 7 distinct nonzero points in F_101^*
    acc_k3 = [[[0 for _ in range(8)] for _ in range(8)] for _ in range(8)]
    for s_idx, us in enumerate(pts_ff):
        num, den = 1, 1
        for r_idx, ur in enumerate(pts_ff):
            if r_idx != s_idx:
                num = (num * (-ur)) % p_ff
                den = (den * (us - ur)) % p_ff
        lam_s = (num * pow(den, -1, p_ff)) % p_ff
        w_s = (lam_s * pow(pow(us, 3, p_ff), -1, p_ff)) % p_ff
        Pu = P_mod(us)
        P3 = kron3_mod(kron3_mod(Pu, Pu), Pu)
        for i in range(8):
            for j in range(8):
                for l in range(8):
                    acc_k3[i][j][l] = (acc_k3[i][j][l] + w_s * P3[i][j][l]) % p_ff
    assert acc_k3 == target_k3
    print("  -> Independent Lemma I.3(2) k=3 Lagrange interpolation over F_101^* (8x8x8 W^{otimes 3}) EXACT MATCH.")
    findings["part2_direct_signed_check"] = float(signed_direct)
    findings["lemma_i3_f101_k3_exact"] = True
    return findings


def audit_second_round() -> dict:
    header("SECOND-ROUND CHECKS OF THE STATED PROOF STEPS")
    findings = {}

    # 1. Thm I.1(1) exact finite-(N,d,M) crossover check
    C_gen = mp.mpf(16) / (mp.mpf(864) ** (mp.mpf(3) / 8))
    def exact_thm1_lhs(N: int, d: int, M: int) -> mp.mpf:
        u = mp.mpf(d) / mp.sqrt(M)
        return (mp.mpf(N // d) / (mp.mpf(N) / d)) * ((1 - mp.mpf(1) / d) ** (mp.mpf(3) / 4)) * C_gen * (u ** (mp.mpf(1) / 4)) - (16 * mp.mpf(d)) / (N * u**2)

    # Verify exact finite formula matches actual LB / (Nd) identically on CE-1a/b/c and d=103
    for (N, d, M, expect_gt4) in [
        (100, 100, 1, False),
        (102, 102, 1, False),
        (103, 103, 1, True),
        (19999, 10000, 10000, False),
        (20000, 10000, 10000, True),
        (4096, 4096, 1024, True),
    ]:
        lb = C_gen * (N // d) * (mp.mpf(d * d * (d - 1)) ** (mp.mpf(3) / 4)) / (mp.mpf(M) ** (mp.mpf(1) / 8)) - 16 * M
        lhs_val = exact_thm1_lhs(N, d, M)
        assert abs(lhs_val - lb / (N * d)) < mp.mpf("1e-45")
        assert (lhs_val > 4) == expect_gt4
        assert (lb > 4 * N * d) == expect_gt4
    assert METRICS["part1_analytic_jet"]["d_min_N_eq_d_M1"] == 103
    assert METRICS["part1_analytic_jet"]["lb_d100_M1"] == "39762.99"

    print("  -> [check] Thm I.1(1) exact finite-(N,d,M) crossover (d_min=103) verified.")

    # 2. Thm I.1(3) Cauchy-Binet + Descartes generalized Vandermonde proof across all 6 kernels and m = 1..5
    # Verify exact Taylor indices k_0 < ... < k_{m-1} and generalized Vandermonde det > 0 for all 6 kernels
    z = sp.Symbol("z")
    def gelu_prime_sym(u):
        return sp.Rational(1, 2) * (1 + sp.erf(u / sp.sqrt(2))) + u / sp.sqrt(2 * sp.pi) * sp.exp(-u**2 / 2)

    kernel_primes_sym = {
        "exp": sp.exp(z),
        "gauss_dot": -2 * z * sp.exp(-z**2),
        "cauchy": -2 * z / (1 + z**2) ** 2,
        "softplus": 1 / (1 + sp.exp(-z)),
        "sigmoid": sp.exp(-z) / (1 + sp.exp(-z)) ** 2,
        "gelu": gelu_prime_sym(z),
    }
    cb_results = {}
    for kname, expr in kernel_primes_sym.items():
        ser = sp.series(expr, z, 0, 14).removeO()
        poly = sp.Poly(sp.expand(ser), z)
        nz = [(k, sp.simplify(poly.nth(k))) for k in range(14) if sp.simplify(poly.nth(k)) != 0]
        assert len(nz) >= 5, f"{kname} has fewer than 5 nonzero Taylor terms"
        first5 = nz[:5]
        ks = [k for k, _ in first5]
        # Verify generalized Vandermonde det((c+1)^{k_r}) > 0 for m = 1..5
        for m_val in range(1, 6):
            G = sp.Matrix([[sp.Integer(c + 1) ** ks[r] for r in range(m_val)] for c in range(m_val)])
            gdet = int(G.det())
            assert gdet > 0, f"Generalized Vandermonde not > 0 for {kname}, m={m_val}"
        # Check Cauchy-Binet leading asymptotics numerically at m=4 with small s = 1e-4
        m_v = 4
        ks4 = ks[:m_v]
        cs4 = [mp.mpf(str(sp.N(c, 50))) for _, c in first5[:m_v]]
        G4 = sp.Matrix([[sp.Integer(c + 1) ** ks4[r] for r in range(m_v)] for c in range(m_v)])
        gdet4 = mp.mpf(int(G4.det()))
        lead_coeff = mp.fprod(cs4) * (gdet4 ** 2)
        s_small = mp.mpf("1e-4")
        f_mp = {
            "exp": lambda u: mp.exp(u),
            "gauss_dot": lambda u: -2 * u * mp.exp(-u**2),
            "cauchy": lambda u: -2 * u / (1 + u**2) ** 2,
            "softplus": lambda u: 1 / (1 + mp.exp(-u)),
            "sigmoid": lambda u: mp.exp(-u) / (1 + mp.exp(-u)) ** 2,
            "gelu": lambda u: mp.mpf("0.5") * (1 + mp.erf(u / mp.sqrt(2))) + u / mp.sqrt(2 * mp.pi) * mp.exp(-u**2 / 2),
        }[kname]
        mat_s = mp.matrix([[f_mp(s_small * (c + 1) * (cp + 1)) for cp in range(m_v)] for c in range(m_v)])
        det_actual = mp.det(mat_s)
        det_lead = lead_coeff * (s_small ** sum(ks4))
        rel_err = abs(det_actual - det_lead) / abs(det_lead)
        assert rel_err < mp.mpf("0.05"), f"{kname} Cauchy-Binet leading term mismatch: rel_err={rel_err}"
        cb_results[kname] = {"ks5": ks, "rel_err_s1e4": float(rel_err)}
    print("  -> [check] Thm I.1(3) Cauchy-Binet + Descartes generalized Vandermonde verified for all 6 kernels (m=1..5).")
    findings["thm1_3_cauchy_binet"] = cb_results

    # 3. Prop I.4 affine symmetric S^{1/2} jet & I_{m-3n} padding (m=7, n=2) over Q
    X2 = sp.Matrix([[2, -1], [3, 5]])
    Y2 = sp.Matrix([[1, 4], [-2, 3]])
    # Build 7x7 affine symmetric S = I_7 + S10 + S01 with bottom-right 1x1 padding I_1
    S10 = sp.zeros(7, 7)
    S01 = sp.zeros(7, 7)
    S10[0:2, 2:4] = X2
    S10[2:4, 0:2] = X2.T
    S01[2:4, 4:6] = Y2
    S01[4:6, 2:4] = Y2.T
    assert S10.T == S10 and S01.T == S01
    # Check (I + H10 + H01 + H11)^2 = I + S10 + S01 mod ((X)^2 + (Y)^2)
    H10 = sp.Rational(1, 2) * S10
    H01 = sp.Rational(1, 2) * S01
    H11 = -sp.Rational(1, 8) * (S10 * S01 + S01 * S10)
    # Cross (1,1) term of (I + H10 + H01 + H11)^2 is 2*H11 + H10*H01 + H01*H10 == 0
    assert 2 * H11 + H10 * H01 + H01 * H10 == sp.zeros(7, 7)
    assert H11[0:2, 4:6] == -sp.Rational(1, 8) * (X2 * Y2)
    assert H11[6, :] == sp.zeros(1, 7) and H11[:, 6] == sp.zeros(7, 1)
    print("  -> [check] Prop I.4 affine symmetric S^{1/2} jet & I_{m-3n} padding (m=7, n=2) verified symbolically.")

    # 4. Thm II.4A(2) M-dependent Split-K Holder contradiction across multiple (B, d, M), with ln R_* computed from its
    #    definition (ln_R_star); the limits kappa = 0.7197, 1.8447, 3.2197 of Theorem II.2A(1) at eps = delta = 0.01 are
    #    only recorded, as proxies ln R_* ~ kappa sqrt(d), for comparison.
    sk_checked = []
    for B_s, c_s, d_v, M_v, ln_h0_expected in [
        ("2.0", "0.7197", 1_000_000, 1, "282.88"),
        ("2.0", "0.7197", 1_000_000, 1024, "279.78"),
        ("2.5", "1.8447", 500_000, 65536, "485.34"),
        ("3.0", "3.2197", 250_000, 10**6, "540.46"),
    ]:
        B_m = mp.mpf(B_s)
        ln_Rstar = ln_R_star(B_s, d_v)
        ln_M = mp.log(M_v)
        ln_ratio = ln_Rstar - ln_M
        assert ln_ratio >= B_m**4 + 4  # M <= R_* exp(-B^4 - 4)
        # h0 = (1/20) sqrt(R_*/M) exp(-0.5 B^2 sqrt(2 ln(R_*/M)))
        ln_h0 = mp.mpf("0.5") * ln_ratio - mp.mpf("0.5") * (B_m**2) * mp.sqrt(2 * ln_ratio) - mp.log(20)
        assert ln_h0 > 0  # nontrivial (> N)
        # Check K/N < 4*M*h0/R_* <= (1/5) * sqrt(M/R_*) <= (1/5) * exp(-B^4/2 - 2) < exp(-B^4/2)
        ln_4Mh0_R = mp.log(4) - ln_ratio + ln_h0
        assert ln_4Mh0_R < -(B_m**4) / 2 - 2  # ensures q_* = sqrt(2 ln(N/K))/B^2 > 1 strictly!
        # Check h * mu(K) < (4 M h0^2 / R_*) exp(B^2 sqrt(2 ln(R_*/M))) == 0.01
        ln_hmu_ub = mp.log(4) - ln_ratio + 2 * ln_h0 + (B_m**2) * mp.sqrt(2 * ln_ratio)
        assert abs(mp.exp(ln_hmu_ub) - mp.mpf("0.01")) < mp.mpf("1e-50")
        # Check TM < R_*/2 + M < R_* (since M <= R_* exp(-B^4-4) < R_*/2)
        assert ln_M < ln_Rstar - mp.log(2)
        assert r_(ln_h0, 2) == ln_h0_expected, (B_s, d_v, M_v, r_(ln_h0, 2))
        ln_ratio_proxy = mp.mpf(c_s) * mp.sqrt(d_v) - ln_M
        ln_h0_proxy = ln_ratio_proxy / 2 - (B_m ** 2) / 2 * mp.sqrt(2 * ln_ratio_proxy) - mp.log(20)
        sk_checked.append({"B": B_s, "d": d_v, "M": M_v, "ln_Rstar": r_(ln_Rstar, 2), "ln_h0": r_(ln_h0, 2),
                           "proxy_ln_h0_kappa_sqrt_d": r_(ln_h0_proxy, 2)})
    print(f"  -> [check] Thm II.4A(2) Split-K contradiction verified across {len(sk_checked)} regimes: {sk_checked}")
    findings["thm2_4a2_splitk"] = sk_checked

    # 5. Thm II.4B(2) symbolic identity & alpha_hyp(beta) < 1 check
    q_s, g_s, a_s = sp.symbols("q g a", positive=True)
    eta_q = ((1 - 1 / q_s) * a_s - g_s) / (2 - 1 / q_s)
    lhs_id = sp.simplify((2 - 1 / q_s - g_s) - (1 + eta_q))
    rhs_id = sp.simplify(((1 - 1 / q_s) / (2 - 1 / q_s)) * (2 - 1 / q_s - g_s - a_s))
    assert sp.simplify(lhs_id - rhs_id) == 0
    # Verify alpha_hyp(beta) < 1 and finite maximizer q* in (1, inf) across beta in [0.05, 5.0]
    for b_val in [0.05, 0.2, 0.5, 1.0, 2.0, 5.0]:
        bv = mp.mpf(str(b_val))
        tv = mp.tanh(bv)
        # Check sup_{lam>0} f(lam, t) < 1
        vals = [((l * tv - mp.log(mp.cosh(l))) * (1 + mp.tanh(l)) / (2 * mp.log(2) * mp.tanh(l)))
                for l in [mp.mpf(k) / 20 for k in range(1, 200)]]
        ah_b = max(vals)
        assert ah_b < 1
        # Check g(infty, beta) > ah_b so eta(q) -> negative as q -> infty, ensuring finite q* > 1
        g_inf = bv / mp.log(2) - mp.log(mp.cosh(bv), 2)
        assert g_inf > ah_b
    print("  -> [check] Thm II.4B(2) K_0<1 symbolic identity, alpha_hyp(beta)<1, and finite q* verified.")

    # Check (60-digit numerical) the general C^2 kernel (Cauchy & GELU) backward pass (dQ_{1,1}): -D_i cancellation and block-MM recovery (r = 1 leftover)
    d_bk, m_bk, r_bk = 3, 2, 1
    N_bk = m_bk * d_bk + r_bk
    K_til = mp.matrix([[1, 0], [0, 1], [-1, -1]])
    U_K_mp = mp.matrix([[1, 0], [0, 1], [0, 0]])
    ts_bk = [mp.mpf("0.3"), mp.mpf("0.7")]
    import random as _random
    rng_bk = _random.Random(123)
    A_bk = [mp.matrix([[mp.mpf(rng_bk.randint(-9, 9)) / 4 for _ in range(d_bk)] for _ in range(d_bk)]) for _ in range(m_bk)]
    B_bk = [mp.matrix([[mp.mpf(rng_bk.randint(-9, 9)) / 4 for _ in range(d_bk - 1)] for _ in range(d_bk)]) for _ in range(m_bk)]
    for kname, kf, kpf in [
        ("cauchy", lambda u: 1 / (1 + u * u), lambda u: -2 * u / ((1 + u * u) ** 2)),
        ("gelu", lambda u: u * (1 + mp.erf(u / mp.sqrt(2))) / 2,
                 lambda u: (1 + mp.erf(u / mp.sqrt(2))) / 2 + (u / mp.sqrt(2 * mp.pi)) * mp.exp(-u * u / 2)),
    ]:
        Zs = [d_bk * sum(kf(ts_bk[c] * ts_bk[cp]) for cp in range(m_bk)) + r_bk * kf(mp.mpf(0)) for c in range(m_bk)]
        assert all(z_v > 0 for z_v in Zs)
        M_mat = mp.matrix([[kpf(ts_bk[c] * ts_bk[cp]) / Zs[c] for cp in range(m_bk)] for c in range(m_bk)])
        M_inv = M_mat ** -1
        ddO = mp.zeros(N_bk, d_bk)
        dV = mp.zeros(N_bk, d_bk)
        for c in range(m_bk):
            comb = sum((M_inv[c, c2] * B_bk[c2] for c2 in range(m_bk)), mp.zeros(d_bk, d_bk - 1))
            blk = U_K_mp * comb.T
            for i in range(d_bk):
                for j in range(d_bk):
                    ddO[c * d_bk + i, j] = A_bk[c][i, j]
                    dV[c * d_bk + i, j] = blk[i, j]
        P0 = mp.zeros(N_bk, N_bk)
        Kp0 = mp.zeros(N_bk, N_bk)
        K0_tail = mp.zeros(N_bk, d_bk - 1)
        for c in range(m_bk):
            for i in range(d_bk):
                for k in range(d_bk - 1):
                    K0_tail[c * d_bk + i, k] = K_til[i, k]
                for cp in range(m_bk):
                    for j in range(d_bk):
                        P0[c * d_bk + i, cp * d_bk + j] = kf(ts_bk[c] * ts_bk[cp]) / Zs[c]
                        Kp0[c * d_bk + i, cp * d_bk + j] = kpf(ts_bk[c] * ts_bk[cp]) / Zs[c]
                for j in range(m_bk * d_bk, N_bk):
                    P0[c * d_bk + i, j] = kf(mp.mpf(0)) / Zs[c]
                    Kp0[c * d_bk + i, j] = kpf(mp.mpf(0)) / Zs[c]
        dP = ddO * dV.T
        dS = mp.zeros(N_bk, N_bk)
        for i in range(N_bk):
            D_i = sum(P0[i, j] * dP[i, j] for j in range(N_bk))
            for j in range(N_bk):
                dS[i, j] = Kp0[i, j] * (dP[i, j] - D_i)
        dQ_tail = dS * K0_tail
        for c in range(m_bk):
            exp_blk = A_bk[c] * B_bk[c]
            err = max(abs(dQ_tail[c * d_bk + i, k] - exp_blk[i, k]) for i in range(d_bk) for k in range(d_bk - 1))
            assert err < mp.mpf("1e-45"), f"General kernel {kname} backward mismatch"     # 60-digit identity check
    print("  -> [check] Thm I.1(3) general C^2 kernel (Cauchy & GELU) backward-pass (dQ_{1,1}) -D_i cancellation verified to 1e-45 at 60 digits (r=1).")

    # 6. Optional upstream zip/repo check when ZENODO_V2_ZIP and ZIB_LEMMATA_DIR are supplied
    import os, zipfile
    z_env = os.environ.get("ZENODO_V2_ZIP", "").strip()
    zib_env = os.environ.get("ZIB_LEMMATA_DIR", "").strip()
    if z_env and zib_env:
        with zipfile.ZipFile(Path(z_env)) as zf:
            tp_lines = zf.read("io-bounds-linear-algebra-fourier-tensors/lean/TripodExtract.lean").decode().splitlines()
        assert "theorem sharp_tripod" in tp_lines[150]
        assert "#print axioms TripodExtract.sharp_tripod" in tp_lines[162]
        sep_lines = (Path(zib_env) / "lean/Lemmata/BoundedIndependence/Paper/Separations.lean").read_text().splitlines()
        assert "theorem coarse_separation" in sep_lines[138]
        assert "7680" in sep_lines[149]
        print("  -> [check] Upstream TripodExtract.lean#L151-L159,L163 & Separations.lean#L139,L150 verified.")
        findings["upstream_anchors_verified"] = True
    else:
        print("  -> [check] Optional upstream clone check skipped (set ZENODO_V2_ZIP and ZIB_LEMMATA_DIR to run).")
        findings["upstream_anchors_verified"] = "skipped"
    return findings


def main() -> None:
    p1 = audit_part1_counterexamples()
    p2 = audit_part2_counterexamples()
    p2_second = audit_second_round()
    print("\nRECHECK_PARTS_1_2: COMPLETE (independent recomputation and boundary checks passed).")
    summary = {"part1": p1, "part2": p2, "second_round": p2_second}
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
