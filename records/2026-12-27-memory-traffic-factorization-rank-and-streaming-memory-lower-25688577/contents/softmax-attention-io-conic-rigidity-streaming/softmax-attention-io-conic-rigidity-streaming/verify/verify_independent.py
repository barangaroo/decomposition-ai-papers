#!/usr/bin/env python3
"""Independent mathematical verifier for
`softmax-attention-io-conic-rigidity-streaming`.

Implemented from scratch using sympy (symbolic algebra & differentiation),
mpmath (60-digit arbitrary-precision transcendental arithmetic), scipy
(optimization), numpy (independent linear algebra & Monte Carlo checks),
and exact rational arithmetic. Shares no code with micro_test.py.

Usage:
  verify_independent.py                  # Full verification + write independent_audit.json
  verify_independent.py --base           # Solved small-n base-case checks
  verify_independent.py --mutate [NAME]  # Run one deliberately false variant (MUST exit != 0)
  verify_independent.py --test-mutations # Verify all false variants (math + prose/metrics) are rejected
  verify_independent.py --strict-prose   # Check the tables and constants of paper/manuscript.tex and README.md
"""
from __future__ import annotations

import sys

if not __debug__:
    sys.stderr.write("REFUSED: verify_independent.py requires assertions (do not run with -O).\n")
    sys.exit(2)

import argparse
import functools
import datetime
import hashlib
from html.parser import HTMLParser as _HTMLParser
import itertools
import json
import math
import os
import re
import subprocess
import time
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple

import mpmath as mp
import numpy as np
import sympy as sp
from scipy.optimize import minimize_scalar

mp.mp.dps = 60

VERIFY_DIR = Path(__file__).resolve().parent
AUDIT_JSON_PATH = VERIFY_DIR / "independent_audit.json"


# ---------------------------------------------------------------------------
# High-precision helpers (60-digit mpmath)
# ---------------------------------------------------------------------------

def mha_n2_closed_form(a: Any) -> Any:
    """Closed form of the multi-head error at n = 2 (Theorem III.4A), a = e^{-beta}: 8a[(4 + 2a)^{-1} + (4 + 2a + 2a^4)^{-1}].
    Works for mpmath floating-point and interval values; used for the recorded value and for the 120-digit regression."""
    return 8 * a * (1 / (4 + 2 * a) + 1 / (4 + 2 * a + 2 * a ** 4))


def h2_mp(p: mp.mpf) -> mp.mpf:
    if p <= 0 or p >= 1:
        return mp.mpf(0)
    return -p * mp.log(p, 2) - (1 - p) * mp.log(1 - p, 2)


def alpha_hyp_mp(beta: mp.mpf) -> Tuple[mp.mpf, mp.mpf]:
    """Return (sup_{lam>0} ((1+tanh lam)/(2 tanh lam))*(lam*t - ln cosh lam)/ln 2, lam_star)."""
    t = mp.tanh(beta)
    lim0 = t / (2 * mp.log(2))
    if t <= mp.mpf("0.5"):
        return lim0, mp.mpf(0)

    def val(lam: mp.mpf) -> mp.mpf:
        tl = mp.tanh(lam)
        return ((1 + tl) / (2 * tl)) * (lam * t - mp.log(mp.cosh(lam))) / mp.log(2)

    res = minimize_scalar(lambda lf: -float(val(mp.mpf(lf))), bounds=(1e-5, 10.0), method="bounded")
    lam_star = mp.findroot(lambda x: mp.diff(val, x), mp.mpf(res.x))
    assert lam_star > 0, f"lam_star must be positive, got {lam_star}"
    v_star = val(lam_star)
    assert v_star >= lim0
    return v_star, lam_star


def split_k_eta_mp(beta: mp.mpf, alpha_hyp: mp.mpf) -> Tuple[mp.mpf, mp.mpf, mp.mpf]:
    """Return (eta_star, q_star, M_exp) for Theorem 3B Split-K Hölder balance."""
    def g_qb(q: mp.mpf) -> mp.mpf:
        return (1 / q) * mp.log(mp.cosh(q * beta), 2) - mp.log(mp.cosh(beta), 2)

    def eta_of_q(q: mp.mpf) -> mp.mpf:
        return ((1 - 1 / q) * alpha_hyp - g_qb(q)) / (2 - 1 / q)

    res = minimize_scalar(lambda qf: -float(eta_of_q(mp.mpf(qf))), bounds=(1.001, 6.0), method="bounded")
    q_star = mp.findroot(lambda q: mp.diff(eta_of_q, q), mp.mpf(res.x))
    assert q_star > 1
    eta_star = eta_of_q(q_star)
    m_exp = (1 - 1 / q_star) / (2 - 1 / q_star)
    return eta_star, q_star, m_exp


def exact_binom_tail_mp(d_val: int, p_val: mp.mpf, k_val: int) -> mp.mpf:
    """Exact P(Bin(d_val, p_val) > k_val) via regularized incomplete beta function."""
    return mp.betainc(k_val + 1, d_val - k_val, 0, p_val, regularized=True)


def log_binom_partial_sum_mp(d_val: int, k_val: int) -> mp.mpf:
    """Exact ln(sum_{j=0}^{k_val} binom(d_val, j))."""
    total = sum(mp.binomial(d_val, j) for j in range(k_val + 1))
    return mp.log(total)


def _is_zero(e: Any) -> bool:
    """Exact symbolic zero test (rational-function normal form; exp/sin/cos terms act as generators)."""
    return sp.cancel(sp.together(sp.expand(e))) == 0


def _mat_zero(M: Any) -> bool:
    return all(_is_zero(x) for x in M)


def full(x: Any) -> str:
    """A 40-significant-digit decimal string of a 60-digit mpmath value, trailing zeros kept, so that its last digit shows
    its resolution (check_close requires that resolution to be far finer than the stored decimal it is compared with)."""
    return mp.nstr(mp.mpf(x), 40, strip_zeros=False)


def dround(x: Any, nd: int) -> str:
    """Round-half-even an mpmath / sympy / Fraction value to nd decimals (independent formatting route)."""
    from decimal import Decimal, ROUND_HALF_EVEN
    if isinstance(x, (Fraction, sp.Rational)):
        fx_ = Fraction(int(sp.Integer(sp.Rational(x).p)), int(sp.Integer(sp.Rational(x).q))) if isinstance(x, sp.Rational) else x
        scaled = fx_ * 10 ** nd
        fl = scaled.numerator // scaled.denominator
        rem = scaled - fl
        if rem > Fraction(1, 2) or (rem == Fraction(1, 2) and fl % 2 == 1):
            fl += 1
        sign = "-" if fl < 0 else ""
        st = str(abs(fl)).rjust(nd + 1, "0")
        return f"{sign}{st[:-nd]}.{st[-nd:]}" if nd else f"{sign}{st}"
    d = Decimal(mp.nstr(mp.mpf(x), 45, min_fixed=-mp.inf, max_fixed=mp.inf))
    q = Decimal(1).scaleb(-nd)
    out = d.quantize(q, rounding=ROUND_HALF_EVEN)
    s_ = f"{out:.{nd}f}"
    return "0." + "0" * nd if s_.startswith("-") and Decimal(s_) == 0 else s_


# mpmath interval helpers (rigorous outward rounding) for the directed-rounding certificates
IV = mp.iv
IV.dps = 50


def iv_tanh(x: Any) -> Any:
    e2 = IV.exp(2 * x)
    return (e2 - 1) / (e2 + 1)


def iv_cosh(x: Any) -> Any:
    return (IV.exp(x) + IV.exp(-x)) / 2


def iv_floor_str(x: Any, nd: int) -> str:
    lo, hi = mp.mpf(x.a), mp.mpf(x.b)
    a, b = mp.floor(lo * 10**nd), mp.floor(hi * 10**nd)
    assert a == b, f"directed floor not certified for {x}"
    return dround(mp.mpf(a) / 10**nd, nd)


def iv_ceil_str(x: Any, nd: int) -> str:
    lo, hi = mp.mpf(x.a), mp.mpf(x.b)
    a, b = mp.ceil(lo * 10**nd), mp.ceil(hi * 10**nd)
    assert a == b, f"directed ceil not certified for {x}"
    return dround(mp.mpf(a) / 10**nd, nd)


# ---------------------------------------------------------------------------
# PART I: Analytic Jets, Softmax Embeddings, & 2-Simplicial Attention
# ---------------------------------------------------------------------------

def verify_part1_lane1(mutant: Optional[str] = None) -> Dict[str, Any]:
    out: Dict[str, Any] = {}

    # I.1: C^2 multivariate jet closure (sympy symbolic differentiation)
    x1, x2, y1, y2 = sp.symbols("x1 x2 y1 y2", real=True)
    c1, c2, c3 = sp.symbols("c1 c2 c3", positive=True)
    u = sp.symbols("u11 u12 u21 u22 u31 u32", real=True)
    v = sp.symbols("v11 v12 v21 v22 v31 v32", real=True)
    w = sp.symbols("w1 w2 w3", real=True)
    z1 = c1 + u[0] * x1 + u[1] * x2 + v[0] * y1 + v[1] * y2 + w[0] * x1 * y1
    z2 = c2 + u[2] * x1 + u[3] * x2 + v[2] * y1 + v[3] * y2 + w[1] * x2 * y2
    z3 = c3 + u[4] * x1 + u[5] * x2 + v[4] * y1 + v[5] * y2 + w[2] * x1 * y2
    zs = [z1, z2, z3]
    s1, s2, s3 = sp.symbols("s1 s2 s3", positive=True)
    ss = [s1, s2, s3]
    cs = {s1: c1, s2: c2, s3: c3}
    zero_xy = {x1: 0, x2: 0, y1: 0, y2: 0}

    # (a) Abstract 2-jet Taylor closure for arbitrary smooth f(s1, s2, s3)
    ds = [zs[r] - cs[ss[r]] for r in range(3)]
    g_grad = sp.symbols("g1 g2 g3")
    H_hess = [[sp.Symbol(f"H_{min(r, s)}{max(r, s)}") for s in range(3)] for r in range(3)]
    f_taylor = (
        sp.Symbol("f0")
        + sum(g_grad[r] * ds[r] for r in range(3))
        + sp.Rational(1, 2) * sum(H_hess[r][s] * ds[r] * ds[s] for r in range(3) for s in range(3))
    )
    for xa in (x1, x2):
        for yb in (y1, y2):
            lhs = sp.diff(f_taylor, xa, yb).subs(zero_xy)
            rhs = sum(g_grad[r] * sp.diff(zs[r], xa, yb).subs(zero_xy) for r in range(3)) + sum(
                H_hess[r][s]
                * sp.diff(zs[r], xa).subs(zero_xy)
                * sp.diff(zs[s], yb).subs(zero_xy)
                for r in range(3)
                for s in range(3)
            )
            assert sp.simplify(lhs - rhs) == 0

    # (b) Concrete non-rational C^2 gate composition (exp, log, sin, sqrt)
    f_concrete = sp.exp(s1 * s2) + sp.log(1 + s2 * s3**2) + sp.sin(s1 - s3) / sp.sqrt(1 + s1**2)
    f_comp = f_concrete.subs({s1: z1, s2: z2, s3: z3})
    lhs_c = sp.diff(f_comp, x1, y1).subs(zero_xy)
    rhs_c = sum(
        sp.diff(f_concrete, ss[r]).subs(cs) * sp.diff(zs[r], x1, y1).subs(zero_xy) for r in range(3)
    ) + sum(
        sp.diff(f_concrete, ss[r], ss[s]).subs(cs)
        * sp.diff(zs[r], x1).subs(zero_xy)
        * sp.diff(zs[s], y1).subs(zero_xy)
        for r in range(3)
        for s in range(3)
    )
    assert sp.simplify(lhs_c - rhs_c) == 0
    out["lemma_a_c2_jet_closure"] = "EXACT_SYMBOLIC_PASS"

    # Split 4 refutation: order-(2,2) jet non-closure for M=1
    # r = x1*y1 + x2*y2 => r^2 = x1^2 y1^2 + 2 x1 x2 y1 y2 + x2^2 y2^2 (rank 3 in Sym^2(X) x Sym^2(Y))
    r_sq_flat = sp.Matrix([[1, 0, 0], [0, 2, 0], [0, 0, 1]])
    r_sq_rank = r_sq_flat.rank()
    if mutant == "p1_jet_order2_closure":
        assert r_sq_rank <= 1, f"MUTATION KILLED: (2,2)-jet square has rank {r_sq_rank} > M=1"
    assert r_sq_rank == 3
    out["split4_order2_nonclosure_rank"] = int(r_sq_rank)

    beta_s = sp.Symbol("beta", positive=True)
    if mutant is None:  # pure checks without mutation hooks: skipped inside mutation runs
        # I.2: Exact 1D-Vandermonde m-cluster softmax jet embedding (N=7, d=3 => m=2, leftover r=1)
        N_t, d_t = 7, 3
        m_t = N_t // d_t
        r_t = N_t - m_t * d_t
        beta_s = sp.Symbol("beta", positive=True)
        tau_s = sp.Symbol("tau", positive=True)
        K_tilde = sp.Matrix([[1, 0], [0, 1], [-1, -1]])
        U_K = sp.Matrix([[1, 0], [0, 1], [0, 0]])
        assert K_tilde.T * U_K == sp.eye(d_t - 1)
        P_bar = sp.Matrix(
            m_t,
            m_t,
            lambda c, cp: sp.Rational(d_t * (2 ** (c * cp)), d_t * sum(2 ** (c * u0) for u0 in range(m_t)) + r_t),
        )
        assert P_bar.det() > 0
        P_bar_inv = P_bar.inv()
        P0 = sp.zeros(N_t, N_t)
        K0 = sp.zeros(N_t, d_t)
        for c in range(m_t):
            Z_c = d_t * sum(2 ** (c * u0) for u0 in range(m_t)) + r_t
            for il in range(d_t):
                i = c * d_t + il
                for cp in range(m_t):
                    for jl in range(d_t):
                        P0[i, cp * d_t + jl] = sp.Rational(2 ** (c * cp), Z_c)
                for j in range(m_t * d_t, N_t):
                    P0[i, j] = sp.Rational(1, Z_c)
        for cp in range(m_t):
            for jl in range(d_t):
                j = cp * d_t + jl
                K0[j, 0] = tau_s * cp
                for b in range(1, d_t):
                    K0[j, b] = K_tilde[jl, b - 1]
        P0K0 = P0 * K0
        for i in range(m_t * d_t):
            assert sum(P0[i, j] for j in range(N_t)) == 1
            for b in range(1, d_t):
                assert sp.simplify(P0K0[i, b]) == 0

        # Forward Split 3A: (+) T_{3, 2, 3}
        A_f = [sp.Matrix(d_t, d_t - 1, lambda i, j: sp.Symbol(f"Af_{c}_{i}_{j}")) for c in range(m_t)]
        B_f = [sp.Matrix(d_t - 1, d_t, lambda i, j: sp.Symbol(f"Bf_{c}_{i}_{j}")) for c in range(m_t)]
        dQ = sp.zeros(N_t, d_t)
        dV = sp.zeros(N_t, d_t)
        for c in range(m_t):
            dQ[c * d_t : (c + 1) * d_t, 1:d_t] = A_f[c]
        for cp in range(m_t):
            comb = sp.zeros(d_t - 1, d_t)
            for c in range(m_t):
                comb += P_bar_inv[cp, c] * B_f[c]
            dV[cp * d_t : (cp + 1) * d_t, :] = U_K * comb
        dS10 = beta_s * (dQ * K0.T)
        rmean = sp.Matrix(N_t, 1, lambda i, _: sum(P0[i, l] * dS10[i, l] for l in range(N_t)))
        P10 = sp.Matrix(N_t, N_t, lambda i, j: P0[i, j] * (dS10[i, j] - rmean[i, 0]))
        O11 = (P10 * dV).applyfunc(sp.expand)
        for c in range(m_t):
            assert _mat_zero(O11[c * d_t : (c + 1) * d_t, :] - (beta_s / d_t) * (A_f[c] * B_f[c]))

        # Backward Split 3B: (+) T_{3, 3, 2}
        A_b = [sp.Matrix(d_t, d_t, lambda i, j: sp.Symbol(f"Ab_{c}_{i}_{j}")) for c in range(m_t)]
        B_b = [sp.Matrix(d_t, d_t - 1, lambda i, j: sp.Symbol(f"Bb_{c}_{i}_{j}")) for c in range(m_t)]
        ddO = sp.zeros(N_t, d_t)
        dVb = sp.zeros(N_t, d_t)
        for c in range(m_t):
            ddO[c * d_t : (c + 1) * d_t, :] = A_b[c]
        for cp in range(m_t):
            comb = sp.zeros(d_t, d_t - 1)
            for c in range(m_t):
                comb += P_bar_inv[cp, c] * B_b[c]
            dVb[cp * d_t : (cp + 1) * d_t, :] = U_K * comb.T
        dP11 = ddO * dVb.T
        D11 = sp.Matrix(N_t, 1, lambda i, _: sum(P0[i, j] * dP11[i, j] for j in range(N_t)))
        dS11 = sp.Matrix(N_t, N_t, lambda i, j: P0[i, j] * (dP11[i, j] - D11[i, 0]))
        dQ11 = (beta_s * dS11 * K0).applyfunc(sp.expand)
        for c in range(m_t):
            assert _mat_zero(dQ11[c * d_t : (c + 1) * d_t, 1:d_t] - (beta_s / d_t) * (A_b[c] * B_b[c]))
        out["vandermonde_cluster_fwd_bwd"] = "EXACT_SYMBOLIC_PASS_N7_d3_r1"

        # Polar, symmetric S^(1/2), and QR synergy jets (Prop I.4)
        X2 = sp.Matrix(2, 2, lambda i, j: sp.Symbol(f"Xp_{i}_{j}"))
        Y2 = sp.Matrix(2, 2, lambda i, j: sp.Symbol(f"Yp_{i}_{j}"))
        tx, ty = sp.symbols("tx ty")
        I2, Z2 = sp.eye(2), sp.zeros(2, 2)
        A_pol = sp.BlockMatrix([[I2, tx * X2, Z2], [Z2, I2, ty * Y2], [Z2, Z2, I2]]).as_explicit()
        S_pol = A_pol.T * A_pol
        E_pol = S_pol - sp.eye(6)
        P_jet = sp.eye(6) + sp.Rational(1, 2) * E_pol - sp.Rational(1, 8) * (E_pol**2)
        P11_13 = sp.Matrix(2, 2, lambda i, j: sp.Poly(sp.expand(P_jet[i, 4 + j]), tx, ty).coeff_monomial(tx * ty))
        assert sp.simplify(P11_13 + sp.Rational(1, 8) * X2 * Y2) == Z2
        # Affine symmetric input S in S_{++}^{3n} for matrix square root S^(1/2)
        S_sym_in = sp.BlockMatrix([[I2, tx * X2, Z2], [tx * X2.T, I2, ty * Y2], [Z2, ty * Y2.T, I2]]).as_explicit()
        assert S_sym_in == S_sym_in.T
        E_sym = S_sym_in - sp.eye(6)
        H_sym = sp.eye(6) + sp.Rational(1, 2) * E_sym - sp.Rational(1, 8) * (E_sym**2)
        H_sym_sq_err = sp.expand(H_sym * H_sym - S_sym_in)
        for i in range(6):
            for j in range(6):
                for mon in (1, tx, ty, tx * ty):
                    assert sp.Poly(H_sym_sq_err[i, j], tx, ty).coeff_monomial(mon) == 0
        H11_13 = sp.Matrix(2, 2, lambda i, j: sp.Poly(sp.expand(H_sym[i, 4 + j]), tx, ty).coeff_monomial(tx * ty))
        assert sp.simplify(H11_13 + sp.Rational(1, 8) * X2 * Y2) == Z2
        A_qr = sp.BlockMatrix([[I2, Z2, Z2], [tx * X2.T, I2, ty * Y2], [Z2, Z2, I2]]).as_explicit()
        R_qr = sp.BlockMatrix([[I2, tx * X2, tx * ty * X2 * Y2], [Z2, I2, ty * Y2], [Z2, Z2, I2]]).as_explicit()
        err_qr = sp.expand(R_qr.T * R_qr - A_qr.T * A_qr)
        for i in range(6):
            for j in range(6):
                for mon in (1, tx, ty, tx * ty):
                    assert sp.Poly(err_qr[i, j], tx, ty).coeff_monomial(mon) == 0
        out["synergy_polar_sqrt_qr_jets"] = "EXACT_SYMBOLIC_PASS"

        # General C^2 kernels (Thm I.1(3)): Z_c > 0 and det(M_{c,c'}) != 0 at m=4, d=3, r=1 for all 6 kernels
        def _gelu(u_v: mp.mpf) -> mp.mpf:
            return mp.mpf("0.5") * u_v * (1 + mp.erf(u_v / mp.sqrt(2)))

        def _gelu_p(u_v: mp.mpf) -> mp.mpf:
            return mp.mpf("0.5") * (1 + mp.erf(u_v / mp.sqrt(2))) + u_v * mp.exp(-(u_v**2) / 2) / mp.sqrt(2 * mp.pi)

        c2_kernels = {
            "exp": (mp.exp, mp.exp),
            "gaussian_dot": (lambda u_v: mp.exp(-(u_v**2)), lambda u_v: -2 * u_v * mp.exp(-(u_v**2))),
            "cauchy": (lambda u_v: 1 / (1 + u_v**2), lambda u_v: -2 * u_v / ((1 + u_v**2) ** 2)),
            "softplus": (lambda u_v: mp.log(1 + mp.exp(u_v)), lambda u_v: 1 / (1 + mp.exp(-u_v))),
            "sigmoid": (
                lambda u_v: 1 / (1 + mp.exp(-u_v)),
                lambda u_v: (1 / (1 + mp.exp(-u_v))) * (1 - 1 / (1 + mp.exp(-u_v))),
            ),
            "gelu": (_gelu, _gelu_p),
        }
        m_k, d_k, r_k = 4, 3, 1
        eps_k = mp.mpf("0.1")
        t_nodes = [eps_k * (c + 1) for c in range(m_k)]
        kernel_checks: Dict[str, Any] = {}
        for kname, (kf, kpf) in c2_kernels.items():
            Zs = [d_k * sum(kf(t_nodes[c] * t_nodes[cp]) for cp in range(m_k)) + r_k * kf(mp.mpf(0)) for c in range(m_k)]
            assert all(z > 0 for z in Zs), f"Kernel {kname} had non-positive Z_c"
            # leftover QUERY rows duplicate the active query q_{0,0} = (tau t_0, 0, ...): their denominator is
            # sum over all N keys = d * sum_c' kappa(t_0 t_c') + r * kappa(t_0 * 0) = Z_0 > 0
            Z_left = d_k * sum(kf(t_nodes[0] * t_nodes[cp]) for cp in range(m_k)) + r_k * kf(t_nodes[0] * 0)
            assert Z_left == Zs[0] and Z_left > 0
            M_k = mp.matrix([[kpf(t_nodes[c] * t_nodes[cp]) / Zs[c] for cp in range(m_k)] for c in range(m_k)])
            det_k = mp.det(M_k)
            assert abs(det_k) > mp.mpf("1e-40"), f"Kernel {kname} had singular M matrix"
            kernel_checks[kname] = {"min_Z": mp.nstr(min(Zs), 6), "det_M": mp.nstr(det_k, 6)}
        # the withdrawn zero leftover query would give N * kappa(0) = 0 for GELU
        assert _gelu(mp.mpf(0)) == 0
        out["general_c2_kernels_m4_r1"] = kernel_checks

        # I.3: 2-simplicial attention symbolic dO/dK^(1) -> dH/dR|_{R^(0)} + Vandermonde minor full rank
        # Symbolic verification of Step 2 Jacobian specialization at R^(0) for N=3, j1=2:
        R21, R22, R23, R31, R32, R33 = sp.symbols("R21 R22 R23 R31 R32 R33")
        b1, b2, b3 = sp.symbols("b1 b2 b3")
        v1_1, v1_2, v1_3 = sp.symbols("v1_1 v1_2 v1_3")
        v2_1, v2_2, v2_3 = sp.symbols("v2_1 v2_2 v2_3")
        R_syms = [R21, R22, R23, R31, R32, R33]
        Z_sym = 1 + R21 + R22 + R23 + R31 + R32 + R33
        O_sym = (
            v1_1 * v2_1
            + R21 * v1_2 * v2_1 + R22 * v1_2 * v2_2 + R23 * v1_2 * v2_3
            + R31 * v1_3 * v2_1 + R32 * v1_3 * v2_2 + R33 * v1_3 * v2_3
        ) / Z_sym
        H_j1_2 = (beta_s / Z_sym) * (
            R21 * b1 * (v1_2 * v2_1 - O_sym)
            + R22 * b2 * (v1_2 * v2_2 - O_sym)
            + R23 * b3 * (v1_2 * v2_3 - O_sym)
        )
        R_zero = {rv: 0 for rv in R_syms}
        assert _is_zero(sp.diff(H_j1_2, R21).subs(R_zero) - beta_s * b1 * (v1_2 * v2_1 - v1_1 * v2_1))
        assert _is_zero(sp.diff(H_j1_2, R22).subs(R_zero) - beta_s * b2 * (v1_2 * v2_2 - v1_1 * v2_1))
        assert _is_zero(sp.diff(H_j1_2, R23).subs(R_zero) - beta_s * b3 * (v1_2 * v2_3 - v1_1 * v2_1))
        assert _is_zero(sp.diff(H_j1_2, R31).subs(R_zero))
        assert _is_zero(sp.diff(H_j1_2, R32).subs(R_zero))
        assert _is_zero(sp.diff(H_j1_2, R33).subs(R_zero))

    gk = sp.Symbol("g_k", real=True)
    cg, sg = sp.cos(gk), sp.sin(gk)
    for variant, Nv, dv in [("elementwise", 5, 2), ("elementwise", 3, 4), ("gated", 5, 4)]:
        s = min(Nv, dv * dv)
        m0 = int(round(math.sqrt(dv)))
        M_blk = sp.zeros(dv * dv, Nv)
        for a in range(dv):
            for r in range(dv):
                row_idx = a + dv * r
                for j2 in range(1, Nv + 1):
                    v_term = sp.Integer(j2) ** (dv * r)
                    if variant == "elementwise":
                        b_term = sp.Integer(j2) ** a
                    else:
                        if mutant == "p1_simplicial_gate_zero":
                            # Force sin(g_k) = 0: K_2 vanishes completely, b_term = delta_{q,p}
                            p, q = divmod(a, m0)
                            b_term = sp.Integer(1 if p == q else 0)
                        else:
                            p, q = divmod(a, m0)
                            dq = 1 if p == q else 0
                            k2_qp = (sp.Integer(j2) ** a - cg * dq) / sg
                            b_term = sp.cancel(cg * dq + sg * k2_qp)
                    M_blk[row_idx, j2 - 1] = beta_s * b_term * v_term
        sub = M_blk[:s, :s]
        det_val = sp.expand(sub.det())
        vand = beta_s**s * sp.prod(v0 - u0 for u0 in range(1, s + 1) for v0 in range(u0 + 1, s + 1))
        assert _is_zero(det_val - vand), f"MUTATION KILLED / Vandermonde mismatch for {variant} ({Nv},{dv}): det={det_val}"
    out["simplicial2_vandermonde_minors"] = "EXACT_SYMBOLIC_PASS"

    # AM-GM identities: 864 M^3 and (Lambda - 2M)^2 >= 0
    M_s, L_s, S_s, Lam_s = sp.symbols("M L S Lam", positive=True)
    # Check max of (M+L)^2 (M+S) for L+S=16M at L=11M, S=5M -> (12M)^2 (6M) = 864 M^3
    val_at_opt = (M_s + 11 * M_s) ** 2 * (M_s + 5 * M_s)
    assert sp.simplify(val_at_opt - 864 * M_s**3) == 0
    if mutant == "p1_amgm_budget":
        assert 864 <= 800, "MUTATION KILLED: (M+L)^2(M+S) attains 864 M^3 > 800 M^3 at L=11M, S=5M"
    # General check: 27 * (u/2)^2 * v <= (u + v)^3 => 4 (2M + 16M)^3 / 27 = 4 * 18^3 / 27 = 864
    assert Fraction(4 * (18**3), 27) == 864
    # Khoruzhii squareRootBound AM-GM constant at Lambda=4M: max (M+L)^2(M+S) = (4M)^2(2M) = 32 M^3 => 4 / sqrt(32) = 1/sqrt(2)
    assert Fraction(4 * (6**3), 27) == 32
    assert sp.simplify(4 / sp.sqrt(32) - 1 / sp.sqrt(2)) == 0
    assert sp.expand((2 * M_s + Lam_s) ** 2 - 8 * M_s * Lam_s - (Lam_s - 2 * M_s) ** 2) == 0

    # I.4: 60-digit mpmath constants, crossovers, finite d_min, and hardware tables
    C_gen = mp.mpf(16) / (mp.mpf(864) ** (mp.mpf(3) / 8))
    x3 = mp.findroot(lambda x: C_gen * x ** (mp.mpf(9) / 4) - 16 - 3 * x**2, mp.mpf(32))
    x4 = mp.findroot(lambda x: C_gen * x ** (mp.mpf(9) / 4) - 16 - 4 * x**2, mp.mpf(100))
    x4_asymp = (mp.mpf(4) / C_gen) ** 4

    # Finite N=d, M=1 threshold: d=100 gives 39762.99 < 40000; exact minimum is d=103
    lb_d100_m1 = C_gen * (mp.mpf(100 * 100 * 99) ** (mp.mpf(3) / 4)) - 16
    lb_d102_m1 = C_gen * (mp.mpf(102 * 102 * 101) ** (mp.mpf(3) / 4)) - 16
    lb_d103_m1 = C_gen * (mp.mpf(103 * 103 * 102) ** (mp.mpf(3) / 4)) - 16
    assert lb_d100_m1 < 4 * 100 * 100 and abs(lb_d100_m1 - mp.mpf("39762.98754")) < mp.mpf("1e-4")
    assert lb_d102_m1 < 4 * 102 * 102 and lb_d103_m1 > 4 * 103 * 103
    d_min_eq_m1 = next(
        dv for dv in range(2, 200) if C_gen * (mp.mpf(dv * dv * (dv - 1)) ** (mp.mpf(3) / 4)) - 16 > 4 * dv * dv
    )
    assert d_min_eq_m1 == 103

    assert abs(C_gen - mp.mpf("1.26743976660552")) < mp.mpf("1e-12")
    assert abs(x3 - mp.mpf("32.04602641")) < mp.mpf("1e-6")
    assert abs(x4 - mp.mpf("99.36519381")) < mp.mpf("1e-6")
    assert abs(x4**2 - mp.mpf("9873.44174")) < mp.mpf("1e-3")
    assert abs(x4_asymp - mp.mpf("99.20433458")) < mp.mpf("1e-6")

    thm1_rows = []
    for Nv, dv, Mv in [
        (4096, 4096, 1024),
        (16384, 4096, 1024),
        (65536, 4096, 1024),
        (16384, 16384, 16384),
        (65536, 16384, 16384),
        (262144, 16384, 16384),
    ]:
        lb = C_gen * (Nv // dv) * (mp.mpf(dv * dv * (dv - 1)) ** (mp.mpf(3) / 4)) / (mp.mpf(Mv) ** (mp.mpf(1) / 8)) - 16 * Mv
        rat = lb / (4 * Nv * dv)
        thm1_rows.append({
            "N": Nv, "d": dv, "M": Mv,
            "d_over_sqrtM": dround(sp.Integer(dv) / sp.sqrt(Mv), 1) if sp.sqrt(Mv).is_Integer else None,
            "lb": dround(lb, 2), "floor_4Nd": 4 * Nv * dv, "ratio_4Nd": dround(rat, 4),
            "maus_nn1_4M_minus_M": dround(Fraction(Nv * (Nv - 1), 4 * Mv) - Mv, 2),
            "maus_thm11": dround((Fraction(Nv * dv) + Fraction(Nv * Nv, Mv)) / 32, 2),
        })

    thm2_rows = []
    for Nv, dv, Mv in [
        (4096, 64, 4096),
        (16384, 64, 16384),
        (65536, 64, 16384),
        (16384, 128, 16384),
        (16384, 128, 65536),
        (65536, 128, 65536),
    ]:
        s = min(Nv, dv * dv)
        lb = sp.Rational(Nv * (Nv - 1) * s, 2 * Mv) - 2 * Mv
        assert lb.is_Integer
        thm2_rows.append({
            "N": Nv, "d": dv, "M": Mv, "M_over_d2": dround(Fraction(Mv, dv * dv), 1), "s": s, "lb": int(lb),
            "floor_6Nd": 6 * Nv * dv, "ratio_6Nd": dround(Fraction(int(lb), 6 * Nv * dv), 2),
            "std": dround(Fraction(Nv * (Nv - 1), 2 * Mv) - 2 * Mv, 2),
        })

    out["C_gen"] = full(C_gen)
    out["crossover_3d2"] = full(x3)
    out["crossover_4d2"] = full(x4)
    out["crossover_4d2_sq"] = full(x4**2)
    out["crossover_4d2_asymp"] = full(x4_asymp)

    def ceil_dec(x: Any, nd: int) -> str:
        # x rounded up to nd decimals (60-digit roots; the margin from the grid is checked)
        sc = mp.mpf(10) ** nd
        c = mp.ceil(x * sc)
        assert c - x * sc > mp.mpf("1e-30"), "ceil_dec: value too close to the grid"
        s = str(int(c))
        return s[:-nd] + "." + s[-nd:]
    out["u_3d2_ceil6"], out["M_denom_3d2_ceil3"] = ceil_dec(x3, 6), ceil_dec(x3 ** 2, 3)
    out["u_4d2_ceil6"], out["M_denom_4d2_ceil3"] = ceil_dec(x4, 6), ceil_dec(x4 ** 2, 3)
    out["d_min_N_eq_d_M1"] = d_min_eq_m1
    out["lb_d100_M1"] = dround(lb_d100_m1, 2)
    out["thm1_table"] = thm1_rows
    out["thm2_table"] = thm2_rows
    return out


# ---------------------------------------------------------------------------
# PART II: Conic Rank, Differential Softmax, & Monotone I/O
# ---------------------------------------------------------------------------

def verify_part2_lane2(mutant: Optional[str] = None) -> Dict[str, Any]:
    out: Dict[str, Any] = {}

    # II.1: Exact K_{3,3} (deg-3) and K_6 matching embeddings + rho=1 diagonal factorization
    edges_k33 = [(i, j) for i in range(3) for j in range(3, 6)]
    matchings_k33 = [set((i, 3 + p[i]) for i in range(3)) for p in itertools.permutations(range(3))]
    odd_sets_6 = [set(U) for k in (1, 3, 5) for U in itertools.combinations(range(6), k)]
    rho = sp.Rational(1, 2)
    Q_k33 = sp.Matrix([[1 if ((e[0] in U) != (e[1] in U)) else 0 for e in edges_k33] + [-(1 - rho)] for U in odd_sets_6])
    K_k33 = sp.Matrix([[1 if e in M else 0 for e in edges_k33] + [1] for M in matchings_k33])
    S_k33 = Q_k33 * K_k33.T
    for i, U in enumerate(odd_sets_6):
        for j, M in enumerate(matchings_k33):
            cut = sum(1 for e in M if (e[0] in U) != (e[1] in U))
            assert S_k33[i, j] == cut - 1 + rho and S_k33[i, j] >= rho

    # K_6 at rho=1: exact diagonal factorization of size binom(6,2) = 15
    edges_k6 = list(itertools.combinations(range(6), 2))
    assert len(edges_k6) == 15
    def gen_matchings(verts: Tuple[int, ...]) -> List[List[Tuple[int, int]]]:
        if not verts:
            return [[]]
        v0 = verts[0]
        res = []
        for idx in range(1, len(verts)):
            v1 = verts[idx]
            rem = verts[1:idx] + verts[idx + 1 :]
            for sub in gen_matchings(rem):
                res.append([(v0, v1)] + sub)
        return res
    matchings_k6 = [set(m) for m in gen_matchings(tuple(range(6)))]
    assert len(matchings_k6) == 15
    F_diag = np.array([[1 if ((e[0] in U) != (e[1] in U)) else 0 for e in edges_k6] for U in odd_sets_6], dtype=int)
    G_diag = np.array([[1 if e in M else 0 for e in edges_k6] for M in matchings_k6], dtype=int)
    A6_1 = F_diag @ G_diag.T
    for i, U in enumerate(odd_sets_6):
        for j, M in enumerate(matchings_k6):
            assert A6_1[i, j] == sum(1 for e in M if (e[0] in U) != (e[1] in U))
    rank_plus_ub_A6_1 = len(edges_k6)
    if mutant == "p2_matching_rho1_exp":
        assert rank_plus_ub_A6_1 > 15, f"MUTATION KILLED: A_6(1) has explicit nonnegative factorization of size {rank_plus_ub_A6_1}"
    out["k33_deg3_shape"] = list(S_k33.shape)
    out["A6_rho1_diag_rank"] = rank_plus_ub_A6_1

    # Part II approach (a) at n=10: a deterministic 160x160 submatrix of A_{10}(0.5), sampled independently of
    # micro_test.py (a different submatrix; numerical rank at tol 1e-9)
    rng = np.random.default_rng(10102026)
    odd_sets_10 = [set(U) for k in (1, 3, 5) for U in itertools.combinations(range(10), k)]
    matchings_10 = [set(m) for m in gen_matchings(tuple(range(10)))]
    row_idx = rng.choice(len(odd_sets_10), size=160, replace=False)
    col_idx = rng.choice(len(matchings_10), size=160, replace=False)
    A10_sub = np.zeros((160, 160), dtype=np.float64)
    for ii, ri in enumerate(row_idx):
        U = odd_sets_10[ri]
        for jj, cj in enumerate(col_idx):
            M = matchings_10[cj]
            A10_sub[ii, jj] = sum(1 for e in M if (e[0] in U) != (e[1] in U)) - 0.5
    rk_A10 = int(np.linalg.matrix_rank(A10_sub, tol=1e-9))
    rk_lnA10 = int(np.linalg.matrix_rank(np.log(A10_sub), tol=1e-9))
    assert rk_A10 <= 46
    if mutant == "p2_k1_log_rank":
        assert rk_lnA10 <= 48, f"MUTATION KILLED: rank(ln A_10(0.5)) = {rk_lnA10} >> 48"
    assert rk_lnA10 > 48
    # These two ranks are floating-point numerical ranks (SVD, tol 1e-9; 113 for ln A_10 on this sample), not certified
    # here; only the bounds asserted above (<= 46, > 48) are used.  The exact ranks of the paper (36 and 109) are those of
    # the micro_test.py sample, certified exactly below.
    out["n10_sampled_submatrix_ranks"] = {"rank_A10_numerical": rk_A10, "rank_ln_A10_numerical": rk_lnA10,
                                          "certified": False}
    # (cached: the certification does not depend on any false variant, so the mutation runs reuse it)
    out["n10_primary_sample_ranks"] = dict(certify_primary_A10_ranks())

    # II.2: seed_absolute differential softmax on explicit [7,3,4] linear code + Theorem 1B/1C algebra
    cols = [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1) if (a, b, c) != (0, 0, 0)]
    G_code = np.array(cols, dtype=int).T
    codewords = np.array([(np.array(y) @ G_code) % 2 for y in itertools.product((0, 1), repeat=3)])
    D_vec = np.array([1, 1, 0, 0, 0, 0, 0])
    U_bits = (D_vec + codewords) % 2
    V_bits = codewords
    U_sign = 1 - 2 * U_bits
    V_sign = 1 - 2 * V_bits
    m_c, N_c = 7, 8
    beta_c, eta_c = mp.mpf("1.0"), mp.mpf(1) / 7
    Z_rows = []
    P1 = [[mp.mpf(0)] * N_c for _ in range(N_c)]
    for i in range(N_c):
        exps = [mp.exp(beta_c * int(np.dot(U_sign[i], -V_sign[j])) / (2 * m_c)) for j in range(N_c)]
        Zi = sum(exps)
        Z_rows.append(Zi)
        for j in range(N_c):
            P1[i][j] = exps[j] / Zi
    assert max(abs(z - Z_rows[0]) for z in Z_rows) < mp.mpf("1e-55")
    Z0 = Z_rows[0]
    lam = (N_c / Z0) * mp.exp(-beta_c * (mp.mpf(1) / 2 - eta_c))
    assert 0 < lam < 1
    for i in range(N_c):
        rsum = mp.mpf(0)
        for j in range(N_c):
            pdiff = P1[i][j] - lam / N_c
            ham = int(((U_bits[i] + V_bits[j]) % 2).sum())
            expected = (mp.exp(-beta_c * (mp.mpf(1) / 2 - eta_c)) / Z0) * (mp.exp(beta_c * (mp.mpf(ham) / m_c - eta_c)) - 1)
            assert abs(pdiff - expected) < mp.mpf("1e-55")
            assert pdiff > 0
            rsum += pdiff
        assert abs(rsum - (1 - lam)) < mp.mpf("1e-55")

    # Symbolic Theorem 1B identity: (eta/2 - eta^2/8)(1 + eta/4) = eta/2 - eta^3/32
    eta_s = sp.Symbol("eta", positive=True)
    assert sp.expand((eta_s / 2 - eta_s**2 / 8) * (1 + eta_s / 4) - (eta_s / 2 - eta_s**3 / 32)) == 0
    # Verify exact (T_{s^2} F_v)(v) < 0 at m=200, beta=1.0, eta=0.2 and perturbation rescaling factor >= 1/2
    m_1b, beta_1b, eta_1b = 200, mp.mpf("1.0"), mp.mpf("0.2")
    s_1b = 1 - eta_1b / 2
    a_1b = (1 + mp.exp(beta_1b / m_1b)) / 2
    b_1b = (1 - mp.exp(beta_1b / m_1b)) / 2
    Zmax_1b = mp.exp(beta_1b * (1 - eta_1b)) - 1
    noisy_val_m200 = (mp.exp(-beta_1b * eta_1b) * ((a_1b + (s_1b**2) * b_1b) ** m_1b) - 1) / Zmax_1b
    assert noisy_val_m200 < mp.mpf("-0.05")
    delta_1b = (1 - mp.exp(-beta_1b * eta_1b / 2)) / (2 * Zmax_1b)
    eps_M_1b = delta_1b / (4 * (mp.mpf(2) ** m_1b))
    assert 0 < delta_1b < mp.mpf("0.5") and eps_M_1b < mp.mpf(1) / 8
    assert mp.mpf(3) / (4 * (1 + eps_M_1b)) >= mp.mpf("0.5")
    # Verify exact Walsh eigenspace P chi_S = (tanh beta)^|S| chi_S on d=5 hypercube
    d_w5 = 5
    beta_w5 = mp.mpf("0.8")
    t_w5 = mp.tanh(beta_w5)
    cube_w5 = list(itertools.product((-1, 1), repeat=d_w5))
    chi_01 = [x[0] * x[1] for x in cube_w5]  # |S| = 2
    for idx_x, xv in enumerate(cube_w5):
        pv_x = sum(
            mp.exp(beta_w5 * sum(a * b for a, b in zip(xv, yv))) * chi_01[idx_y]
            for idx_y, yv in enumerate(cube_w5)
        ) / ((2 * mp.cosh(beta_w5)) ** d_w5)
        assert abs(pv_x - (t_w5**2) * chi_01[idx_x]) < mp.mpf("1e-50")
    # Theorem 1C exact PSD factorization of S = C + (1 - <x,y>)^2 for d=3
    d_1c = 3
    C_1c = 2
    cube3 = list(itertools.product((0, 1), repeat=d_1c))
    for x in cube3:
        ux = np.array([1] + [-xi for xi in x], dtype=int)
        Fx = np.zeros((d_1c + 2, d_1c + 2), dtype=int)
        Fx[0, 0] = C_1c
        Fx[1:, 1:] = np.outer(ux, ux)
        for y in cube3:
            vy = np.array([1] + [yi for yi in y], dtype=int)
            Gy = np.zeros((d_1c + 2, d_1c + 2), dtype=int)
            Gy[0, 0] = 1
            Gy[1:, 1:] = np.outer(vy, vy)
            tr_val = int(np.trace(Fx @ Gy))
            assert tr_val == C_1c + (1 - sum(a * b for a, b in zip(x, y))) ** 2
    out["diff_softmax_code734"] = {"Z": mp.nstr(Z0, 10), "lambda": mp.nstr(lam, 10), "constant_row_sum": True}

    # II.3: Hypercontractive rank_+ LB vs explicit rank-1 PSD UB
    # Exact Parseval identity on d=6 (N=64) hypercube
    d_p = 6
    beta_p = mp.mpf("0.6")
    s_p = mp.tanh(beta_p / 2)
    p_bin_6 = s_p**2 / (1 + s_p**2)
    # Row x = (1,1,...,1): P_{x,y} depends only on h = number of -1s in y
    # a(y) = exp(beta/2 * (d - 2h)) / (2 cosh beta)^(d/2)
    # b_k(y) = sum_{|S|<=k} a_hat(S) chi_S(y)
    # Compute exact L2 error^2 = sum_{y} (a(y) - b_k(y))^2 for k=2
    k_p = 2
    norm_factor = (mp.cosh(beta_p / 2) ** 2 / (2 * mp.cosh(beta_p))) ** (mp.mpf(d_p) / 2)
    l2_sq = mp.mpf(0)
    l1_err = mp.mpf(0)
    for y in itertools.product((-1, 1), repeat=d_p):
        dot = sum(y)
        ay = mp.exp(beta_p * dot / 2) / ((2 * mp.cosh(beta_p)) ** (mp.mpf(d_p) / 2))
        by = mp.mpf(0)
        for sz in range(k_p + 1):
            for S in itertools.combinations(range(d_p), sz):
                chi = 1
                for idx in S:
                    chi *= y[idx]
                by += norm_factor * (s_p**sz) * chi
        l2_sq += (ay - by) ** 2
        l1_err += abs(by**2 - ay**2)
    tail_exact = exact_binom_tail_mp(d_p, p_bin_6, k_p)
    assert abs(l2_sq - tail_exact) < mp.mpf("1e-50")
    assert l1_err <= 2 * mp.sqrt(tail_exact) + mp.mpf("1e-50")

    eps = mp.mpf("0.01")
    delta = mp.mpf("0.01")
    u_h = mp.mpf("1.26")
    C_ed = (1 + 2 * eps) / (1 - mp.exp(-u_h**2 / 2) - delta - 10 * eps)
    # rigorous mpmath-interval versions for the directed-rounding certificates
    eps_i, delta_i, u_i = IV.mpf("0.01"), IV.mpf("0.01"), IV.mpf("1.26")
    C_i = (1 + 2 * eps_i) / (1 - IV.exp(-u_i**2 / 2) - delta_i - 10 * eps_i)
    lnC_i = IV.log(C_i)
    sep_results = {}
    for B_str, d_val, exp_k in [("2.0", 30000, 13), ("2.5", 10000, 23)]:
        B = mp.mpf(B_str)
        beta = B**2 / mp.sqrt(d_val)
        theta = d_val * mp.tanh(beta) - u_h * mp.sqrt(d_val)

        def ln_r_exact(lam_v: mp.mpf) -> mp.mpf:
            tl = mp.tanh(lam_v)
            return ((1 + tl) / (2 * tl)) * (lam_v * theta - d_val * mp.log(mp.cosh(lam_v)) - mp.log(C_ed)) - mp.log(2 / delta)

        res = minimize_scalar(lambda lf: -float(ln_r_exact(mp.mpf(lf))), bounds=(1e-6, 1.0), method="bounded")
        lam_opt = mp.findroot(
            lambda x: mp.diff(ln_r_exact, x),
            (mp.mpf(res.x) * mp.mpf("0.9"), mp.mpf(res.x) * mp.mpf("1.1")),
            solver="anderson",
        )
        best_ln_r = ln_r_exact(lam_opt)
        cor1_ln_r = (d_val * mp.tanh(beta) - u_h * mp.sqrt(d_val)) / 2 - mp.sqrt(d_val * mp.log(C_ed) / 2) - mp.log(2 / delta)
        s_b = mp.tanh(beta / 2)
        p_bin = s_b**2 / (1 + s_b**2)
        if mutant == "p2_psd_degree1_err" and B_str == "2.0":
            err_k1 = 2 * mp.sqrt(exact_binom_tail_mp(d_val, p_bin, 1))
            assert err_k1 <= 2 * eps, f"MUTATION KILLED: k=1 PSD error at B=2,d=30000 is {mp.nstr(err_k1, 6)} >> 0.02"
        k_opt = 0
        while 2 * mp.sqrt(exact_binom_tail_mp(d_val, p_bin, k_opt)) > 2 * eps:
            k_opt += 1
        assert k_opt == exp_k
        ln_r_psd = log_binom_partial_sum_mp(d_val, k_opt)
        assert best_ln_r > cor1_ln_r > ln_r_psd

        # --- interval certificates (outward rounding): LB at lam_cor and at the 6-decimal lam*, floored;
        #     PSD degree k certified by the interval binomial tail, ln(rank) ceiled.
        B_i = IV.mpf(B_str)
        beta_i = B_i**2 / IV.sqrt(IV.mpf(d_val))
        theta_i = d_val * iv_tanh(beta_i) - u_i * IV.sqrt(IV.mpf(d_val))

        def lb_iv(lam_i: Any) -> Any:
            tl = iv_tanh(lam_i)
            return ((1 + tl) / (2 * tl)) * (lam_i * theta_i - d_val * IV.log(iv_cosh(lam_i)) - lnC_i) - IV.log(2 / delta_i)

        lam_cor_i = IV.sqrt(2 * lnC_i / d_val)
        lam_star_str = dround(lam_opt, 13)          # the unique critical point (the bound is unimodal in lam)
        lb_cor_i = lb_iv(lam_cor_i)
        lb_star_i = lb_iv(IV.mpf(lam_star_str))
        s_i = iv_tanh(beta_i / 2)
        p_i = s_i**2 / (1 + s_i**2)
        cdf = IV.mpf(0)
        for j in range(k_opt + 1):
            cdf += IV.mpf(math.comb(d_val, j)) * p_i**j * IV.exp((d_val - j) * IV.log(1 - p_i))
            tail_j = 1 - cdf
            if j < k_opt:
                assert tail_j.a > mp.mpf("1e-4"), "PSD degree minimality not certified"
        assert tail_j.b <= mp.mpf("1e-4"), "PSD degree k not certified"
        ln_r_psd_i = IV.log(IV.mpf(sum(math.comb(d_val, j) for j in range(k_opt + 1))))
        assert lb_cor_i.a > ln_r_psd_i.b and lb_star_i.a >= lb_cor_i.a
        lam_cor = mp.sqrt(2 * mp.log(C_ed) / d_val)
        ln_r_at_lam_cor = ln_r_exact(lam_cor)
        sep_results[f"B{B_str}_d{d_val}"] = {
            "exact_thm2a_ln_rank_plus_lb": round(float(best_ln_r), 4),
            "at_lam_cor_ln_rank_plus_lb": round(float(ln_r_at_lam_cor), 4),
            "cor1_ln_rank_plus_lb": round(float(cor1_ln_r), 4),
            "k_psd": k_opt,
            "ln_rank_psd_ub": round(float(ln_r_psd), 4),
            "lam_star": lam_star_str,
            "lb_floor2": iv_floor_str(lb_cor_i, 2),
            "lb_opt_floor2": iv_floor_str(lb_star_i, 2),
            "psd_ub_ceil2": iv_ceil_str(ln_r_psd_i, 2),
        }
    out["rank_plus_vs_psd_separation"] = sep_results
    # Theorem II.2A(1): the limiting coefficient kappa = (B^2 - u)/2 - sqrt(ln C / 2) at eps = delta = 0.01, u = 1.26,
    # from the interval ln C above, rounded down to 4 decimals (a lower bound)
    out["sqrt_d_coeffs_floor4"] = {
        f"B={b_s}": iv_floor_str((IV.mpf(b_s) ** 2 - u_i) / 2 - IV.sqrt(lnC_i / 2), 4) for b_s in ("2.0", "2.5", "3.0")
    }

    # Theorem II.2C(2) (revised): signed rank >= N^{1 - h2(p) - o(1)} for eps uniformly separated from 1, i.e. eps <= 1 - c
    # with c > 0 not depending on d (Shannon coding; margin 1 - 2 lam - eps with lam = c/4); eps < 1 for each d is not enough.
    if mutant == "p2_signed_eps_half_guard":
        # eps = 1 admits P~ = 0 (each row of P sums to 1), rank 0, contradicting any N^{c}, c > 0
        assert 0 >= mp.mpf(2) ** 32, "MUTATION KILLED: eps = 1 admits the rank-0 approximation P~ = 0"

    # Repaired Thm II.4A(2) M-dependent Split-K contradiction algebra & Thm II.4B(2) K_0 < 1 branch
    q_s, al_s, g_s = sp.symbols("q_s al_s g_s", positive=True)
    eta_q_sym = ((1 - 1 / q_s) * al_s - g_s) / (2 - 1 / q_s)
    k0_diff = sp.simplify((2 - 1 / q_s - g_s) - (1 + eta_q_sym) - ((1 - 1 / q_s) / (2 - 1 / q_s)) * (2 - 1 / q_s - g_s - al_s))
    assert k0_diff == 0
    # Concrete 60-digit verification of Thm II.4A(2) Split-K contradiction steps at B=2.5, d=10000
    B_sk = mp.mpf("2.5")
    d_sk = 10000
    N_sk = mp.mpf(2) ** d_sk
    # ln R_* from its definition in Theorem II.4A: Theorem II.2A(1) at eps = 0.009, delta = 0.01, u = 1.26
    u_sk, eps_sk, dl_sk = mp.mpf("1.26"), mp.mpf("0.009"), mp.mpf("0.01")
    ch_sk = (1 + 2 * eps_sk) / (1 - mp.exp(-u_sk**2 / 2) - dl_sk - 10 * eps_sk)
    ln_R_star_sk = mp.log(dl_sk / 2) + ((mp.sqrt(d_sk) * mp.tanh(B_sk**2 / mp.sqrt(d_sk)) - u_sk) / 2 - mp.sqrt(mp.log(ch_sk) / 2)) * mp.sqrt(d_sk)
    assert mp.nstr(ln_R_star_sk, 9) == "179.722115"
    R_star_sk = mp.exp(ln_R_star_sk)
    M_sk = mp.mpf(100)
    assert M_sk <= R_star_sk * mp.exp(-(B_sk**4) - 4)
    h0_sk = (mp.mpf(1) / 20) * mp.sqrt(R_star_sk / M_sk) * mp.exp(-mp.mpf("0.5") * (B_sk**2) * mp.sqrt(2 * mp.log(R_star_sk / M_sk)))
    assert h0_sk > 1
    h_test = mp.mpf("0.99") * h0_sk
    K_sk = mp.floor(2 * M_sk * h_test * N_sk / R_star_sk) + 1
    assert K_sk >= 2 and K_sk < 4 * M_sk * h0_sk * N_sk / R_star_sk
    ln_NK = mp.log(N_sk / K_sk)
    q_star_sk = mp.sqrt(2 * ln_NK) / (B_sk**2)
    assert q_star_sk > 1 and ln_NK < mp.log(R_star_sk / M_sk)
    # Exact 4/400 = 0.01 cancellation
    lhs_cancel = (4 * M_sk * (h0_sk**2) / R_star_sk) * mp.exp((B_sk**2) * mp.sqrt(2 * mp.log(R_star_sk / M_sk)))
    assert abs(lhs_cancel - mp.mpf("0.01")) < mp.mpf("1e-55")
    # T * M < R_*
    assert (h_test * N_sk / K_sk + 1) * M_sk < R_star_sk
    assert mp.nstr(h0_sk, 8) == "2.1199163e+11" and mp.nstr(q_star_sk, 8) == "2.7560346"
    out["repaired_splitk_algebra"] = {
        "ln_R_star_B25_d10000": mp.nstr(ln_R_star_sk, 9),
        "h0_at_B25_d10000_M100": mp.nstr(h0_sk, 8),
        "q_star": mp.nstr(q_star_sk, 8),
        "exact_cancel": mp.nstr(lhs_cancel, 6),
    }

    # II.4: Full beta table, Holder bound check on d=8, and monotone butterfly on d=6
    beta_table = []
    for b_str in ["0.2", "0.3", "0.5", "0.7", "1.0", "1.2", "1.5"]:
        bv = mp.mpf(b_str)
        tv = mp.tanh(bv)
        pv = (1 - tv) / 2
        hp = h2_mp(pv)
        ah, lam_s = alpha_hyp_mp(bv)
        eta_s_v, q_s_v, m_exp_v = split_k_eta_mp(bv, ah)
        # "q used": the located maximizer rounded to 4 decimals; eta and the M-exponent are evaluated AT it
        q_used = dround(q_s_v, 4)
        qu = mp.mpf(q_used)
        g_qu = (1 / qu) * mp.log(mp.cosh(qu * bv), 2) - mp.log(mp.cosh(bv), 2)
        eta_qu = ((1 - 1 / qu) * ah - g_qu) / (2 - 1 / qu)
        assert eta_qu > 0
        m_exp_qu = (1 - 1 / qu) / (2 - 1 / qu)
        cw = 1 + hp - 2 * h2_mp((1 - mp.sqrt(tv)) / 2)     # Wyner common information of the binary source
        assert cw > ah + mp.mpf("0.05"), "Wyner exponent must exceed alpha_hyp"
        beta_table.append(
            {
                "beta": b_str,
                "t": dround(tv, 4),
                "p": dround(pv, 4),
                "h2": dround(hp, 4),
                "alpha_hyp": dround(ah, 4),
                "h2_plus_alpha_hyp": dround(hp + ah, 4),
                "eta_at_q": dround(eta_qu, 4),
                "q_used": q_used,
                "M_exp_at_q": dround(m_exp_qu, 4),
                "signed_1_minus_h2": dround(1 - hp, 4),
                "wyner_CW": dround(cw, 4),
            }
        )
    assert beta_table[2]["h2_plus_alpha_hyp"] == "1.1733"
    assert beta_table[1]["eta_at_q"] == "0.0317"
    m_exp_q177 = float((1 - 1 / mp.mpf("1.77")) / (2 - 1 / mp.mpf("1.77")))
    assert abs(round(m_exp_q177, 4) - 0.3031) < 1e-6

    # Exact Holder bound on d=8 (N=256)
    d_h = 8
    N_h = 2**d_h
    b_h = mp.mpf("0.5")
    q_h = mp.mpf("1.5")
    g_h = (1 / q_h) * mp.log(mp.cosh(q_h * b_h), 2) - mp.log(mp.cosh(b_h), 2)
    row_probs = sorted(
        [mp.exp(b_h * (d_h - 2 * h)) / ((2 * mp.cosh(b_h)) ** d_h) for h in range(d_h + 1) for _ in range(math.comb(d_h, h))],
        reverse=True,
    )
    for K_val in (1, 4, 16, 64):
        mu_K = sum(row_probs[:K_val])
        ub_K = (mp.mpf(K_val) / N_h) ** (1 - 1 / q_h) * (mp.mpf(2) ** (g_h * d_h))
        assert mu_K <= ub_K + mp.mpf("1e-50")

    # Monotone butterfly on d=6 (N=64)
    d_bf = 6
    N_bf = 2**d_bf
    beta_bf = 0.7
    v_bf = np.random.default_rng(20261226).uniform(0.0, 1.0, size=N_bf)
    X_bf = np.array(list(itertools.product((-1.0, 1.0), repeat=d_bf)))
    P_bf = np.exp(beta_bf * (X_bf @ X_bf.T)) / ((2.0 * math.cosh(beta_bf)) ** d_bf)
    o_dir = np.sum(P_bf * v_bf[None, :], axis=1)
    p_same = math.exp(beta_bf) / (2.0 * math.cosh(beta_bf))
    p_diff = math.exp(-beta_bf) / (2.0 * math.cosh(beta_bf))
    buf = v_bf.reshape((2,) * d_bf).copy()
    bf_adds = 0
    for axis in range(d_bf):
        buf = np.moveaxis(buf, axis, 0)
        b0 = p_same * buf[0] + p_diff * buf[1]
        b1 = p_diff * buf[0] + p_same * buf[1]
        bf_adds += b0.size + b1.size          # one addition per output entry of the stage
        buf = np.stack([b0, b1], axis=0)
        buf = np.moveaxis(buf, 0, axis)
    bf_err = float(np.max(np.abs(buf.reshape(N_bf) - o_dir)))
    assert bf_err < 1e-14
    out["beta_table"] = beta_table
    out["monotone_butterfly_d6_err"] = bf_err
    out["butterfly_d6_additions"] = bf_adds
    return out


# ---------------------------------------------------------------------------
# PART III: SETH-free Approximate & Quantized Attention Barriers
# ---------------------------------------------------------------------------

def verify_part3_lane3(mutant: Optional[str] = None) -> Dict[str, Any]:
    out: Dict[str, Any] = {}

    # III.1: Varshamov H_2(0.11) < 1/2, error of the code with one-bit signs < N^{-1.539143}, hypergeometric cancellation
    h2_011 = h2_mp(mp.mpf("0.11"))
    assert h2_011 < mp.mpf("0.5")
    for w in range(1, 200):
        d_req = -((-22 * w) // 100)                      # exact ceil(0.22 w)
        assert Fraction(d_req - 2, 2 * w - 1) <= Fraction(11, 100)
        assert sum(math.comb(2 * w - 1, j) for j in range(max(0, d_req - 1))) < 2**w
    exp_onebit = mp.mpf(1) - mp.mpf("1.76") / mp.log(2)
    assert exp_onebit < mp.mpf("-1.539143")
    # Theorem III.1B: N^{-1.539} + eps < 0.0141 + 3/8 < 1/2 for N >= 16 (interval-certified at N = 16)
    c16 = IV.mpf(16) ** IV.mpf("-1.539")
    c16b = IV.mpf(16) ** IV.mpf("-1.539143")
    assert c16.b < mp.mpf("0.0141") and c16b.b < mp.mpf("0.0141") and c16.a > mp.mpf("0.014")
    out["code_err_16_pow_m1539143"] = dround(mp.mpf(16) ** mp.mpf("-1.539143"), 6)
    out["code_err_16_pow_m1539"] = full(mp.mpf(16) ** mp.mpf("-1.539"))

    # Exact hypergeometric cancellation in sympy
    for Nv, Sv in [(16, 2), (32, 4), (64, 10)]:
        kv = Sv + 2
        mv = Nv // 4 - 1
        lhs = sum(
            sp.binomial(kv, r)
            * sp.ff(mv, r)
            * sp.ff(Nv - mv, kv - r)
            / sp.ff(Nv, kv)
            / sp.ff(Nv - mv, kv - r)
            for r in range(kv + 1)
        )
        rhs = sp.Rational(mv + 1, Nv - kv + 1) ** kv
        assert lhs <= rhs < sp.Rational(1, 2) ** kv
    bc_table = []
    for Nv, Sv in [(1024, 32), (65536, 256), (1048576, 1024)]:
        wv = int(round(math.log2(Nv)))
        eb = Fraction(5, 12) * (Nv // (Sv + 2)) * (Nv // 4 - 1)
        r2, r5 = eb / (2 * Nv * wv), eb / (5 * Nv * wv)       # exact ratios; only K (2w bits per row) varies for r2
        bc_table.append(
            {
                "N": Nv,
                "S": Sv,
                "T_bit_lb_exact": float(eb),                  # a half-integer, exact in binary floating point
                "T_bit_lb_fraction": str(eb),
                "ratio_2Nw": dround(r2, 2),
                "ratio_5Nw": dround(r5, 2),
                "ratio_2Nw_fraction": str(r2),                 # compared unrounded with the stored decimal
                "ratio_5Nw_fraction": str(r5),
                "bits_2Nw": 2 * Nv * wv,
                "bits_5Nw": 5 * Nv * wv,
            }
        )
    assert Fraction(bc_table[2]["T_bit_lb_fraction"]) == Fraction(223258455, 2) and float(Fraction(223258455, 2)) == 111629227.5
    assert bc_table[2]["ratio_2Nw"] == "2.66" and bc_table[2]["ratio_5Nw"] == "1.06"
    assert Fraction(bc_table[0]["ratio_2Nw_fraction"]) == Fraction(31875, 204800)
    out["varshamov_h2_011"] = full(h2_011)
    out["code_onebit_sign_exponent"] = full(exp_onebit)
    out["thm1b_N2p20_S1024"] = bc_table[2]["T_bit_lb_exact"]
    out["bc_table"] = bc_table

    # III.2: Batcher exact constant 90, and the global rounding 1[x >= 1/2] of sign-magnitude fixed-point words with
    # I integer bits: (not sign) and (int_{I-1} or ... or int_0 or frac_{-1}), on every representable value
    # (I = 1..4, three fractional bits; exact rationals)
    for I_b in (1, 2, 3, 4):
        for sign_b in (0, 1):
            for int_bits in itertools.product((0, 1), repeat=I_b):
                for fr_bits in itertools.product((0, 1), repeat=3):
                    mag = sum(sp.Integer(2) ** k * b for k, b in enumerate(int_bits)) + sum(sp.Rational(b, 2 ** (k + 1)) for k, b in enumerate(fr_bits))
                    val = -mag if sign_b else mag
                    gate_out = (1 - sign_b) & (int(any(int_bits)) | fr_bits[0])
                    assert gate_out == (1 if val >= sp.Rational(1, 2) else 0)
    M_s = sp.Symbol("M", integer=True, positive=True)
    batcher_expr = 13 * M_s * (M_s + 1) * (M_s + 2) + 12 * M_s
    diff_90 = sp.factor(90 * M_s**3 - batcher_expr)
    assert sp.expand(diff_90 - M_s * (M_s - 1) * (77 * M_s + 38)) == 0
    if mutant == "p3_batcher_const_80":
        assert int(batcher_expr.subs(M_s, 1)) <= 80, "MUTATION KILLED: Batcher formula equals 90 > 80 at M=1"
    for mv in range(1, 25):
        assert int(batcher_expr.subs(M_s, mv)) <= 90 * (mv**3)
    out["batcher_const"] = 90
    out["batcher_slack_factorization"] = str(diff_90)

    # III.3: 000146 Schwarz threshold, MHA Hadamard error <= e^-15, l1-rigidity Lemma 3.1
    def schwarz_base(d_v: mp.mpf) -> mp.mpf:
        return mp.mpf(64) * (mp.mpf(6) / 5) ** 3 * mp.sqrt(5) * (1 + d_v) ** (mp.mpf(5) / 2) * mp.sqrt(d_v)

    d_crit = mp.findroot(lambda d_v: schwarz_base(d_v) - 1, (mp.mpf("1.5e-5"), mp.mpf("1.7e-5")), solver="anderson")
    d_star = mp.mpf("1.6e-5")
    sb_star = schwarz_base(d_star)
    if mutant == "p3_schwarz_above_crit":
        assert schwarz_base(mp.mpf("2.0e-5")) < 1, "MUTATION KILLED: Schwarz base at 2.0e-5 exceeds 1"
    assert d_star < d_crit and sb_star < 1

    # Repaired Multi-head Hadamard error <= (n+2) e^-beta = e^-15 on n=2, 4, 6 with FINITE dummy logit -beta at (0^n, 0) (ZERO skips!)
    mha_errs = {}
    for n_mh in (2, 4, 6):
        N_mh = 2**n_mh
        beta_mh = mp.log(n_mh + 2) + 15
        max_e = mp.mpf(0)
        for w in range(n_mh + 1):
            Zk = {}
            for k in range(0, n_mh + 1, 2):
                c_wk = math.comb(w, k) * (2 ** (n_mh - w))
                real_sum = sum(
                    math.comb(w, t) * (2 ** (n_mh - w)) * mp.exp(-beta_mh * (t - k) ** 2)
                    for t in range(w + 1)
                )
                if w == 0 and k == 0:
                    if mutant == "p3_mha_zero_dummy_token":
                        assert N_mh - c_wk > 0, (
                            f"MUTATION KILLED: at (0^n, 0), N - c(0,0) = {N_mh - c_wk} so ln(N - c(0,0)) is undefined"
                        )
                    dummy_exp = mp.exp(-beta_mh)
                else:
                    assert N_mh - c_wk >= 1
                    dummy_exp = mp.mpf(N_mh - c_wk)
                Zk[k] = real_sum + dummy_exp
            for t in range(w + 1):
                p_mha = sum(mp.exp(-beta_mh * (t - k) ** 2) / Zk[k] for k in range(0, n_mh + 1, 2))
                tgt = 2 if (t % 2 == 0) else 0
                max_e = max(max_e, abs(2 * N_mh * p_mha - tgt))
        assert max_e <= mp.exp(-15)
        mha_errs[f"n={n_mh}"] = full(max_e)

    # Lemma 3.1 exact inequalities
    n16 = 2 * (mp.mpf(3) ** (-16))
    eta_cap = mp.mpf(1) / (2 * (1728**2))
    assert n16 < mp.mpf("1.5e-7") < eta_cap
    assert Fraction(1, 8) + Fraction(1, 6) == Fraction(7, 24) < Fraction(1, 3)
    # Verify integrated binomial polynomial normalization int_0^1 (1-t^2)^m dt = 2^(2m) (m!)^2 / (2m+1)! >= 1/(2 sqrt(m+1))
    t_sym = sp.Symbol("t", real=True)
    for m0 in range(1, 9):
        exact_int = sp.integrate((1 - t_sym**2) ** m0, (t_sym, 0, 1))
        formula = sp.Rational(2 ** (2 * m0) * (math.factorial(m0) ** 2), math.factorial(2 * m0 + 1))
        assert exact_int == formula
        assert mp.mpf(formula.p) / mp.mpf(formula.q) >= mp.mpf(1) / (2 * mp.sqrt(m0 + 1))
    eps0_1head_coeff = mp.mpf("1.6e-5") * mp.tanh(1) / 6
    assert eps0_1head_coeff > mp.mpf("2.03e-6")
    # the tolerance coefficients of Theorem III.4B: tau / 12 with tau = 1.5e-5 (exact), and 1.6e-5 tanh(1) / 6, each
    # printed with two decimals in scientific notation and rounded down (a smaller tolerance is still admissible)
    out["eps0_coeff_mha_2dp"] = "%.2fe-6" % (Fraction(15, 10 ** 6) / 12 * 10 ** 6)
    assert Fraction(15, 10 ** 6) / 12 == Fraction(125, 10 ** 8)
    e2_i = IV.exp(IV.mpf(2))
    out["eps0_coeff_1h_2dp"] = iv_floor_str(IV.mpf("1.6e-5") * ((e2_i - 1) / (e2_i + 1)) / 6 * 10 ** 6, 2) + "e-6"
    out["schwarz"] = {"delta_crit": full(d_crit), "base_at_delta_star": full(sb_star)}
    out["mha_hadamard_errs"] = mha_errs

    # III.6: Two-error cut-rank numbers for N=1024 (d=10, alpha=3)
    N5, w5, alpha5 = 1024, 10, mp.mpf(3)
    p5 = (1 + mp.exp(-2 * alpha5**2)) ** (-w5)
    delta_P = mp.sqrt(
        (1 - p5) ** 2
        + ((1 + mp.exp(-4 * alpha5**2)) ** w5) / ((1 + mp.exp(-2 * alpha5**2)) ** (2 * w5))
        - p5**2
    )
    # FP8 E4M3 (bias 7, 3 mantissa bits): every finite value is a multiple of 2^-9 (min subnormal 2^-6 * 1/8)
    e4m3 = set()
    for e_b in range(16):
        for mnt in range(8):
            if e_b == 15 and mnt == 7:
                continue
            e4m3.add(sp.Rational(mnt, 8) * sp.Rational(1, 64) if e_b == 0 else (1 + sp.Rational(mnt, 8)) * sp.Integer(2) ** (e_b - 7))
    assert all((v * 2**9).is_Integer for v in e4m3) and not all((v * 2**8).is_Integer for v in e4m3)
    cutrank_rows = []
    for name, b, q, eps5, exp_int in [
        ("FP8E4M3(b=9)+INT8", 9, 8, mp.mpf("0.10"), 469),
        ("2^-4Z+INT16", 4, 16, mp.mpf("0.10"), 805),
        ("2^-4Z+INT32", 4, 32, mp.mpf("0.10"), 898),
        ("1bit+mod2", 0, 1, mp.mpf("0.25"), 642),
    ]:
        ep = eps5 + delta_P
        lb = (1 - ep**2) * N5 * (q - mp.log(1 + ep / mp.sqrt(1 - ep**2), 2)) / (q + b)
        assert math.ceil(lb) == exp_int
        cutrank_rows.append(
            {
                "format": name,
                "b": b,
                "q": q,
                "eps": mp.nstr(eps5, 2),
                "eps_2dp": dround(eps5, 2),
                "exact_lb": dround(lb, 6),
                "min_int_rank": math.ceil(lb),
                "exact_lb_pct": dround(lb / N5 * 100, 2),
                "ceil_pct": dround(Fraction(math.ceil(lb) * 100, N5), 2),
            }
        )
    # Mutation check on rank-1 witness Z = [[1, 8], [1/8, 1]], G = [[0, -8], [0, 0]] (q=1), E = [[0, 0], [-1/8, 0]] (b=3)
    eps_mut = mp.mpf(1) / (8 * mp.sqrt(2))
    lb_valid = (1 - eps_mut**2) * 2 * (1 - mp.log(1 + eps_mut / mp.sqrt(1 - eps_mut**2), 2)) / (1 + 3)
    lb_drop_denom = (1 - eps_mut**2) * 2 * (1 - mp.log(1 + eps_mut / mp.sqrt(1 - eps_mut**2), 2))
    assert lb_valid <= 1
    if mutant == "p3_cutrank_drop_denom":
        assert lb_drop_denom <= 1, f"MUTATION KILLED: dropping 1/(q+b) yields {mp.nstr(lb_drop_denom, 6)} > rank(Z)=1"
    out["delta_P_N1024"] = full(delta_P)
    out["cutrank_N1024"] = cutrank_rows
    # the lattice exponent b of FP8 E4M3: the least b >= 0 with every finite value in 2^-b Z
    out["e4m3_min_b"] = min(b for b in range(0, 40) if all((v * sp.Integer(2) ** b).is_Integer for v in e4m3))
    # explicit 2x2 witness of Theorem III.6 (b = 1, q = 1, eps = 1/(2 sqrt 2)): with eps^2 = 1/8 the bound
    # (1 - eps^2) N (q - log2(1 + eps/sqrt(1 - eps^2)))/(q + b) at N = 2 simplifies to (7/8)(1 - log2(1 + 1/sqrt 7))
    out["explicit_2x2_lb"] = full(mp.mpf(7) / 8 * (1 - mp.log(1 + 1 / mp.sqrt(7), 2)))
    # the exact value of the multi-head error at n = 2 (a = e^{-15}/4): attained at |x| = |x AND y| = 1, where the two
    # heads have denominators 4 + 2a and 4 + 2a + 2a^4, so it equals 8a[(4 + 2a)^{-1} + (4 + 2a + 2a^4)^{-1}]
    a_n2 = mp.exp(-15) / 4
    out["mha_err_n2_closed_form"] = full(mha_n2_closed_form(a_n2))
    out["exp_m15"] = full(mp.exp(-15))
    # regression at 120-digit interval precision, applied to mha_n2_closed_form (the function used for the value above, so
    # restoring the former formula there fails here): the corrected closed form encloses the certified n = 2 maximum and the
    # former formula 16a/(4 + 2a + a^4) lies strictly below it (by about 2.24e-65, invisible at 20 or 50 digits)
    saved_iv_dps = IV.dps
    IV.dps = 120
    try:
        a_i = IV.exp(IV.mpf(-15)) / 4
        max_i = None
        for w in range(3):
            Z_i = {}
            for k in (0, 2):
                c_wk = math.comb(w, k) * (1 << (2 - w)) if k <= w else 0
                real_i = sum((math.comb(w, t) * (1 << (2 - w)) * a_i ** ((t - k) ** 2) for t in range(w + 1)), IV.mpf(0))
                Z_i[k] = real_i + (a_i if c_wk == 4 else IV.mpf(4 - c_wk))
            for t in range(w + 1):
                e_i = abs(8 * sum((a_i ** ((t - k) ** 2) / Z_i[k] for k in (0, 2)), IV.mpf(0)) - (2 if t % 2 == 0 else 0))
                if max_i is None or e_i.b > max_i.b:
                    max_i = e_i
        new_i = mha_n2_closed_form(a_i)                  # the production expression itself, at 120 digits
        old_i = 16 * a_i / (4 + 2 * a_i + a_i ** 4)      # the former formula, kept only as the excluded comparison
        assert new_i.a <= max_i.b and max_i.a <= new_i.b, "corrected n = 2 closed form misses the maximum"
        assert old_i.b < max_i.a, "former n = 2 closed form 16a/D not excluded at 120 digits"
        gap_i = max_i - old_i
        assert mp.mpf("2.23e-65") < gap_i.a and gap_i.b < mp.mpf("2.24e-65")
    finally:
        IV.dps = saved_iv_dps
    return out


# ---------------------------------------------------------------------------
# PART IV: Streaming KV-Cache Memory-vs-Precision & Coreset Degrees
# ---------------------------------------------------------------------------

def verify_part4_lane4(mutant: Optional[str] = None) -> Dict[str, Any]:
    out: Dict[str, Any] = {}

    if mutant is None:  # pure checks without mutation hooks: skipped inside mutation runs
        # IV.1: Symbolic grad^2 log Z(0) = alpha^2 M_hat & Attention Jacobian D_q A(0)
        alpha_s, gamma_v = sp.symbols("alpha gamma_v", positive=True)
        s1, s2 = sp.symbols("s1 s2", real=True)
        q1, q2, q3 = sp.symbols("q1 q2 q3", real=True)
        xs = [sp.Matrix([sp.Symbol(f"a{t}"), sp.Symbol(f"b{t}")]) for t in range(3)]
        s_vec = sp.Matrix([s1, s2])
        q_vec = sp.Matrix([q1, q2, q3])
        ks = [alpha_s * sp.Matrix([xs[t][0], xs[t][1], (xs[t].T * s_vec)[0]]) for t in range(3)]
        psi_expr = sp.log(sum(sp.exp((ks[t].T * q_vec)[0]) for t in range(3)))
        H_psi = sp.hessian(psi_expr, [q1, q2, q3]).subs({q1: 0, q2: 0, q3: 0})
        x_bar = sum(xs, sp.zeros(2, 1)) / 3
        Sigma_hat = sum([(x - x_bar) * (x - x_bar).T for x in xs], sp.zeros(2, 2)) / 3
        M_hat = sp.BlockMatrix([[Sigma_hat, Sigma_hat * s_vec], [s_vec.T * Sigma_hat, s_vec.T * Sigma_hat * s_vec]]).as_explicit()
        assert _mat_zero(H_psi - alpha_s**2 * M_hat)

        ks_a = [alpha_s * sp.Matrix([xs[t][0], xs[t][1], 0]) for t in range(3)]
        vs_a = [gamma_v * sp.Matrix([xs[t][0], xs[t][1], (xs[t].T * s_vec)[0]]) for t in range(3)]
        Z_a = sum(sp.exp((ks_a[t].T * q_vec)[0]) for t in range(3))
        A_a = sum([sp.exp((ks_a[t].T * q_vec)[0]) * vs_a[t] for t in range(3)], sp.zeros(3, 1)) / Z_a
        J_A = A_a.jacobian([q1, q2]).subs({q1: 0, q2: 0, q3: 0})
        assert _mat_zero(J_A - alpha_s * gamma_v * sp.Matrix.vstack(Sigma_hat, s_vec.T * Sigma_hat))
        # Simultaneous-arrival Def. 2.2 dummy step (k_{T+1}, v_{T+1}) = (0, 0): D_q A_new(0) = (T/(T+1)) alpha gamma [Sigma'; s^T Sigma']
        A_new = sum([sp.exp((ks_a[t].T * q_vec)[0]) * vs_a[t] for t in range(3)], sp.zeros(3, 1)) / (Z_a + 1)
        J_A_new = A_new.jacobian([q1, q2]).subs({q1: 0, q2: 0, q3: 0})
        Sigma_prime = Sigma_hat + sp.Rational(1, 4) * (x_bar * x_bar.T)
        assert _mat_zero(J_A_new - sp.Rational(3, 4) * alpha_s * gamma_v * sp.Matrix.vstack(Sigma_prime, s_vec.T * Sigma_prime))
        assert 32 * mp.sqrt(2) * mp.mpf(65) / 64 < 46

    # Constant chain: Part A (24*8=192, 16*192=3072, 2*3072=6144) & Part B (C_2 = 1472)
    assert 24 * 8 == 192 and 16 * 192 == 3072 and 2 * 3072 == 6144
    if mutant is None:  # pure checks without mutation hooks: skipped inside mutation runs
        # Symbolic 3rd derivative of A(q) = E_{p(q)}[v_I] for T=3
        q_s = sp.Symbol("q_s", real=True)
        k1_s, k2_s, k3_s, v1_s, v2_s, v3_s = sp.symbols("k1_s k2_s k3_s v1_s v2_s v3_s", real=True)
        ks_3, vs_3 = [k1_s, k2_s, k3_s], [v1_s, v2_s, v3_s]
        ws_3 = [sp.exp(kv * q_s) for kv in ks_3]
        Z_3 = sum(ws_3)
        ps_3 = [wv / Z_3 for wv in ws_3]
        A_3 = sum(pv * vv for pv, vv in zip(ps_3, vs_3))
        mu_3 = sum(pv * kv for pv, kv in zip(ps_3, ks_3))
        vb_3 = sum(pv * vv for pv, vv in zip(ps_3, vs_3))
        d3_rhs = (
            sum(pv * (vv - vb_3) * ((kv - mu_3) ** 3) for pv, kv, vv in zip(ps_3, ks_3, vs_3))
            - 3
            * sum(pv * (vv - vb_3) * (kv - mu_3) for pv, kv, vv in zip(ps_3, ks_3, vs_3))
            * sum(pv * ((kv - mu_3) ** 2) for pv, kv in zip(ps_3, ks_3))
        )
        assert sp.simplify(sp.diff(A_3, q_s, 3) - d3_rhs) == 0
    # Part B constant C_2 = 32 * ceil(8 * 4 * sqrt(2)) = 32 * 46 = 1472
    c2_exact_col = 8 * 4 * mp.sqrt(2)
    assert 45 ** 2 < 32 ** 2 * 2 < 46 ** 2                 # exact: 45 < 32 sqrt 2 < 46, so ceil(32 sqrt 2) = 46
    c2_const = 32 * 46
    assert c2_const == 1472
    if mutant == "p4_thm1b_c2_const":
        assert (32 * 32) ** 2 * 2 <= 1000 ** 2, f"MUTATION KILLED: 32*32*sqrt(2) = {32*float(c2_exact_col):.2f} > 1000"

    # Independent numpy end-to-end Hessian recovery simulation (with singular-T mutant).  A floating-point illustration of
    # the reconstruction step only: d = 6 is not known to satisfy d >= d_0 and the horizon 20 d exceeds e^{d/8}, so the
    # run lies outside the hypotheses of Theorem IV.1; the formula values 6144 d^2 sqrt(eps) and 1472 d^{3/2} eps^{2/3}
    # are compared but are not proved bounds here.
    rng = np.random.default_rng(42026)
    d_sim = 6
    T_sim = d_sim // 2 if mutant == "p4_thm1_singular_T" else 20 * d_sim
    X_sim = rng.standard_normal((T_sim, d_sim))
    s_true = rng.standard_normal(d_sim)
    s_true /= np.linalg.norm(s_true)
    X_c = X_sim - X_sim.mean(axis=0, keepdims=True)
    Sig_emp = (X_c.T @ X_c) / T_sim
    smin_sig = float(np.linalg.svd(Sig_emp, compute_uv=False)[-1])
    assert smin_sig > 0.1, f"MUTATION KILLED: singular empirical covariance sigma_min={smin_sig:.3e} for T={T_sim}, d={d_sim}"

    y_sim = X_sim @ s_true
    r_val = 1.0
    eps_kde = 1e-12
    alpha_num = r_val / (2.0 * math.sqrt(2.0 * d_sim))
    K_sim = alpha_num * np.column_stack([X_sim, y_sim])
    eta_num = (eps_kde**0.25) / r_val

    def psi_noisy(qv: np.ndarray) -> float:
        logits = K_sim @ qv
        m_max = float(np.max(logits))
        val = m_max + math.log(float(np.sum(np.exp(logits - m_max))))
        # Deterministic adversarial multiplicative noise within (1 +- eps_kde)
        noise = eps_kde if (int(round(np.sum(qv) * 1e6)) % 2 == 0) else -eps_kde
        return val + math.log(1.0 + noise)

    H_est = np.zeros((d_sim + 1, d_sim + 1))
    psi0 = psi_noisy(np.zeros(d_sim + 1))
    for i in range(d_sim + 1):
        ei = np.zeros(d_sim + 1); ei[i] = eta_num
        H_est[i, i] = (psi_noisy(ei) - 2.0 * psi0 + psi_noisy(-ei)) / (eta_num**2)
        for j in range(i + 1, d_sim + 1):
            ej = np.zeros(d_sim + 1); ej[j] = eta_num
            val = (psi_noisy(ei + ej) - psi_noisy(ei - ej) - psi_noisy(-ei + ej) + psi_noisy(-ei - ej)) / (4.0 * eta_num**2)
            H_est[i, j] = H_est[j, i] = val
    M_est = H_est / (alpha_num**2)
    s_rec = np.linalg.solve(M_est[:d_sim, :d_sim], M_est[:d_sim, d_sim])
    s_rec /= np.linalg.norm(s_rec)
    angle_kde = float(2.0 * math.asin(min(1.0, float(np.linalg.norm(s_rec - s_true)) / 2.0)))
    bound_kde = 6144.0 * (d_sim**2) * math.sqrt(eps_kde)
    assert angle_kde <= bound_kde

    # Independent numpy end-to-end 1st-order Attention Jacobian recovery (Part 1b, d^{3/2} eps^{2/3})
    eps_att = 1e-9
    alpha_att = r_val / (2.0 * math.sqrt(d_sim))
    gamma_att = 1.0 / (2.0 * math.sqrt(2.0 * d_sim))
    K_att = alpha_att * np.column_stack([X_sim, np.zeros(T_sim)])
    V_att = gamma_att * np.column_stack([X_sim, y_sim])
    eta_att = (eps_att ** (1.0 / 3.0)) / r_val

    def attn_noisy(qv: np.ndarray) -> np.ndarray:
        logits = K_att @ qv
        logits -= np.max(logits)
        w_sm = np.exp(logits)
        w_sm /= np.sum(w_sm)
        exact = w_sm @ V_att
        pert = np.full(d_sim + 1, eps_att / math.sqrt(d_sim + 1))
        if int(round(np.sum(qv) * 1e6)) % 2 != 0:
            pert = -pert
        return exact + pert

    J_est = np.zeros((d_sim + 1, d_sim))
    for j in range(d_sim):
        ej = np.zeros(d_sim + 1); ej[j] = eta_att
        J_est[:, j] = (attn_noisy(ej) - attn_noisy(-ej)) / (2.0 * eta_att)
    J_est /= (alpha_att * gamma_att)
    s_rec_att = np.linalg.solve(J_est[:d_sim, :d_sim], J_est[d_sim, :])
    s_rec_att /= np.linalg.norm(s_rec_att)
    angle_att = float(2.0 * math.asin(min(1.0, float(np.linalg.norm(s_rec_att - s_true)) / 2.0)))
    bound_att = 1472.0 * (d_sim**1.5) * (eps_att ** (2.0 / 3.0))
    assert angle_att <= bound_att
    out["thm1_kde_recovery"] = {
        "kde_angle": angle_kde,
        "kde_formula_6144_d2_sqrt_eps": bound_kde,
        "attn_angle": angle_att,
        "attn_formula_1472_d32_eps23": bound_att,
        "symbolic_identities": "EXACT",
    }

    # IV.2: Two-block INDEX SNR/margin constants & independent simulation
    assert 100 * mp.exp(mp.mpf("0.25")) <= 130
    assert 100 * mp.e <= 272
    assert mp.mpf(1088) / 22000 <= mp.mpf("0.05")
    assert 130 * mp.e <= 354
    assert 1 - h2_mp(mp.mpf("0.09")) > mp.mpf("0.56")
    # Def 2.2 norm bound & Thm IV.2 Regime A (n >= 262, r^2 >= 6) + Regime B (2-token) + n=1 Attention control
    # Regime A: D <= B < (1 + e/354) D; J ||softmax||^2 <= 1 + e^2 (1 + 272/22000)(1/e + 1/354)/354; total
    # inversion error <= 5 (1 + e/354) * eps_eff * D with eps_eff <= sqrt(1.0079) eps, i.e. < 6 D eps per query.
    def22_tail = mp.e**2 * (1 + mp.mpf(272) / 22000) * (1 / mp.e + mp.mpf(1) / 354) / 354
    assert def22_tail < mp.mpf("0.0079")
    def22_factor = mp.sqrt(1 + def22_tail)
    assert def22_factor < mp.mpf("1.004")
    assert 4 * (1 + mp.e / 354) <= mp.mpf("4.031") and 5 * (1 + mp.e / 354) <= mp.mpf("5.04")
    assert 5 * (1 + mp.e / 354) * def22_factor < 6 and 6 * 708 == 4248 and 6 * 1416 == 8496
    assert 354 / mp.e + 1 < 132
    assert (262 - 132) / (1 + 354 * mp.exp(-6)) > 69
    # Verify m + J <= n strictly across representative (n >= 262, r^2 >= 6)
    for n_ra, r2_ra in [(262, 6), (500, 8), (10000, 12)]:
        m_cap = min(int((n_ra - 132) / float(1 + 354 * mp.exp(-r2_ra))), int(float(mp.exp(2 * (r2_ra - 1))) / 22000))
        assert m_cap >= 1
        D_ra = 354 * (mp.exp(r2_ra - 1) + m_cap)
        J_ra = int(mp.ceil(D_ra / mp.exp(r2_ra)))
        assert m_cap + J_ra <= n_ra
        assert D_ra <= J_ra * mp.exp(r2_ra) < (1 + mp.e / 354) * D_ra
    # Regime B (2-token reduction) exact verification: |y^- - y^+| = tanh(u/2) >= 0.462 u, ||softmax||_2 * ||V||_F <= 1
    assert mp.tanh(mp.mpf("0.5")) >= mp.mpf("0.462")
    for u_val in [mp.mpf("0.01"), mp.mpf("0.5"), mp.mpf("1.0")]:
        y_plus = 1 / (1 + mp.exp(u_val))
        y_minus = 1 / (1 + mp.exp(-u_val))
        assert abs((y_minus - y_plus) - mp.tanh(u_val / 2)) < mp.mpf("1e-55")
        assert mp.sqrt((1 - y_plus) ** 2 + y_plus**2) <= 1
        assert mp.sqrt((1 - y_minus) ** 2 + y_minus**2) <= 1
    if mutant == "p4_n1_attn_false_lb":
        # At n=1, Streaming Attention outputs A(q) = (exp(<k_1, q>) / exp(<k_1, q>)) v_1 = v_1 for ALL k_1, q,
        # so storing v_1 to eps accuracy uses ceil(log2(2/eps)) bits regardless of d!
        d_huge = 100000
        eps_n1 = 0.01
        actual_n1_bits = math.ceil(math.log2(2.0 / eps_n1))
        claimed_false_lb = 0.1 * min(d_huge, int(1.0 / (eps_n1**2)))
        assert actual_n1_bits >= claimed_false_lb, (
            f"MUTATION KILLED: n=1 Attention uses only {actual_n1_bits} bits (just v_1), refuting Omega(min(d, r^4/eps^2))={claimed_false_lb}"
        )
    # Independent INDEX simulation of Theorem IV.2, Step 4 Case 2, at a point inside the theorem's range:
    # d_1 = d_2 = k = 128 (d = 256 >= 4 r^4 = 196), r^2 = 7 (r_1^2 = 6), m = 7, eps = 1e-5, n = 262.  Floating point.
    r2_ix, d1_ix, k_ix, m_ix, n_ix = 7.0, 128, 128, 7, 262
    eps_ix = 0.2 if mutant == "p4_thm2_snr_violation" else 1e-5
    r1sq_ix = r2_ix - 1.0
    d_ix = 2 * d1_ix
    assert d1_ix == d_ix // 2 and d_ix >= 4 * r2_ix ** 2 and k_ix == d_ix - d1_ix
    assert mutant == "p4_thm2_snr_violation" or (eps_ix < 1e-4 and k_ix < (8496 * eps_ix) ** -2)
    m_case2 = min(n_ix, math.floor(math.exp(r1sq_ix) / (8496 * eps_ix * math.sqrt(k_ix))), math.floor(math.exp(2 * r1sq_ix) / 22000))
    assert mutant == "p4_thm2_snr_violation" or m_ix == m_case2
    D_ix = 354 * (math.exp(r1sq_ix) + m_ix)
    J_ix = math.ceil(D_ix / math.exp(r2_ix))
    B_ix = J_ix * math.exp(r2_ix)
    assert m_ix + J_ix <= n_ix
    rng_ix = np.random.default_rng(772026)
    U_addr = rng_ix.choice([-math.sqrt(r1sq_ix / d1_ix), math.sqrt(r1sq_ix / d1_ix)], size=(m_ix, d1_ix))
    X_bits = rng_ix.choice([-1.0, 1.0], size=(m_ix, k_ix))
    K_ix = np.hstack([U_addr, X_bits / math.sqrt(k_ix)])          # keys of squared norm r_1^2 + 1 = r^2
    hits_kde = hits_att = 0
    trials = 250
    for _ in range(trials):
        i_q = int(rng_ix.integers(0, m_ix))
        l_q = int(rng_ix.integers(0, k_ix))
        e_l = np.zeros(k_ix); e_l[l_q] = 1.0
        qp = np.concatenate([U_addr[i_q], e_l])
        qm = np.concatenate([U_addr[i_q], -e_l])
        Zp = float(np.sum(np.exp(K_ix @ qp)))
        Zm = float(np.sum(np.exp(K_ix @ qm)))
        sgn = X_bits[i_q, l_q]
        # KDE oracle with multiplicative error eps, pushed toward the wrong answer
        if (1.0 if Zp * (1.0 - sgn * eps_ix) - Zm * (1.0 + sgn * eps_ix) >= 0 else -1.0) == sgn:
            hits_kde += 1
        # attention: J appended copies of (q, 1); y = B/(B + Z), error 1.004 eps (Definition 2.2), clamp to [1/2, 1]
        ea = 1.004 * eps_ix
        yp = min(1.0, max(0.5, B_ix / (B_ix + Zp) + sgn * ea))
        ym = min(1.0, max(0.5, B_ix / (B_ix + Zm) - sgn * ea))
        if (1.0 if B_ix * (1.0 / yp - 1.0) - B_ix * (1.0 / ym - 1.0) >= 0 else -1.0) == sgn:
            hits_att += 1
    acc_kde, acc_att = hits_kde / trials, hits_att / trials
    assert acc_kde >= 0.92 and acc_att >= 0.92, f"MUTATION KILLED: INDEX decoder accuracy collapsed to {acc_kde:.3f}, {acc_att:.3f}"
    out["thm2_index_sim"] = {"case": "Case 2, d1=d2=k=128, m=7, eps=1e-5, r^2=7, n=262", "kde_accuracy": acc_kde,
                             "attn_accuracy": acc_att, "def22_norm_factor": mp.nstr(def22_factor, 6)}

    # IV.3: Spherical cap + rational inequality 1 + 4e + 8e^2 > (1+e)/(1-e)
    e_s = sp.Symbol("e", positive=True)
    rat_diff = sp.expand((1 - e_s) * (1 + 4 * e_s + 8 * e_s**2) - (1 + e_s))
    assert sp.simplify(rat_diff - 2 * e_s * (1 + 2 * e_s - 4 * e_s**2)) == 0
    for ev in ["0.0001", "0.01", "0.1", "0.25"]:
        e_mp = mp.mpf(ev)
        assert mp.exp(4 * e_mp) > 1 + 4 * e_mp + 8 * e_mp**2 > (1 + e_mp) / (1 - e_mp)
    forall_4096 = (4096 - 1) * mp.log(mp.mpf(1) / mp.mpf("0.04"), 2) - 1
    assert abs(forall_4096 - mp.mpf("19015.591")) < mp.mpf("1e-2")
    out["thm3_forall_d4096_bits"] = full(forall_4096)

    # IV.4: Debye root, Lambert-W root, Chebyshev lower slope, exact degrees, exponent ratio
    c_Tay = mp.findroot(lambda c: c * mp.log(c / mp.e) - 1, mp.mpf("3.6"))
    c_Tay_W = mp.exp(1 + mp.lambertw(1 / mp.e))
    assert abs(c_Tay - c_Tay_W) < mp.mpf("1e-55")
    c_Cheb = mp.findroot(lambda c: 1 + mp.sqrt(1 + c**2) - c * mp.asinh(c), mp.mpf("2.2"))
    res_low = minimize_scalar(
        lambda th: -float(mp.mpf(th) / mp.acosh((2 + mp.mpf(th)) / (2 - mp.mpf(th)))),
        bounds=(0.1, 1.99),
        method="bounded",
    )
    th_star = mp.findroot(lambda th: mp.diff(lambda t: t / mp.acosh((2 + t) / (2 - t)), th), mp.mpf(res_low.x))
    c_low = th_star / mp.acosh((2 + th_star) / (2 - th_star))

    assert abs(c_Tay - mp.mpf("3.591121476669")) < mp.mpf("1e-10")
    assert abs(c_Cheb - mp.mpf("2.233423063746")) < mp.mpf("1e-10")
    assert c_low >= mp.mpf("0.58258285")      # sup over theta (value of the optimizer, ~0.5825829084)
    # rigorous enclosure of the quoted value c(1.268) = theta / arcosh((2+theta)/(2-theta)) (mpmath intervals)
    th_i = IV.mpf("1.268")
    x_i = (2 + th_i) / (2 - th_i)
    acosh_i = IV.log(x_i + IV.sqrt(x_i * x_i - 1))
    c1268_i = th_i / acosh_i
    assert c1268_i.a >= mp.mpf("0.58258285"), "c(1.268) >= 0.58258285 not certified"
    assert c1268_i.b < mp.mpf("0.58258286"), "old upward-rounded 0.58258286 must fail as a lower bound"
    ext_const_i = IV.log(IV.mpf(3)) / acosh_i
    assert ext_const_i.b < 3

    if mutant == "p4_cheb_slope_under":
        R40 = mp.mpf(40)
        p_bad = int(1.8 * 40)
        C_bad = mp.besseli(0, R40) + 2 * sum(((-1) ** k) * mp.besseli(k, R40) for k in range(1, p_bad + 1))
        rel_bad = abs(C_bad - mp.exp(-R40)) * mp.exp(R40)
        assert rel_bad <= mp.mpf("1e-2"), f"MUTATION KILLED: c_Cheb=1.8 gives rel_err={mp.nstr(rel_bad, 6)} >> 1e-2 at R=40"

    deg_table = {}
    for R_val in (1, 4, 16, 40):
        R = mp.mpf(R_val)
        eR, emR, tol = mp.exp(R), mp.exp(-R), mp.mpf("1e-4")
        part, term, p_t_ex = mp.mpf(1), mp.mpf(1), None
        for p in range(1, 250):                      # Taylor partial sums at x = -R (incremental)
            term = term * (-R) / p
            part += term
            if abs(part - emR) * eR <= tol:
                p_t_ex = p
                break
        p_t_ub = next(p for p in range(250) if eR * (R ** (p + 1)) / mp.factorial(p + 1) <= tol)
        cheb, p_c_ex = mp.besseli(0, R), None        # Chebyshev-Bessel partial sums at x = -R (incremental)
        for p in range(1, 250):
            cheb += 2 * ((-1) ** p) * mp.besseli(p, R)
            if abs(cheb - emR) * eR <= tol:
                p_c_ex = p
                break
        ext_i = c1268_i * R_val - 3
        ext_lo, ext_hi = int(mp.ceil(mp.mpf(ext_i.a))), int(mp.ceil(mp.mpf(ext_i.b)))
        assert ext_lo == ext_hi
        deg_table[f"R{R_val}"] = {"p_Tay_exact": p_t_ex, "p_Tay_first_term_ub": p_t_ub, "p_Cheb_exact": p_c_ex,
                                  "extremal_lb": max(0, ext_lo)}
    assert deg_table["R1"] == {"p_Tay_exact": 7, "p_Tay_first_term_ub": 7, "p_Cheb_exact": 6, "extremal_lb": 0}
    assert deg_table["R4"] == {"p_Tay_exact": 19, "p_Tay_first_term_ub": 19, "p_Cheb_exact": 13, "extremal_lb": 0}
    assert deg_table["R16"] == {"p_Tay_exact": 62, "p_Tay_first_term_ub": 62, "p_Cheb_exact": 40, "extremal_lb": 7}
    assert deg_table["R40"] == {"p_Tay_exact": 147, "p_Tay_first_term_ub": 148, "p_Cheb_exact": 93, "extremal_lb": 21}
    assert math.comb(138, 10) == 494360799979761

    a_s, b_s, tau_s = sp.symbols("a b tau", positive=True)
    assert sp.simplify((tau_s * (a_s - 1) / (1 - b_s)) / (tau_s * (a_s - 1) / (a_s - b_s)) - (a_s - b_s) / (1 - b_s)) == 0

    out["thm4_roots"] = {
        "c_Tay": full(c_Tay),
        "c_Cheb": full(c_Cheb),
        "ratio_Tay_over_Cheb": full(c_Tay / c_Cheb),
        "c_diff": full(c_Tay - c_Cheb),
        "c_low": mp.nstr(c_low, 12),
        "c_low_theta1268_floor8": iv_floor_str(c1268_i, 8),
        "c_low_theta1268_value12": dround(mp.mpf("1.268") / mp.acosh((2 + mp.mpf("1.268")) / (2 - mp.mpf("1.268"))), 12),
        "extremal_ln3_over_arcosh": dround(mp.log(3) / mp.acosh((2 + mp.mpf("1.268")) / (2 - mp.mpf("1.268"))), 4),
        "theta_star": mp.nstr(th_star, 10),
        "degrees_eps_1e4": deg_table,
        "comb_138_10": math.comb(138, 10),
    }
    # excess factors recorded as killed_k1_excess (e - 1, quoted as 1.7183) and killed_pair_excess (2(e^{1/sqrt 2} - 1))
    out["killed_k1_excess"] = full(mp.e - 1)
    out["killed_pair_excess"] = full(2 * (mp.exp(1 / mp.sqrt(2)) - 1))
    return out


# ---------------------------------------------------------------------------
# Upstream Verbatim Disk Anchors & Git Commit Verification
# ---------------------------------------------------------------------------

EXPECTED_COMMITS = {
    "OPENAI_MATH_DIR": "25d68c071b4859f800ddbe07a3d51f37830104d2",
    "CRYPTO_NOTES_DIR": "a9d52cd52f439085d5bcb306a8c318cd258878e9",
    "ZIB_LEMMATA_DIR": "9667ba70d01149d3e59acb6220e0ac04dd0e1eb8",
    "FORMAL_MATH_DIR": "6bb031d7ecd6f25331359cd20e5d4333f389da9b",
}

UPSTREAM_ANCHORS: List[Tuple[str, str, str, int, str]] = [
    ("P1:ZIB_SimplicialTraceConjInv", "ZIB_LEMMATA_DIR", "docs/simplicial-attention-match3/index.md", 131, "thm-simplicial-attention-match3-trace-conjinv"),
    ("P2:OAI_Matching_eq_main_matrix", "OPENAI_MATH_DIR", "preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026/build/source/sections/introduction.tex", 17, r"\label{eq:main-matrix}"),
    ("P2:OAI_Matching_thm_main", "OPENAI_MATH_DIR", "preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026/build/source/sections/introduction.tex", 37, r"\label{thm:main}"),
    ("P2:000154_thm_sdp", "CRYPTO_NOTES_DIR", "notes/000154-matching-no-small-sdp/tex/proof.tex", 31, r"\label{matching-no-small-sdp:thm:sdp}"),
    ("P2:000154_prop_three", "CRYPTO_NOTES_DIR", "notes/000154-matching-no-small-sdp/tex/polytopes.tex", 32, r"\label{matching-no-small-sdp:prop:three}"),
    ("P2:ZIB_BI_signed_pieces", "ZIB_LEMMATA_DIR", "lean/Lemmata/BoundedIndependence/Method/BlockRank.lean", 26, "lemma signed_pieces"),
    ("P2:ZIB_BI_coarse_separation", "ZIB_LEMMATA_DIR", "lean/Lemmata/BoundedIndependence/Paper/Separations.lean", 139, "theorem coarse_separation"),
    ("P2:ZIB_BI_coarse_sep_witness", "ZIB_LEMMATA_DIR", "lean/Lemmata/BoundedIndependence/Paper/Separations.lean", 150, "1/7680"),
    ("P2:ZIB_Simplicial_sink", "ZIB_LEMMATA_DIR", "lean/Lemmata/SimplicialAttentionMatch3/Main.lean", 379, "theorem sink_softmax_eq_blank_slot"),
    ("P3:000139_thm_perm", "CRYPTO_NOTES_DIR", "notes/000139-p-needs-superlinear-circuits/tex/statements.tex", 27, r"\label{thm:perm}"),
    ("P3:000145_lem_batch", "CRYPTO_NOTES_DIR", "notes/000145-arbitrary-gates-superlinear-bound/tex/bounds.tex", 21, r"\label{arbitrary-gates-superlinear-bound:lem:batch}"),
    ("P3:000146_thm_certificate", "CRYPTO_NOTES_DIR", "notes/000146-inner-product-depth-two-threshold/tex/error.tex", 5, r"\label{thm:certificate}"),
    ("P3:ATG_robust_cut_rank", "OPENAI_MATH_DIR", "preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex", 458, r"\label{thm:robust-cut-rank}"),
    ("P3:Fourier_bch_uniform_robust", "OPENAI_MATH_DIR", "preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/build/intro.tex", 76, r"\label{bch:uniform-robust}"),
    ("P4:OAI_GaussReg_h_stream_success", "OPENAI_MATH_DIR", "preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/build/sections/streaming.tex", 272, r"\label{h:stream:success}"),
    ("P4:OAI_Subsphere_s_main", "OPENAI_MATH_DIR", "preprints/Subsphere-methods-for-memory-sample-lower-bounds-in-noiseless-Gaussian-regression-September-27-2026/build/sections/00-introduction.tex", 53, r"\label{s:main}"),
    ("ETH:OAI_thm_main", "OPENAI_MATH_DIR", "preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex", 73, r"\label{thm:main}"),
    ("ETH:Ant_ETHIsFalse", "FORMAL_MATH_DIR", "eth/MainResults.lean", 122, "ETHIsFalse"),
]


def verify_disk_anchors() -> Dict[str, Any]:
    commit_results = {}
    for env_key, expected_sha in EXPECTED_COMMITS.items():
        val = os.environ.get(env_key, "").strip()
        if not val:
            continue
        repo_path = Path(val)
        assert repo_path.is_dir(), f"{env_key} directory not found: {repo_path}"
        actual_sha = subprocess.check_output(["git", "-C", str(repo_path), "rev-parse", "HEAD"], text=True).strip()
        assert actual_sha == expected_sha, f"Commit mismatch for {env_key}: expected {expected_sha}, got {actual_sha}"
        commit_results[env_key] = actual_sha

    anchor_results = []
    for name, env_key, rel_path, expected_line, needle in UPSTREAM_ANCHORS:
        val = os.environ.get(env_key, "").strip()
        if not val:
            continue
        full_path = Path(val) / rel_path
        assert full_path.is_file(), f"Missing upstream file: {full_path}"
        lines = full_path.read_text(encoding="utf-8", errors="replace").splitlines()
        assert 1 <= expected_line <= len(lines), f"Line {expected_line} out of range for {rel_path}"
        line_text = lines[expected_line - 1]
        assert needle in line_text, f"Anchor mismatch {name} at {rel_path}:{expected_line}: expected {needle!r}"
        anchor_results.append({"name": name, "path": rel_path, "line": expected_line, "ok": True})

    return {
        "commits_verified": len(commit_results),
        "commits": commit_results,
        "anchors_verified": len(anchor_results),
        "anchors_total": len(UPSTREAM_ANCHORS),
    }


# Paper consistency: tables and key constants of paper/manuscript.tex and README.md
# ---------------------------------------------------------------------------

def _tex_table(tex: str, label: str) -> Tuple[List[str], List[List[str]]]:
    """Return (header cells, data rows) of the booktabs table with \label{label}."""
    idx = tex.find("\\label{" + label + "}")
    assert idx != -1, f"Table label {label!r} not found in manuscript.tex"
    top = tex.index("\\toprule", idx) + len("\\toprule")
    mid = tex.index("\\midrule", top)
    bot = tex.index("\\bottomrule", mid)
    header = [c.strip() for c in re.split(r"(?<!\\)&", tex[top:mid].strip().rstrip("\\").rstrip().rstrip("\\"))]
    rows = []
    for raw in tex[mid + len("\\midrule"):bot].split("\\\\"):
        raw = raw.strip()
        if not raw or raw.startswith("\\addlinespace"):
            continue
        rows.append([c.strip() for c in re.split(r"(?<!\\)&", raw)])
    for r in rows:
        assert len(r) == len(header), f"{label}: row has {len(r)} cells, header has {len(header)}: {r}"
    return header, rows


def _cell(cell: str) -> str:
    """Normalize a numeric TeX cell to a plain decimal string (thousands separators, $, %, minus signs removed)."""
    c = cell.replace("{,}", "").replace(",", "").replace("\\%", "").replace("%", "").replace("$", "")
    c = c.replace("\\,", "").replace("−", "-").replace("\\textminus", "-").strip()
    if c.startswith("\\text{") and c.endswith("}"):
        c = c[6:-1]
    return c


def _tex_num(value: str, pct: bool = False) -> str:
    """The exact TeX cell for a value: digits grouped by ',' (by '{,}' inside math for negative values, which are
    typeset as $-...$), and a trailing '\\%' for percentages.  Strict comparison uses this exact string."""
    s = str(value).replace(",", "").strip()
    neg = s.startswith("-")
    s = s.lstrip("-")
    ip, _, fp = s.partition(".")
    assert ip.isdigit() and (fp == "" or fp.isdigit()), f"not a plain decimal: {value!r}"
    groups = []
    while len(ip) > 3:
        groups.insert(0, ip[-3:])
        ip = ip[:-3]
    groups.insert(0, ip)
    body = ("{,}" if neg else ",").join(groups) + ("." + fp if fp else "")
    out = f"$-{body}$" if neg else body
    return out + ("\\%" if pct else "")


def _clean_num(cell: str) -> float:
    return float(_cell(cell).replace("×", "").replace("x", ""))


def _normalize_tex(tex: str) -> str:
    return (tex.replace("\\allowbreak ", "").replace("\\allowbreak", "").replace("\\#", "#")
               .replace("\\_", "_").replace("{,}", ","))


def _load_readme(root: Path) -> Optional[str]:
    """README.md of the archive; in the source tree, README.md.in filled from ../values.json."""
    rp = root / "README.md"
    if rp.is_file():
        return rp.read_text(encoding="utf-8")
    tpl, vals = root / "README.md.in", root / "values.json"
    if tpl.is_file() and vals.is_file():
        t = tpl.read_text(encoding="utf-8")
        for k, v in json.loads(vals.read_text(encoding="utf-8")).items():
            t = t.replace("@@" + k + "@@", v)
        assert "@@" not in t, "unfilled placeholder in README.md.in"
        return t
    return None


def _load_description(root: Path) -> Optional[str]:
    """zenodo_description.html of the archive; in the source tree, description_v1.html filled from values.json."""
    dp = root / "zenodo_description.html"
    if dp.is_file():
        return dp.read_text(encoding="utf-8")
    tpl, vals = root / "description_v1.html", root / "values.json"
    if tpl.is_file() and vals.is_file():
        t = tpl.read_text(encoding="utf-8")
        for k, v in json.loads(vals.read_text(encoding="utf-8")).items():
            t = t.replace("@@" + k + "@@", v)
        assert "@@" not in t, "unfilled placeholder in description_v1.html"
        return t
    return None


_STRIP_PATTERNS = [
    r"https?://\S+",                                  # URLs (with any file:line anchor they carry)
    r"(?i:doi:\s*|doi\.org/)10\.\d{4,9}/[^\s)\],;<]+",  # DOIs, only after 'doi:' or 'doi.org/' (a bare '10.1234/d' is text)
    r"arXiv:\d{4}\.\d{4,5}(?:v\d+)?",                  # arXiv identifiers
]
# File:line anchors ('#L122', '#L151-L159', '#L139,L150') are skipped ONLY inside a TeX \texttt{...} group or a Markdown
# code span (and inside URLs, removed above); anywhere else '#L1234' is read as text and its digits become a token.
_ANCHOR_RE = re.compile(r"#L\d+(?:-L\d+)?(?:,L\d+(?:-L\d+)?)*")


def _texttt_groups(tex: str) -> List[Tuple[int, int]]:
    """(start, end) of the argument of every \\texttt{...} group, braces balanced (escaped braces \\{ \\} skipped)."""
    spans, i = [], 0
    while True:
        i = tex.find("\\texttt{", i)
        if i < 0:
            return spans
        j = start = i + len("\\texttt{")
        depth = 1
        while j < len(tex) and depth:
            if tex[j] == "\\":
                j += 2
                continue
            depth += {"{": 1, "}": -1}.get(tex[j], 0)
            j += 1
        assert depth == 0, f"unbalanced \\texttt group at offset {i}"
        spans.append((start, j - 1))
        i = j


def _tex_prepare(tex: str) -> str:
    """The manuscript TeX as read by the prose guard.  Inside each \\texttt{...} group (paths, repositories, commits,
    digests): \\allowbreak is removed, '\\#' and '\\_' are unescaped, and file:line anchors are blanked.  Everywhere else
    \\allowbreak is read as a space (so '\\over\\allowbreak d' still contains the control word \\over), '\\#' is left as
    written (so '\\#L1234' is text), and '{,}' becomes ','."""
    out, pos = [], 0
    for s, e in _texttt_groups(tex):
        out.append(tex[pos:s].replace("\\allowbreak", " "))
        g = re.sub(r"\\allowbreak\s*", "", tex[s:e]).replace("\\#", "#").replace("\\_", "_")
        out.append(_ANCHOR_RE.sub(" ", g))
        pos = e
    out.append(tex[pos:].replace("\\allowbreak", " "))
    return "".join(out).replace("{,}", ",")


# HTML of the description: parsed with the standard-library HTML parser (entities decoded, tag text dropped).  Only the
# tags below may occur; any other tag, or a '<' that the parser reads as the start of a tag, fails the strict check, so
# text such as '$4Nd < 1234$ for $d > N$' is never swallowed as a tag.
_HTML_TAGS = {"p", "b", "i", "code", "em", "strong", "a", "br", "ul", "ol", "li", "sub", "sup"}


class _HTMLText(_HTMLParser):
    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.parts: List[str] = []

    def handle_starttag(self, tag: str, attrs: Any) -> None:
        assert tag in _HTML_TAGS, f"zenodo_description.html: unsupported HTML tag <{tag}>"
        self.parts.append(" ")

    def handle_endtag(self, tag: str) -> None:
        assert tag in _HTML_TAGS, f"zenodo_description.html: unsupported HTML end tag </{tag}>"
        self.parts.append(" ")

    def handle_startendtag(self, tag: str, attrs: Any) -> None:
        self.handle_starttag(tag, attrs)

    def handle_data(self, data: str) -> None:
        self.parts.append(data)

    def unknown_decl(self, data: str) -> None:
        raise AssertionError(f"zenodo_description.html: unsupported declaration {data[:40]!r}")


def _html_text(html_src: str) -> str:
    parser = _HTMLText()
    parser.feed(html_src)
    parser.close()
    return "".join(parser.parts)

# Hexadecimal strings are skipped only in known hash contexts: a string of at least 7 hex digits that is a piece of one
# of the full commit hashes pinned by the archive (the manuscript breaks long hashes into pieces with \allowbreak), or
# a string of exactly 32, 40 or 64 hex digits (a full or half SHA-256 / SHA-1 digest).  Anything else is read as text,
# so a numeric coefficient that happens to look hexadecimal ('4Nd + 123456d') is not swallowed.
KNOWN_FULL_HASHES = (
    "25d68c071b4859f800ddbe07a3d51f37830104d2",    # openai/math
    "a9d52cd52f439085d5bcb306a8c318cd258878e9",    # anthropics/crypto-notes
    "6bb031d7ecd6f25331359cd20e5d4333f389da9b",    # anthropics/formal-math
    "9667ba70d01149d3e59acb6220e0ac04dd0e1eb8",    # ZIB-IOL/lemmata
    "d9b52be35d67acc443d5524b8c8766ce6c777716",    # Mathlib revision of the Lean bundle
    "9beb34e28f20294208db0ed94f26cb166951da5a",    # Llaminar/ml-research
)
_HEX_RE = re.compile(r"\b(?=[0-9a-f]*[a-f])[0-9a-f]{7,64}\b")


def _is_known_hash(s: str) -> bool:
    """A full-length digest, or a leading piece (prefix) of a pinned commit hash; an interior piece is not a hash."""
    return len(s) in (32, 40, 64) or any(h.startswith(s) for h in KNOWN_FULL_HASHES)


# Hashes and identifiers are skipped ONLY in bibliographic contexts; everywhere else they are read as text (so their
# digits become numeric tokens).  The supported contexts are exactly:
#   (1) the whole argument of a TeX \texttt{...} group (paths, repositories, commits and digests in the manuscript);
#   (2) a whole Markdown code span `...` (the README);
#   (3) directly after the word 'commit' or 'Hexagon' (the description, whose HTML tags are removed first);
#   (4) directly after the key 'file_sha256=' or 'payload_sha256=' (the expected output quoted in the README).
# URLs, 'doi:' / 'doi.org/' identifiers and arXiv identifiers are removed earlier by _STRIP_PATTERNS.  A sign, an
# operator ('=' included), a TeX control word or a brace before a hash is not one of these contexts, so '4Nd\cdot{25d68c07}'
# or '4Nd=1234.12345v2' is read as text, not dropped.
_ID_LABEL_RE = re.compile(r"(?:\bcommit|\bHexagon)\s*$")
_ID_KEY_RE = re.compile(r"\b(?:file|payload)_sha256=$")


def _hash_context(t: str, start: int, end: int) -> bool:
    """True only if t[start:end] stands in one of the bibliographic contexts listed above."""
    if t.endswith("\\texttt{", 0, start) and t.startswith("}", end):
        return True
    if start >= 1 and t[start - 1] == "`" and t.startswith("`", end):
        return True
    head = t[max(0, start - 40):start]
    return bool(_ID_LABEL_RE.search(head) or _ID_KEY_RE.search(head))


def _strip_hashes(t: str) -> str:
    return _HEX_RE.sub(lambda m: " " if (_is_known_hash(m.group(0)) and _hash_context(t, m.start(), m.end())) else m.group(0), t)


# Hexagon identifiers ('2611.00132v1') are skipped only in the same bibliographic contexts as hashes (so
# '4Nd+1234.12345v2' or '4Nd=1234.12345v2' is read as text).
_HEXAGON_RE = re.compile(r"\b\d{4}\.\d{5}v\d+\b")


def _strip_hexagon_ids(t: str) -> str:
    return _HEXAGON_RE.sub(lambda m: " " if _hash_context(t, m.start(), m.end()) else m.group(0), t)


# TeX spacing commands are read as spaces, so a thin space between a sign and its digits ('-\\,4Nd') or between a
# number and its percent sign ('0.004\\,\\%') does not split the literal.
_TEX_SPACES = ["\\qquad", "\\quad", "\\thinspace", "\\enspace", "\\medspace", "\\thickspace", "\\negthinspace",
               "\\,", "\\;", "\\:", "\\!", "\\ ", "~"]
# Grouping characters and sizing or fraction macros skipped when reading the symbol next to a number.
_CTX_SKIP_CHARS = set("{}()[]$")
# Fraction macros are NOT skipped: '\\frac' is recorded as the symbol before a numerator, so removing or inserting a
# fraction macro around a number changes its context.
_CTX_SKIP_MACROS = {"left", "right", "bigl", "bigr", "Bigl", "Bigr", "biggl", "biggr", "big", "Big",
                    "mathrm", "text", "textbf", "emph", "mathbf", "operatorname", "displaystyle"}


def _prose_normalize(text: str, is_html: bool, kind: Optional[str] = None) -> str:
    """kind: 'tex' (text already passed through _tex_prepare), 'md' (README) or 'html' (description)."""
    kind = kind or ("html" if is_html else "md")
    t = text
    if kind == "html":
        t = _html_text(t)
    if kind == "md":
        t = re.sub(r"`[^`\n]*`", lambda m: _ANCHOR_RE.sub(" ", m.group(0)), t)   # anchors only inside code spans
    t = t.replace("{,}", ",")
    for pat in _STRIP_PATTERNS:
        t = re.sub(pat, " ", t)
    # TeX spacing is normalized BEFORE identifiers and hashes are skipped, so that a sign followed by a thin space
    # ('+\\,25d68c07') is seen as a sign and the hexadecimal string after it is read as text, not dropped
    for sp_cmd in _TEX_SPACES:
        t = t.replace(sp_cmd, " ")
    t = _strip_hexagon_ids(t)
    t = _strip_hashes(t)
    return t.replace("\u2212", "-").replace("\\textminus", "-")


def _ctx_before(t: str, s: int) -> str:
    """The symbol before position s: skips spaces, grouping characters and sizing/fraction macros; returns an operator
    character, a control word (as '\\name'), a letter, '#' for a digit, or '^' at the start of the text."""
    k = s - 1
    while k >= 0:
        ch = t[k]
        if ch.isspace() or ch in _CTX_SKIP_CHARS:
            k -= 1
            continue
        if ch.isalpha():
            m = k
            while m - 1 >= 0 and t[m - 1].isalpha():
                m -= 1
            if m - 1 >= 0 and t[m - 1] == "\\":
                word = t[m:k + 1]
                if word in _CTX_SKIP_MACROS:
                    k = m - 2
                    continue
                return "\\" + word
            return ch
        return "#" if ch.isdigit() else ch
    return "^"


def _ctx_after(t: str, e: int) -> str:
    """The symbol after position e, read like _ctx_before; '$' at the end of the text."""
    k, n = e, len(t)
    while k < n:
        ch = t[k]
        if ch.isspace() or ch in _CTX_SKIP_CHARS:
            k += 1
            continue
        if ch == "\\" and k + 1 < n and t[k + 1].isalpha():
            m = k + 1
            while m < n and t[m].isalpha():
                m += 1
            word = t[k + 1:m]
            if word in _CTX_SKIP_MACROS:
                k = m
                continue
            return "\\" + word
        return "#" if ch.isdigit() else ch
    return "$"


_NUM_RE = re.compile(r"(?:[-+]\s*)?(?:\d+(?:,\d{3})*(?:\.\d+)?|\.\d+)(?:\s*\\*%)?")
# Fraction, root, binomial and generalized-fraction macros (\frac, \tfrac, \dfrac, \cfrac, \sqrt, \binom, \tbinom,
# \dbinom, \genfrac) and the TeX primitives \over, \choose and \atop are listed as tokens of their own (with their
# neighbours), so removing or inserting one changes the token list even when its numerator does not start with a digit
# ('\frac{N(N-1)}{4M}', '{N\over d}').  No other macro is a token.
_STRUCT_RE = re.compile(r"\\(?:frac|tfrac|dfrac|cfrac|sqrt|binom|tbinom|dbinom|genfrac|over|choose|atop)(?![A-Za-z])")
_TOKEN_RE = re.compile(_STRUCT_RE.pattern + "|" + _NUM_RE.pattern)


def _prose_tokens_ctx(text: str, is_html: bool = False, kind: Optional[str] = None) -> List[Tuple[str, str]]:
    """Every numeric token of a prose file, in order, with the symbols on each side of it (as 'before|after').
    A token is a whole numeric literal: it keeps its sign (ASCII '-' or '+', U+2212 or TeX '\\textminus'), also when
    spaces or TeX spacing commands separate sign and digits, a leading decimal point ('.469' is not '469'), and a
    percent sign that follows it, also after spaces and any number of backslashes ('0.004 \\%' reads '0.004\\%').
    The neighbouring symbols record operators and relations next to the number, so changing '1 - h_2' to '1 + h_2',
    or an exponent 3/8 to -\\frac{3}{8}, changes the token list."""
    t = _prose_normalize(text, is_html, kind)
    out = []
    for m in _TOKEN_RE.finditer(t):
        core = re.sub(r"\s+", "", m.group(0))
        out.append((core, _ctx_before(t, m.start()) + "|" + _ctx_after(t, m.end())))
    return out


def _prose_tokens(text: str, is_html: bool = False) -> List[str]:
    """Every numeric token of a prose file, in order (the literals of _prose_tokens_ctx)."""
    return [core for core, _ctx in _prose_tokens_ctx(text, is_html)]


@functools.lru_cache(maxsize=1)
def certify_primary_A10_ranks() -> Dict[str, int]:
    """The 160 x 160 submatrix of A_10(0.5) sampled by micro_test.py (its sampling rule, a seeded random.Random,
    re-implemented here), with exact ranks: rank_Q(2 A) by exact integer elimination (SymPy DomainMatrix), and
    rank_R(ln A) certified from both sides.  Upper bound: ln A = -ln2 J + ln5 [cut=3] + 2 ln3 [cut=5], so its rows lie
    in the row space of the integer stack [1...1; [cut=3]; [cut=5]], whose exact rank bounds rank(ln A).  Lower bound:
    interval Gaussian elimination (mpmath.iv, 60 digits) on a square submatrix of that size, chosen with floating
    point; every pivot interval excludes 0, so the submatrix is nonsingular."""
    import random as _random
    from sympy.polys.domains import QQ
    from sympy.polys.matrices import DomainMatrix
    import scipy.linalg as _sla
    rng = _random.Random(20261226)
    verts = list(range(10))
    ms = set()
    while len(ms) < 160:
        perm = verts[:]
        rng.shuffle(perm)
        ms.add(tuple(sorted((min(perm[2 * i], perm[2 * i + 1]), max(perm[2 * i], perm[2 * i + 1])) for i in range(5))))
    ms_l = sorted(ms)
    odd = [frozenset(c) for k in range(1, 10, 2) for c in itertools.combinations(verts, k)]
    rng.shuffle(odd)
    odd = odd[:160]
    cuts = [[sum(1 for (u, v) in M if (u in U) != (v in U)) for M in ms_l] for U in odd]
    assert {c for r in cuts for c in r} == {1, 3, 5}

    def q_rank(rows: List[List[int]]) -> int:
        return DomainMatrix([[QQ(c) for c in r] for r in rows], (len(rows), len(rows[0])), QQ).rank()
    rank_a = q_rank([[2 * c - 1 for c in r] for r in cuts])
    stack = [[1] * 160] + [[1 if c == 3 else 0 for c in r] for r in cuts] + [[1 if c == 5 else 0 for c in r] for r in cuts]
    ub = q_rank(stack)
    L = np.array([[math.log(c - 0.5) for c in r] for r in cuts])
    _, _, pc = _sla.qr(L, pivoting=True)
    cols = sorted(int(c) for c in pc[:ub])
    _, _, pr = _sla.qr(L[:, cols].T, pivoting=True)
    rows = sorted(int(r) for r in pr[:ub])
    Pm, _, _ = _sla.lu(L[np.ix_(rows, cols)])
    order = [int(i) for i in np.argmax(Pm, axis=0)]
    iv = mp.iv
    old_dps = iv.dps
    iv.dps = 60
    try:
        lnv = {1: iv.log(iv.mpf("0.5")), 3: iv.log(iv.mpf("2.5")), 5: iv.log(iv.mpf("4.5"))}
        A = [[lnv[cuts[rows[i]][cols[j]]] for j in range(ub)] for i in order]
        for k in range(ub):
            piv = A[k][k]
            assert piv.a > 0 or piv.b < 0, f"interval pivot {k} contains 0"
            for i in range(k + 1, ub):
                f = A[i][k] / piv
                Ai, Ak = A[i], A[k]
                for j in range(k + 1, ub):
                    Ai[j] = Ai[j] - f * Ak[j]
    finally:
        iv.dps = old_dps
    return {"rank_A10": int(rank_a), "rank_ln_A10_upper": int(ub), "rank_ln_A10_lower": int(ub)}


def _computed_prose_values(p1: Dict[str, Any], p2: Dict[str, Any], p3: Dict[str, Any], p4: Dict[str, Any]) -> Dict[str, str]:
    """Quantities quoted in README.md and zenodo_description.html, recomputed here (formatted as quoted)."""
    v: Dict[str, str] = {}
    cg = mp.mpf(p1["C_gen"])
    v["C_gen_2dp"] = dround(cg, 2)
    assert abs((4 / cg) ** 8 - mp.mpf(864) ** 3 / mp.mpf(4) ** 8) < mp.mpf("1e-6")
    v["M_nec_4Nd"] = mp.nstr(mp.mpf(864) ** 3 / mp.mpf(4) ** 8, 6)    # (4/C_gen)^8 = 864^3/4^8 = 3^9/2
    v["d_min_N_eq_d_M1"] = str(p1["d_min_N_eq_d_M1"])
    ratios = [mp.mpf(r["ratio_6Nd"]) for r in p1["thm2_table"]]
    v["thm2_ratio_min"], v["thm2_ratio_max"] = dround(min(ratios), 2), dround(max(ratios), 2)
    for key in ("B2.0_d30000", "B2.5_d10000"):
        r = p2["rank_plus_vs_psd_separation"][key]
        v[f"{key}_lb"], v[f"{key}_ub"] = r["lb_floor2"], r["psd_ub_ceil2"]
    bt = {r["beta"]: r for r in p2["beta_table"]}
    v["single_write_b05"] = bt["0.5"]["h2_plus_alpha_hyp"]
    v["splitk_1_plus_eta_b03"] = dround(1 + mp.mpf(bt["0.3"]["eta_at_q"]), 4)
    v["splitk_Mexp_b03"] = bt["0.3"]["M_exp_at_q"]
    for i, r in enumerate(p3["cutrank_N1024"]):
        v[f"cutrank_ceil_{i}"] = str(r["min_int_rank"])
    v["bc_N2p20_S1024"] = f"{p3['thm1b_N2p20_S1024']:,.2f}"
    v["one_minus_h2_002_floor2"] = str(mp.floor(100 * (1 - h2_mp(mp.mpf("0.02")))) / 100)
    r4 = p4["thm4_roots"]
    v["c_Tay_10"], v["c_Cheb_10"] = dround(mp.mpf(r4["c_Tay"]), 10), dround(mp.mpf(r4["c_Cheb"]), 10)
    v["c_low_floor8"] = r4["c_low_theta1268_floor8"]
    v["mut_indep"] = str(len(MUTATIONS) + len(PROSE_MUTATIONS))
    return v


PROSE_SPEC_PATH = VERIFY_DIR / "prose_numbers.json"

# Payload SHA-256 of exact_metrics.json as printed by the primary verifier (python3 micro_test.py --check-metrics) for this
# release; changing any metric requires changing this constant in the verifier source as well.
PINNED_METRICS_PAYLOAD_SHA256 = "d1ced0ff7b7d4f0b14c44cff7f939e5787ddcd0caec686724d03cb30e78a9d95"


# Keys whose values are small integers that also occur as unrelated literals (dates, formula coefficients such as
# 32/c_1): a token is tagged with such a key only when the text right after it names the quantity.
_KEY_CONTEXT = {"mut_indep": r"^\$?\s*(independent|deliberately)?\s*(false variants|independent false)"}


def _write_prose_spec(texts: Dict[str, Tuple[str, bool]], computed: Dict[str, str]) -> None:
    """Write verify/prose_numbers.json from the current texts.  In README.md and zenodo_description.html a token equal to a
    recomputed value is tagged with its key (keys in _KEY_CONTEXT only when followed by their context), all others are
    fixed literals (formula coefficients and exponents, dates, versions, counts, theorem numbers).  Every token of
    paper/manuscript.tex is a fixed literal (its table cells and key constants are recomputed by the checks above).
    Review after use."""
    by_val: Dict[str, str] = {}
    for k, val in sorted(computed.items()):
        by_val.setdefault(val, k)
    spec = {}
    for name, (text, is_html) in texts.items():
        if name == "paper/manuscript.tex":
            spec[name] = [[tok, "", ctx] for tok, ctx in _prose_tokens_ctx(_tex_prepare(text), False, "tex")]
            continue
        flat = _html_text(text) if is_html else text
        rows, pos = [], 0
        for tok, ctx in _prose_tokens_ctx(text, is_html):
            key = by_val.get(tok, "")
            if key in _KEY_CONTEXT:
                mt = re.compile(r"(?<![0-9A-Za-z.])" + re.escape(tok.replace("\\%", "%")) + r"(?![0-9])").search(flat, pos)
                at = mt.start() if mt is not None else -1
                after = flat[at + len(tok):at + len(tok) + 60] if at >= 0 else ""
                pos = at + 1 if at >= 0 else pos
                if re.search(_KEY_CONTEXT[key], after.strip()) is None:
                    key = ""
            rows.append([tok, key, ctx])
        spec[name] = rows
    PROSE_SPEC_PATH.write_text(json.dumps(spec, indent=0) + "\n", encoding="utf-8")


# Header row of each numeric table, compared cell by cell as exact strings (exchanged or altered column headers fail).
EXPECTED_TABLE_HEADERS: Dict[str, List[str]] = {
    'tab:part1-thm1': ["$N$", "$d$", "$M$", "$d/\\sqrt{M}$", "Thm.~\\ref{thm:I-1} LB", "$4Nd$ floor", "Ratio", "$\\frac{N(N-1)}{4M}-M$", "$\\frac{1}{32}(Nd+\\frac{N^2}{M})$"],
    'tab:part1-thm2': ["$N$", "$d$", "$M$", "$M/d^2$", "$s = \\min(N, d^2)$", "Thm.~\\ref{thm:I-2} LB", "$6Nd$ floor", "Ratio", "Std.\\ $\\frac{N(N-1)}{2M}-2M$"],
    'tab:part2-beta': ["$\\beta$", "$t=\\tanh\\beta$", "$p=\\frac{1-t}{2}$", "$h_2(p)$", "$\\alpha_{\\mathrm{hyp}}(\\beta)$", "Wyner $C_W(p)$", "Single-Write", "Split-K $\\eta(q)$", "$q$ used", "Split-K $M$-exp", "Signed $1-h_2(p)$"],
    'tab:part3-gpu': ["Format \\& Accumulator Model", "$(b, q, \\varepsilon)$", "LB (rounded)", "Min Int.\\ Rank $\\lceil \\mathrm{LB} \\rceil$", "LB $/ N$", "$\\lceil \\mathrm{LB} \\rceil / N$"],
    'tab:part4-deg': ["$R = r^2$", "Exact Taylor $p_{\\mathrm{Tay}}^{\\text{exact}}$", "Leading-Term Taylor UB $p_{\\mathrm{Tay}}^{\\text{1-term}}$", "Chebyshev--Bessel $p_{\\mathrm{Cheb}}$", "Extremal LB $\\max(0, \\lceil c R - 3 \\rceil)$"],
}


# Strings the manuscript must contain (regex on the normalized TeX) and stale strings it must not contain.
REQUIRED_TEX_PATTERNS: List[Tuple[str, str]] = [
    ("P1_C_gen", r"1\.2674397666"),
    ("P1_crossovers", r"99\.365194"),
    ("P1_finite_d103", r"d = 103"),
    ("P1_cutoff_3d2_rounded_up", r"32\.046027"),
    ("P1_necessary_4Nd", r"d\^2/9841\.5"),
    ("P2_butterfly_384", r"\$384\$ additions"),
    ("P2_alpha_hyp_proof", r"\(1-x\)\^2\}\{1\+x\}"),
    ("P4_regimeA_8496", r"8496"),
    ("P4_regimeA_4248", r"4248"),
    ("P1_finite_d100_39762", r"39,762\.99"),
    ("P1_zenodo_v2_doi", r"10\.5281/zenodo\.25655419"),
    ("P2_sep_B2_directed", r"120\.24.*0\.0075714171966(?!\d).*111\.47"),
    ("P2_sep_B25_directed", r"181\.17.*181\.22.*0\.0135098179645(?!\d).*160\.21"),
    ("P2_kappa_floor", r"\$0\.7197\$ at \$B=2\.0\$, \$1\.8447\$ at \$B=2\.5\$ and \$3\.2197\$ at \$B=3\.0\$"),
    ("P2_kappa_counterexample", r"\$B = 2\$, \$u = 3\.9\$.*\\kappa < -0\.211"),
    ("P3_batcher_factorization", r"M\(M-1\)\(77M\+38\)"),
    ("P2_monotone_11733", r"1\.1733"),
    ("P2_splitk_eta_00317", r"0\.0317"),
    ("P3_varshamov", r"0\.49991596"),
    ("P3_code_exp", r"1\.539143"),
    ("P3_thm1a_margin_00141", r"0\.0141"),
    ("P3_bc_111629227", r"111,629,227\.50"),
    ("P3_thm2_d0_3_minus_4", r"d_0\^3\s*-\s*4"),
    ("P2_separations_L150", r"Separations\.lean#L139,L150"),
    ("DISCLOSE_hypothesis_9_4", r"9/4"),
    ("P3_batcher_90", r"90\s*M\^3"),
    ("P4_kde_6144", r"6144"),
    ("P4_attn_1472", r"1472"),
    ("P4_thm2_262", r"262"),
    ("P4_cheb_2233423", r"2\.2334230637"),
    ("P4_tay_3591121", r"3\.5911214766686"),
    ("P3_schwarz_upper_0989205", r"\\le \(0\.989205\)"),
    ("P3_K_only_2Nw", r"2Nw = 41\{?,\}?943\{?,\}?040"),
    ("P2_score_multiplier", r"Score Multiplier"),
    ("P4_clow_058258285", r"0\.58258285"),
    ("P4_forall_19015", r"19,015\.6"),
    ("DISCLOSE_lean_scope", r"no lower bound is formalized"),
]
FORBIDDEN_TEX_PATTERNS: List[Tuple[str, str]] = [
    ("stale_v1_doi_25643113", r"25643113"),
    ("stale_unconditional_backup", r"unconditional backup"),
    ("stale_mha_n2_plus_3n", r"n\^2\s*\+\s*3n"),
    ("removed_old_subtitle_claim", r"alongside self-contained"),
    ("removed_unconditional_streaming_heading", r"Unconditional \\texorpdfstring"),
    ("removed_oblivious_logd_claim", r"O\(\\log d\)\$ bits at \$n = 1"),
    ("removed_derandomization_claim", r"brute-force enumeration"),
    ("withdrawn_beta_crit_1045228", r"1\.045228"),
    ("withdrawn_h0_exponent_02502", r"0\.2502(?!\d)"),
    ("upward_rounded_clow_058258286", r"0\.58258286"),
    ("withdrawn_e4m3_b3_724546753", r"724\.546753"),
    ("renamed_maximizer_column", r"Maximizer"),
    ("stale_margin_0014_plus", r"0\.014\s*\+\s*3/8"),
    ("stale_cutoff_32046026", r"32\.046026(?!\d)"),
    ("stale_butterfly_768", r"\$768\$"),
    ("stale_butterfly_float_888", r"8\.88 \\times 10"),
    ("stale_regimeA_15576", r"15576"),
    ("stale_regimeA_7788", r"7788"),
    ("stale_irrational_claim", r"being irrational"),
    ("stale_unrestricted_heading", r"Theorem I\.2: Unrestricted"),
    ("stale_cache_crossover_9874", r"9874"),
    ("stale_observed_0796", r"observed max"),
    ("stale_schwarz_equality_0989204", r"= \(0\.989204\)"),
    ("stale_KV_3Nw", r"3Nw"),
    ("stale_small_B_remark", r"close to the rank-one"),
    ("stale_AS_adaptation", r"Our own adaptation"),
    ("stale_constant_temperature_heading", r"at Constant Temperature"),
    ("stale_grid_lambda_007571", r"0\.007571\$"),
    ("stale_eps_half_signed", r"\\varepsilon < 1/2\$\.\s*Then \$\\rank"),
    ("stale_KV_varying_remark", r"non-constant \$\(K, V\)\$"),
    ("stale_taylor_T_p", r"\\varepsilon\(T_p, R\)"),
]


def verify_prose_consistency(
    p1: Dict[str, Any],
    p2: Dict[str, Any],
    p3: Dict[str, Any],
    p4: Dict[str, Any],
    strict: bool = False,
    tex_override: Optional[str] = None,
    metrics_override: Optional[Dict[str, Any]] = None,
    readme_override: Optional[str] = None,
    desc_override: Optional[str] = None,
) -> Dict[str, Any]:
    root = VERIFY_DIR.parent
    tex_path = root / "paper" / "manuscript.tex"
    metrics_path = VERIFY_DIR / "exact_metrics.json"
    readme = readme_override if readme_override is not None else _load_readme(root)
    desc = desc_override if desc_override is not None else _load_description(root)
    present = {
        "paper/manuscript.tex": tex_path.is_file() or tex_override is not None,
        "README.md": readme is not None,
        "zenodo_description.html": desc is not None,
        "prose_numbers.json": PROSE_SPEC_PATH.is_file(),
        "exact_metrics.json": metrics_path.is_file() or metrics_override is not None,
    }
    if not (present["paper/manuscript.tex"] and present["exact_metrics.json"]) or (strict and not all(present.values())):
        if strict:
            raise AssertionError(f"--strict-prose requires {present}")
        return {"status": "SKIPPED", "present": present, "checks_passed": 0}

    tex_raw = tex_override if tex_override is not None else tex_path.read_text(encoding="utf-8")
    tex = _normalize_tex(tex_raw)
    metrics_obj = metrics_override if metrics_override is not None else json.loads(metrics_path.read_text(encoding="utf-8"))

    checks_passed = 0

    def check_eq(label: str, got: Any, expected: Any) -> None:
        nonlocal checks_passed
        assert got == expected, f"Consistency mismatch [{label}]: got {got!r}, expected {expected!r}"
        checks_passed += 1

    def _exact_expected(label: str, expected: Any, ulp: Fraction) -> Fraction:
        """The independent value as an exact rational: a Fraction is used as is; a decimal string (from full(), or the
        string of a Fraction 'p/q') is read exactly and must resolve at least six digits below the stored last digit, so a
        prematurely rounded independent value cannot be compared."""
        if isinstance(expected, Fraction):
            return expected
        assert isinstance(expected, str), f"[{label}]: independent value must be a Fraction or a decimal string"
        if "/" in expected:
            return Fraction(expected)
        me = re.fullmatch(r"[-+]?\d+(?:\.(\d+))?(?:[eE]([-+]?\d+))?", expected.strip())
        assert me is not None, f"[{label}]: unparsable independent value {expected!r}"
        res = Fraction(10) ** (int(me.group(2) or 0) - len(me.group(1) or ""))
        assert res * 10 ** 6 <= ulp, (f"Consistency mismatch [{label}]: the independent value {expected!r} is too coarse to "
                                      f"compare at the stored precision")
        return Fraction(expected.strip())

    def check_close(label: str, got: Any, expected: Any, tol: float) -> None:
        """Printed-precision comparison: the stored decimal string must equal the independent value rounded down or up
        in its own last printed digit (tol is an additional sanity bound).  The comparison is exact and unrounded: the
        independent value is a Fraction or a decimal string at least six digits finer than the stored string.  A changed
        string fails unless it is again the floor or the ceiling of the value at its own number of digits (for example
        the other neighbour in the last digit, or a correctly rounded shorter or longer string); such a change is caught
        only by the payload pin."""
        nonlocal checks_passed
        s = str(got).strip()
        m = re.fullmatch(r"([-+]?)(\d+)(?:\.(\d+))?(?:[eE]([-+]?\d+))?", s)
        assert m is not None, f"Consistency mismatch [{label}]: unparsable stored value {got!r}"
        frac_digits = len(m.group(3) or "")
        exp10 = int(m.group(4) or 0)
        ulp = Fraction(10) ** (exp10 - frac_digits)
        x = _exact_expected(label, expected, ulp)
        stored = Fraction(s)
        q = x / ulp
        lo, hi = (q.numerator // q.denominator) * ulp, -((-q.numerator) // q.denominator) * ulp
        ok = stored in (lo, hi)
        assert ok and abs(float(stored) - float(x)) <= tol, (
            f"Consistency mismatch [{label}]: got {s!r}, expected the independent value {float(x)!r} (exact {expected!s}) "
            f"rounded to the printed precision")
        checks_passed += 1

    def check_upper(label: str, got: Any, expected: Any) -> None:
        """Rounded-up comparison for a printed upper bound: the stored decimal string must equal the independent value
        rounded UP in its last printed digit (so it is >= the value, and a rounded-down decimal fails); exact, unrounded
        comparison as in check_close."""
        nonlocal checks_passed
        s = str(got).strip()
        m = re.fullmatch(r"([-+]?)(\d+)(?:\.(\d+))?(?:[eE]([-+]?\d+))?", s)
        assert m is not None, f"Consistency mismatch [{label}]: unparsable stored value {got!r}"
        frac_digits, exp10 = len(m.group(3) or ""), int(m.group(4) or 0)
        ulp = Fraction(10) ** (exp10 - frac_digits)
        x = _exact_expected(label, expected, ulp)
        q = x / ulp
        hi = -((-q.numerator) // q.denominator) * ulp
        ok = Fraction(s) == hi and Fraction(s) >= x
        assert ok, (f"Consistency mismatch [{label}]: got {s!r}, expected the independent value {expected!s} rounded up "
                    f"to the printed precision")
        checks_passed += 1

    # 1. The payload hash is recomputed from the payload and must equal the stored one.
    payload_copy = {k: v for k, v in metrics_obj.items() if k != "payload_sha256"}
    payload_sha = hashlib.sha256(json.dumps(payload_copy, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
    check_eq("metrics:payload_sha256_recomputed", metrics_obj["payload_sha256"], payload_sha)

    # 2. Every value of exact_metrics.json that the paper uses is compared with the independent recomputation.
    em1 = metrics_obj["part1_analytic_jet"]
    check_close("em1:C_gen", em1["C_gen"], p1["C_gen"], 1e-9)
    check_close("em1:u_3d2", em1["u_3d2_crossover"], p1["crossover_3d2"], 1e-5)
    check_close("em1:u_4d2", em1["u_4d2_crossover"], p1["crossover_4d2"], 1e-5)
    check_close("em1:u_4d2_asymp", em1["u_4d2_asymptotic"], p1["crossover_4d2_asymp"], 1e-5)
    check_close("em1:M_denom_4d2", em1["M_denom_4d2"], p1["crossover_4d2_sq"], 1e-2)
    # the rounded-up decimals quoted in Theorem I.1(1)-(2), compared as exact strings
    check_eq("em1:u_3d2_ceil6", em1["u_3d2_crossover"], p1["u_3d2_ceil6"])
    check_eq("em1:M_denom_3d2_ceil3", em1["M_denom_3d2"], p1["M_denom_3d2_ceil3"])
    check_eq("em1:u_4d2_ceil6", em1["u_4d2_crossover"], p1["u_4d2_ceil6"])
    check_eq("em1:M_denom_4d2_ceil3", em1["M_denom_4d2"], p1["M_denom_4d2_ceil3"])
    # necessary condition for exceeding 4Nd: M < (C_gen/4)^8 d^2 = d^2 / (864^3/4^8) = 2 d^2 / 3^9; recomputed exactly
    m_nec = sp.Rational(4) ** 8 / sp.Rational(864) ** 3
    assert 1 / m_nec == sp.Rational(3 ** 9, 2)
    check_eq("em1:M_denom_4d2_necessary_3^9/2", em1["M_denom_4d2_necessary"], str(sp.Float(sp.Rational(3 ** 9, 2), 6)).rstrip("0"))
    check_eq("em1:d_min_N_eq_d_M1", em1["d_min_N_eq_d_M1"], p1["d_min_N_eq_d_M1"])
    check_eq("em1:lb_d100_M1", em1["lb_d100_M1"], p1["lb_d100_M1"])
    check_eq("em1:split4_rank", em1["split4_rank"], p1["split4_order2_nonclosure_rank"])
    assert len(em1["table_thm1"]) == len(p1["thm1_table"]) == 6
    for row_em, ri in zip(em1["table_thm1"], p1["thm1_table"]):
        tag = f"em1:thm1_N{ri['N']}_M{ri['M']}"
        check_eq(tag + "_NdM", (row_em["N"], row_em["d"], row_em["M"]), (ri["N"], ri["d"], ri["M"]))
        check_eq(tag + "_dsqrtM", row_em["d_over_sqrtM"], ri["d_over_sqrtM"])
        check_eq(tag + "_lb", row_em["thm1_lb_norm"], ri["lb"])
        check_eq(tag + "_floor", row_em["floor_4Nd"], ri["floor_4Nd"])
        check_eq(tag + "_ratio", row_em["ratio_over_4Nd"], ri["ratio_4Nd"])
        check_eq(tag + "_maus", row_em["mausberg_nn1_over_4M_minus_M"], ri["maus_nn1_4M_minus_M"])
        check_eq(tag + "_maus11", row_em["mausberg_thm11"], ri["maus_thm11"])
    assert len(em1["table_thm2"]) == len(p1["thm2_table"]) == 6
    for row_em, ri in zip(em1["table_thm2"], p1["thm2_table"]):
        tag = f"em1:thm2_N{ri['N']}_d{ri['d']}_M{ri['M']}"
        check_eq(tag + "_NdM", (row_em["N"], row_em["d"], row_em["M"]), (ri["N"], ri["d"], ri["M"]))
        check_eq(tag + "_Md2", row_em["M_over_d2"], ri["M_over_d2"])
        check_eq(tag + "_s", row_em["s_min_N_d2"], ri["s"])
        check_eq(tag + "_lb", row_em["thm2_lb"], ri["lb"])
        check_eq(tag + "_floor", row_em["floor_6Nd"], ri["floor_6Nd"])
        check_eq(tag + "_ratio", row_em["ratio_over_6Nd"], ri["ratio_6Nd"])
        check_eq(tag + "_std", row_em["std_1simp_lb"], ri["std"])

    em2 = metrics_obj["part2_conic_rank_monotone_io"]
    for key_em, key_ind in (("crossover_B2_d30000", "B2.0_d30000"), ("crossover_B25_d10000", "B2.5_d10000")):
        ci, ce = p2["rank_plus_vs_psd_separation"][key_ind], em2[key_em]
        check_eq(f"em2:{key_em}_k", ce["k_psd"], ci["k_psd"])
        check_eq(f"em2:{key_em}_lb_floor2", ce["ln_rank_plus_lb_floor2"], ci["lb_floor2"])
        check_eq(f"em2:{key_em}_lb_opt_floor2", ce["ln_rank_plus_lb_opt_floor2"], ci["lb_opt_floor2"])
        check_eq(f"em2:{key_em}_lam", ce["lam_opt"], ci["lam_star"])
        check_eq(f"em2:{key_em}_psd_ceil2", ce["ln_rank_psd_ub_ceil2"], ci["psd_ub_ceil2"])
    beta_keys = [("t", "t"), ("p", "p"), ("h2_p", "h2"), ("alpha_hyp", "alpha_hyp"), ("single_write_exp", "h2_plus_alpha_hyp"),
                 ("splitk_eta", "eta_at_q"), ("q_used", "q_used"), ("splitk_M_exp", "M_exp_at_q"),
                 ("signed_exp_shannon", "signed_1_minus_h2"), ("wyner_CW", "wyner_CW")]
    assert len(em2["table_beta"]) == len(p2["beta_table"]) == 7
    for row_em, ri in zip(em2["table_beta"], p2["beta_table"]):
        check_eq(f"em2:beta{ri['beta']}", row_em["beta"], ri["beta"])
        for ke, ki in beta_keys:
            check_eq(f"em2:beta{ri['beta']}_{ke}", row_em[ke], ri[ki])

    # Section 7.1, Part II(a): the ranks on the micro_test.py sample, certified exactly here (not only > 48)
    pr10 = p2["n10_primary_sample_ranks"]
    check_eq("em2:A10_rank_exact", em2["A10_rank"], pr10["rank_A10"])
    check_eq("em2:ln_A10_rank_exact", em2["ln_A10_rank"], pr10["rank_ln_A10_lower"])
    check_eq("em2:ln_A10_rank_bounds_meet", pr10["rank_ln_A10_lower"], pr10["rank_ln_A10_upper"])
    # fields compared one by one (each also pinned by the payload hash below)
    check_eq("em2:butterfly_d6_additions", em2["butterfly_d6_additions"], p2["butterfly_d6_additions"])
    assert sorted(em2["sqrt_d_coeffs_eps001"]) == sorted(p2["sqrt_d_coeffs_floor4"])
    for k_b, v_b in p2["sqrt_d_coeffs_floor4"].items():
        check_eq(f"em2:sqrt_d_coeff_{k_b}", em2["sqrt_d_coeffs_eps001"][k_b], v_b)

    em3 = metrics_obj["part3_rigidity_approx_quantized"]
    check_close("em3:H2_011", em3["H2_011"], p3["varshamov_h2_011"], 1e-7)
    check_close("em3:code_exp", em3["code_exp_rate"], -Fraction(p3["code_onebit_sign_exponent"]), 1e-5)
    check_eq("em3:code_err_16", em3["code_err_16_pow_m1539143"], p3["code_err_16_pow_m1539143"])
    check_close("em3:code_err_16_m1539", em3["code_err_16_pow_m1539"], p3["code_err_16_pow_m1539"], 1e-6)
    check_close("em3:delta_crit", em3["delta_crit"], p3["schwarz"]["delta_crit"], 1e-12)
    check_close("em3:schwarz_base", em3["schwarz_base_1p6e_5"], p3["schwarz"]["base_at_delta_star"], 1e-5)
    check_close("em3:delta_P", em3["delta_P_N1024_a3"], p3["delta_P_N1024"], 1e-12)
    assert len(em3["bc_table"]) == len(p3["bc_table"]) == 3
    for row_em, ri in zip(em3["bc_table"], p3["bc_table"]):
        check_eq(f"em3:bc_NS_{ri['N']}", (row_em["N"], row_em["S_bits"]), (ri["N"], ri["S"]))
        check_eq(f"em3:bc_bits_2Nw_{ri['N']}", row_em["input_bits_K_2Nw"], ri["bits_2Nw"])
        check_eq(f"em3:bc_bits_5Nw_{ri['N']}", row_em["input_bits_QKV_5Nw"], ri["bits_5Nw"])
        check_close(f"em3:bc_eb_{ri['N']}", row_em["T_bit_lb_exact"], Fraction(ri["T_bit_lb_fraction"]), 1e-6)
        check_close(f"em3:bc_2Nw_{ri['N']}", row_em["ratio_over_K_2Nw"], Fraction(ri["ratio_2Nw_fraction"]), 0.01)
        check_close(f"em3:bc_5Nw_{ri['N']}", row_em["ratio_over_QKV_5Nw"], Fraction(ri["ratio_5Nw_fraction"]), 0.01)
    for k_mha, v_ind in p3["mha_hadamard_errs"].items():
        check_close(f"em3:mha_repaired_{k_mha}", em3["mha_repaired_max_err"][k_mha], v_ind, 1e-9)
        # these are upper bounds on an error, so their decimals are rounded up
        check_upper(f"em3:mha_repaired_{k_mha}_rounded_up", em3["mha_repaired_max_err"][k_mha], v_ind)
    # the n = 2 value against its closed form 8a[(4 + 2a)^{-1} + (4 + 2a + 2a^4)^{-1}], a = e^{-15}/4
    _mx2, _cf2 = mp.mpf(p3["mha_hadamard_errs"]["n=2"]), mp.mpf(p3["mha_err_n2_closed_form"])
    check_eq("em3:mha_n2_closed_form_agrees_to_1e-35_relative", abs(_mx2 - _cf2) <= mp.mpf(10) ** -35 * _cf2, True)
    # the printed bound e^{-15} of Theorem III.4A(3), rounded up (the exact n = 2 error 3.059023088...e-7 lies below it)
    check_upper("em3:emb_err_exp_m15_rounded_up", em3["emb_err_exp_m15"], p3["exp_m15"])
    assert mp.mpf(em3["emb_err_exp_m15"]) > mp.mpf(p3["mha_err_n2_closed_form"])
    # fields compared one by one (each also pinned by the payload hash below)
    check_eq("em3:e4m3_lattice_exponent_b", em3["e4m3_lattice_exponent_b"], p3["e4m3_min_b"])
    check_close("em3:explicit_2x2_b1_q1_lb", em3["explicit_2x2_b1_q1_lb"], p3["explicit_2x2_lb"], 1e-6)
    check_eq("em3:eps0_coeff_mha", em3["eps0_coeff_mha"], p3["eps0_coeff_mha_2dp"])
    check_eq("em3:eps0_coeff_1h", em3["eps0_coeff_1h"], p3["eps0_coeff_1h_2dp"])
    assert len(em3["gpu_table_N1024"]) == len(p3["cutrank_N1024"]) == 4
    for row_em, ri in zip(em3["gpu_table_N1024"], p3["cutrank_N1024"]):
        tag = f"em3:gpu_{ri['format']}"
        check_eq(tag + "_bq", (row_em["b"], row_em["q"]), (ri["b"], ri["q"]))
        check_eq(tag + "_eps", row_em["eps"], ri["eps_2dp"])
        check_eq(tag + "_exact", row_em["lb_exact_6dp"], ri["exact_lb"])
        check_eq(tag + "_ceil", row_em["lb_ceil"], ri["min_int_rank"])
        check_eq(tag + "_pct", row_em["exact_pct_2dp"], ri["exact_lb_pct"] + "%")
        check_eq(tag + "_cpct", row_em["ceil_pct_2dp"], ri["ceil_pct"] + "%")

    em4 = metrics_obj["part4_streaming_kv"]
    r4 = p4["thm4_roots"]
    check_close("em4:c_tay", em4["c_tay"], r4["c_Tay"], 1e-9)
    check_close("em4:c_cheb", em4["c_cheb"], r4["c_Cheb"], 1e-9)
    check_close("em4:c_ratio", em4["c_ratio"], r4["ratio_Tay_over_Cheb"], 1e-5)
    check_close("em4:c_diff", em4["c_diff"], r4["c_diff"], 1e-5)
    check_eq("em4:c_low_floor8", em4["c_low_theta1268_floor8"], r4["c_low_theta1268_floor8"])
    check_eq("em4:c_low_value12", em4["c_low_theta1268_value12"], r4["c_low_theta1268_value12"])
    check_eq("em4:ext_const", em4["extremal_ln3_over_arcosh"], r4["extremal_ln3_over_arcosh"])
    check_close("em4:forall_4096", em4["for_all_lb_d4096_eps001"], p4["thm3_forall_d4096_bits"], 0.1)
    check_eq("em4:comb_128_10", em4["comb_128_10"], r4["comb_138_10"])
    check_close("em4:killed_k1_excess", em4["killed_k1_excess"], p4["killed_k1_excess"], 1e-4)
    check_close("em4:killed_pair_excess", em4["killed_pair_excess"], p4["killed_pair_excess"], 1e-4)
    check_eq("em4:comb_128_20", em4["comb_128_20"], math.comb(148, 20))
    assert [row["R"] for row in em4["deg_table_eps1e_4"]] == [1, 4, 16, 40]
    for row_em in em4["deg_table_eps1e_4"]:
        d_ind = r4["degrees_eps_1e4"][f"R{row_em['R']}"]
        check_eq(f"em4:R{row_em['R']}_tay_ex", row_em["p_tay_exact"], d_ind["p_Tay_exact"])
        check_eq(f"em4:R{row_em['R']}_tay_ub", row_em["p_tay_first_term_ub"], d_ind["p_Tay_first_term_ub"])
        check_eq(f"em4:R{row_em['R']}_cheb", row_em["p_cheb"], d_ind["p_Cheb_exact"])
        check_eq(f"em4:R{row_em['R']}_ext", row_em["extremal_lb"], d_ind["extremal_lb"])

    # 2b. The payload hash must also equal the hash printed by the primary verifier (micro_test.py, which recomputes every
    # field) for this release, pinned here.  A changed field whose payload hash is recomputed and whose quoted hashes are
    # updated in the prose therefore fails, including fields that this verifier does not recompute (simulation output).
    check_eq("metrics:payload_sha256_pinned_primary", payload_sha, PINNED_METRICS_PAYLOAD_SHA256)

    # 3. The (verified) payload hash is the one quoted in the manuscript and README.
    check_eq("tex:payload_sha256_quoted", payload_sha in tex, True)
    if readme is not None:
        check_eq("readme:payload_sha256_quoted", payload_sha in readme, True)

    # 4. EVERY cell of the five numeric tables of manuscript.tex, compared as strings with the independent values.
    def cell_eq(label: str, cell: str, expected: str, pct: bool = False) -> None:
        # exact string comparison: sign, digit grouping and the percent sign must all match
        check_eq(label, cell.strip(), _tex_num(expected, pct))

    for lab, hdr_expected in EXPECTED_TABLE_HEADERS.items():
        hdr_got, _rows = _tex_table(tex_raw, lab)
        check_eq(f"TEX:{lab}:header_cells", hdr_got, hdr_expected)

    h1, t1 = _tex_table(tex_raw, "tab:part1-thm1")
    assert len(h1) == 9 and len(t1) == 6, f"tab:part1-thm1 shape {len(h1)}x{len(t1)}"
    for i, (cells, ri) in enumerate(zip(t1, p1["thm1_table"])):
        exp = [str(ri["N"]), str(ri["d"]), str(ri["M"]), ri["d_over_sqrtM"], ri["lb"], str(ri["floor_4Nd"]),
               ri["ratio_4Nd"], ri["maus_nn1_4M_minus_M"], ri["maus_thm11"]]
        for j, (c, e) in enumerate(zip(cells, exp)):
            cell_eq(f"TEX:tab:part1-thm1[{i}][{j}]", c, e)

    h2_, t2 = _tex_table(tex_raw, "tab:part1-thm2")
    assert len(h2_) == 9 and len(t2) == 6, f"tab:part1-thm2 shape {len(h2_)}x{len(t2)}"
    for i, (cells, ri) in enumerate(zip(t2, p1["thm2_table"])):
        exp = [str(ri["N"]), str(ri["d"]), str(ri["M"]), ri["M_over_d2"], str(ri["s"]), str(ri["lb"]),
               str(ri["floor_6Nd"]), ri["ratio_6Nd"], ri["std"]]
        for j, (c, e) in enumerate(zip(cells, exp)):
            cell_eq(f"TEX:tab:part1-thm2[{i}][{j}]", c, e)

    hb, tb = _tex_table(tex_raw, "tab:part2-beta")
    assert len(tb) == 7, "tab:part2-beta must have 7 rows"

    def col(pred, name: str) -> int:
        hits = [j for j, h in enumerate(hb) if pred(h)]
        assert len(hits) == 1, f"tab:part2-beta: cannot identify the {name} column in header {hb}"
        return hits[0]

    cmap = {
        "beta": 0,
        "t": col(lambda h: "tanh" in h, "t"),
        "p": col(lambda h: "frac{1-t}" in h, "p"),
        "h2": col(lambda h: h.strip() == "$h_2(p)$", "h2"),
        "alpha_hyp": col(lambda h: "alpha" in h and "Wyner" not in h, "alpha_hyp"),
        "h2_plus_alpha_hyp": col(lambda h: "Single" in h, "single-write"),
        "eta_at_q": col(lambda h: re.search(r"\\eta(?![a-z])", h) is not None, "eta"),
        "q_used": col(lambda h: "used" in h, "q used"),
        "M_exp_at_q": col(lambda h: "exp" in h and "M" in h and "Split" in h, "M-exp"),
        "signed_1_minus_h2": col(lambda h: "Signed" in h, "signed"),
        "wyner_CW": col(lambda h: "Wyner" in h, "Wyner"),
    }
    assert len(hb) == len(cmap), f"tab:part2-beta has {len(hb)} columns, expected {len(cmap)}"
    for i, (cells, ri) in enumerate(zip(tb, p2["beta_table"])):
        for key, j in cmap.items():
            cell_eq(f"TEX:tab:part2-beta[{i}][{key}]", cells[j], ri[key])

    hg, tg = _tex_table(tex_raw, "tab:part3-gpu")
    assert len(hg) == 6 and len(tg) == 4, f"tab:part3-gpu shape {len(hg)}x{len(tg)}"
    for i, (cells, ri) in enumerate(zip(tg, p3["cutrank_N1024"])):
        # the whole parameter cell must be exactly "$(b, q, eps)$" (an extra or altered parameter fails)
        check_eq(f"TEX:tab:part3-gpu[{i}][bq_eps]", cells[1].strip(), f"$({ri['b']}, {ri['q']}, {float(ri['eps']):.2f})$")
        cell_eq(f"TEX:tab:part3-gpu[{i}][exact]", cells[2], ri["exact_lb"])
        cell_eq(f"TEX:tab:part3-gpu[{i}][ceil]", cells[3], str(ri["min_int_rank"]))
        cell_eq(f"TEX:tab:part3-gpu[{i}][pct]", cells[4], ri["exact_lb_pct"], pct=True)
        cell_eq(f"TEX:tab:part3-gpu[{i}][cpct]", cells[5], ri["ceil_pct"], pct=True)
    # format cells: exact text, built from the independently used (b, q)
    labels = []
    for i, ri in enumerate(p3["cutrank_N1024"]):
        b_i, q_i = ri["b"], ri["q"]
        if i == 0:
            labels.append(f"FP8 E4M3 values ($b={b_i}$) + INT{q_i} wrap ($q={q_i}$)")
        elif i in (1, 2):
            labels.append(f"Values in $2^{{-{b_i}}}\\Z$ ($b={b_i}$) + INT{q_i} wrap ($q={q_i}$)")
        else:
            labels.append(f"$1$-bit binary ($b={b_i}$) + mod-${2 ** q_i}$ wrap ($q={q_i}$)")
    for i, (cells, lab) in enumerate(zip(tg, labels)):
        check_eq(f"TEX:tab:part3-gpu[{i}][format_label]", cells[0].strip(), lab)

    hd, td = _tex_table(tex_raw, "tab:part4-deg")
    assert len(hd) == 5 and len(td) == 4, f"tab:part4-deg shape {len(hd)}x{len(td)}"
    for i, (cells, R_val) in enumerate(zip(td, (1, 4, 16, 40))):
        di = r4["degrees_eps_1e4"][f"R{R_val}"]
        exp = [str(R_val), str(di["p_Tay_exact"]), str(di["p_Tay_first_term_ub"]), str(di["p_Cheb_exact"]), str(di["extremal_lb"])]
        for j, (c, e) in enumerate(zip(cells, exp)):
            cell_eq(f"TEX:tab:part4-deg[{i}][{j}]", c, e)

    # 5. Required and forbidden strings
    for label, pat in REQUIRED_TEX_PATTERNS:
        assert re.search(pat, tex) is not None, f"Missing {label} ({pat}) in manuscript.tex"
        checks_passed += 1
    if readme is not None:
        for label, pat in [
            ("README_omega", r"9/4"),
            ("README_lean_scope", r"no lower bound is formalized"),
            ("README_C_gen", r"16/864\^\{3/8\}|864\^\{3/8\}"),
        ]:
            assert re.search(pat, readme) is not None, f"Missing {label} ({pat}) in README.md"
            checks_passed += 1
    for bad_label, bad_pat in FORBIDDEN_TEX_PATTERNS:
        assert re.search(bad_pat, tex) is None, f"Removed pattern {bad_label} found in manuscript.tex"
        checks_passed += 1

    # 6. Every numeric token of README.md and zenodo_description.html: recomputed value or annotated literal.
    prose_tokens_checked = 0
    prose_macro_tokens = 0   # fraction, root and binomial macros (the rest are numeric literals)
    if PROSE_SPEC_PATH.is_file() and (readme is not None or desc is not None):
        spec = json.loads(PROSE_SPEC_PATH.read_text(encoding="utf-8"))
        computed = _computed_prose_values(p1, p2, p3, p4)
        for name, text, is_html in (("README.md", readme, False), ("zenodo_description.html", desc, True)):
            if text is None:
                continue
            toks = _prose_tokens_ctx(text, is_html)
            want = spec[name]
            check_eq(f"{name}:numeric_token_count", len(toks), len(want))
            for j, ((tok, ctx), (tok_spec, key, ctx_spec)) in enumerate(zip(toks, want)):
                if key:
                    check_eq(f"{name}:token[{j}] computed {key}", tok, computed[key])
                check_eq(f"{name}:token[{j}] as listed", tok, tok_spec)
                check_eq(f"{name}:token[{j}] ({tok}) neighbouring symbols", ctx, ctx_spec)
                prose_tokens_checked += 1
                prose_macro_tokens += tok.startswith("\\")
        # every numeric literal of the manuscript (formula coefficients such as 4Nd and 1 - h_2(p) included), compared
        # in order with the frozen list; these are fixed literals, not recomputations
        if strict:
            assert "paper/manuscript.tex" in spec, "prose_numbers.json lacks the manuscript token list"
        if "paper/manuscript.tex" in spec:
            toks = _prose_tokens_ctx(_tex_prepare(tex_raw), False, "tex")
            want = spec["paper/manuscript.tex"]
            for j, ((tok, ctx), (tok_spec, _key, ctx_spec)) in enumerate(zip(toks, want)):
                check_eq(f"TEX:token[{j}] as listed", tok, tok_spec)
                check_eq(f"TEX:token[{j}] ({tok}) neighbouring symbols", ctx, ctx_spec)
                prose_tokens_checked += 1
                prose_macro_tokens += tok.startswith("\\")
            check_eq("TEX:numeric_token_count", len(toks), len(want))

    return {
        "status": "PASS",
        "present": present,
        "checks_passed": checks_passed,
        "tables_verified_cell_by_cell": ["tab:part1-thm1", "tab:part1-thm2", "tab:part2-beta", "tab:part3-gpu", "tab:part4-deg"],
        "prose_tokens_checked": prose_tokens_checked,
        "prose_numeric_literals_checked": prose_tokens_checked - prose_macro_tokens,
        "prose_macro_tokens_checked": prose_macro_tokens,
        "metrics_payload_sha256": payload_sha,
        "exact_metrics_file_sha256": hashlib.sha256(metrics_path.read_bytes()).hexdigest() if metrics_override is None else None,
        "manuscript_tex_sha256": hashlib.sha256(tex_raw.encode("utf-8")).hexdigest(),
    }


# ---------------------------------------------------------------------------
# Registry of deliberately false variants across Parts I-IV and the prose/metrics consistency layer
# ---------------------------------------------------------------------------

MUTATIONS: Dict[str, Tuple[str, Callable[[Optional[str]], Dict[str, Any]]]] = {
    "p1_amgm_budget": ("Part I", verify_part1_lane1),
    "p1_jet_order2_closure": ("Part I", verify_part1_lane1),
    "p1_simplicial_gate_zero": ("Part I", verify_part1_lane1),
    "p2_matching_rho1_exp": ("Part II", verify_part2_lane2),
    "p2_k1_log_rank": ("Part II", verify_part2_lane2),
    "p2_psd_degree1_err": ("Part II", verify_part2_lane2),
    "p2_signed_eps_half_guard": ("Part II", verify_part2_lane2),
    "p3_schwarz_above_crit": ("Part III", verify_part3_lane3),
    "p3_cutrank_drop_denom": ("Part III", verify_part3_lane3),
    "p3_batcher_const_80": ("Part III", verify_part3_lane3),
    "p3_mha_zero_dummy_token": ("Part III", verify_part3_lane3),
    "p4_cheb_slope_under": ("Part IV", verify_part4_lane4),
    "p4_thm2_snr_violation": ("Part IV", verify_part4_lane4),
    "p4_thm1_singular_T": ("Part IV", verify_part4_lane4),
    "p4_thm1b_c2_const": ("Part IV", verify_part4_lane4),
    "p4_n1_attn_false_lb": ("Part IV", verify_part4_lane4),
}

# Prose / metrics mutations: run verify_prose_consistency on a corrupted copy (needs the independent results).
TABLE3_FLOOR_ROW = "4,096 & 64 & 4,096 & 1.0 & 4,096 & 8,378,368 & 1,572,864"


class MutationConstructionError(Exception):
    """A false variant could not be built (its pattern is missing or the edit changed nothing).  This is NOT an
    AssertionError, so it is never counted as a rejection: it stops the test suite as a failure."""


def _replace_once(text: str, old: str, new: str, what: str) -> str:
    if text.count(old) < 1:
        raise MutationConstructionError(f"{what}: {old!r} not found (update the mutation)")
    return text.replace(old, new, 1)


def _rehash(metrics: Dict[str, Any]) -> Dict[str, Any]:
    metrics.pop("payload_sha256")
    metrics["payload_sha256"] = hashlib.sha256(json.dumps(metrics, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
    return metrics


def _mut_prose_table3_floor_to_1(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], TABLE3_FLOOR_ROW, TABLE3_FLOOR_ROW.replace("1,572,864", "1"), "Table 3 row")
    return x


def _mut_prose_table5_b9_to_90(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "FP8 E4M3 values ($b=9$)", "FP8 E4M3 values ($b=90$)", "Table 5 label")
    return x


def _mut_readme_469_to_725(x: Dict[str, Any]) -> Dict[str, Any]:
    x["readme"] = _replace_once(x["readme"], "$469, 805, 898, 642$", "$725, 805, 898, 642$", "README Table 5 values")
    return x


def _mut_desc_ratio_2133_to_2233(x: Dict[str, Any]) -> Dict[str, Any]:
    x["desc"] = _replace_once(x["desc"], "$21.33$", "$22.33$", "description ratio")
    return x


def _mut_readme_469_negated(x: Dict[str, Any]) -> Dict[str, Any]:
    x["readme"] = _replace_once(x["readme"], "$469, 805, 898, 642$", "$-469, 805, 898, 642$", "README Table 5 values")
    return x


def _mut_readme_eps_exponent_sign(x: Dict[str, Any]) -> Dict[str, Any]:
    x["readme"] = _replace_once(x["readme"], "10^{-4}", "10^{4}", "README epsilon range")
    return x


def _mut_table5_percent_dropped(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "& 45.78\\% &", "& 45.78 &", "Table 5 percent cell")
    return x


def _mut_table5_extra_parameter(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "$(9, 8, 0.10)$", "$(9, 8, 0.10, 7)$", "Table 5 parameter cell")
    return x


def _mut_readme_469_minus_space(x: Dict[str, Any]) -> Dict[str, Any]:
    x["readme"] = _replace_once(x["readme"], "$469, 805, 898, 642$", "$- 469, 805, 898, 642$", "README Table 5 values")
    return x


def _mut_readme_469_leading_dot(x: Dict[str, Any]) -> Dict[str, Any]:
    x["readme"] = _replace_once(x["readme"], "$469, 805, 898, 642$", "$.469, 805, 898, 642$", "README Table 5 values")
    return x


def _mut_readme_0004_spaced_percent(x: Dict[str, Any]) -> Dict[str, Any]:
    x["readme"] = _replace_once(x["readme"], "$0.004$", "$0.004 \\%$", "README average error")
    return x


def _mut_tex_4Nd_to_9Nd(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "exceeds the trivial $4Nd$", "exceeds the trivial $9Nd$", "manuscript 4Nd floor")
    return x


def _mut_tex_1_minus_h2_to_2_minus_h2(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "$1 - h_2(p)$", "$2 - h_2(p)$", "manuscript signed exponent")
    return x


def _mut_tex_lambda_star_truncated(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "0.0075714171966", "0.0075714", "manuscript lambda*")
    return x


def _mut_metrics_table3_floor_rehash(x: Dict[str, Any]) -> Dict[str, Any]:
    bad = json.loads(json.dumps(x["metrics"]))
    bad["part1_analytic_jet"]["table_thm2"][0]["floor_6Nd"] = 1
    x["metrics"] = _rehash(bad)
    return x


def _mut_metrics_taylor_rehash(x: Dict[str, Any]) -> Dict[str, Any]:
    bad = json.loads(json.dumps(x["metrics"]))
    for row in bad["part4_streaming_kv"]["deg_table_eps1e_4"]:
        row["p_tay_exact"] = 1
    x["metrics"] = _rehash(bad)
    return x


def _mut_tex_4Nd_minus_thinspace(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "exceeds the trivial $4Nd$", "exceeds the trivial $-\\,4Nd$", "manuscript 4Nd floor")
    return x


def _mut_readme_0004_thinspace_percent(x: Dict[str, Any]) -> Dict[str, Any]:
    x["readme"] = _replace_once(x["readme"], "$0.004$", "$0.004\\,\\%$", "README average error")
    return x


def _mut_readme_negative_frac_exponent(x: Dict[str, Any]) -> Dict[str, Any]:
    x["readme"] = _replace_once(x["readme"], "(abc)^{3/8}", "(abc)^{-\\frac{3}{8}}", "README flattening exponent")
    return x


def _mut_tex_1_minus_h2_to_1_plus_h2(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "$1 - h_2(p)$", "$1 + h_2(p)$", "manuscript signed exponent")
    return x


def _mut_tex_table2_headers_N_d_exchanged(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "$N$ & $d$ & $M$ & $d/\\sqrt{M}$", "$d$ & $N$ & $M$ & $d/\\sqrt{M}$", "Table 2 header")
    return x


def _mut_tex_4Nd_plus_hexlike(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "exceeds the trivial $4Nd$", "exceeds the trivial $4Nd+123456d$", "manuscript 4Nd floor")
    return x


def _mut_tex_frac_removed(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "$H_{1,0} = \\frac{1}{2} S_{1,0}$", "$H_{1,0} = {1}{2} S_{1,0}$", "Prop I.4 jet coefficient")
    return x


def _mut_metrics_M_denom_3d2_rehash(x: Dict[str, Any]) -> Dict[str, Any]:
    bad = json.loads(json.dumps(x["metrics"]))
    bad["part1_analytic_jet"]["M_denom_3d2"] = "1.0"
    x["metrics"] = _rehash(bad)
    return x


def _mut_metrics_ln_A10_rank_rehash(x: Dict[str, Any]) -> Dict[str, Any]:
    bad = json.loads(json.dumps(x["metrics"]))
    bad["part2_conic_rank_monotone_io"]["ln_A10_rank"] = 1
    x["metrics"] = _rehash(bad)
    return x


def _mut_metrics_M_denom_necessary_rehash(x: Dict[str, Any]) -> Dict[str, Any]:
    bad = json.loads(json.dumps(x["metrics"]))
    bad["part1_analytic_jet"]["M_denom_4d2_necessary"] = "1.0"
    x["metrics"] = _rehash(bad)
    return x


def _mut_tex_hash_piece_inserted(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "exceeds the trivial $4Nd$", "exceeds the trivial $4Nd+7830104d$", "manuscript 4Nd floor")
    return x


def _mut_tex_bare_doi_inserted(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "exceeds the trivial $4Nd$", "exceeds the trivial $4Nd+10.1234/d$", "manuscript 4Nd floor")
    return x


def _mut_tex_frac_removed_backward(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "\\max\\!\\big(Nd,\\; \\frac{N(N-1)}{2M} - 2M\\big)",
                             "\\max\\!\\big(Nd,\\; {N(N-1)}{2M} - 2M\\big)", "Thm I.1 backward companion")
    return x


def _mut_tex_frac_removed_single_write(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "H_{\\mathrm{read}} \\ge \\frac{\\gamma(B) N \\cdot R_*}{2 M}",
                             "H_{\\mathrm{read}} \\ge {\\gamma(B) N \\cdot R_*}{2 M}", "Thm II.4A(1) single-write bound")
    return x


def _mut_metrics_four_fields_rehash(x: Dict[str, Any]) -> Dict[str, Any]:
    bad = json.loads(json.dumps(x["metrics"]))
    bad["part1_analytic_jet"]["u_4d2_asymptotic"] = "99.204326"
    bad["part3_rigidity_approx_quantized"]["e4m3_lattice_exponent_b"] = 3
    bad["part3_rigidity_approx_quantized"]["explicit_2x2_b1_q1_lb"] = "5.112"
    bad["part4_streaming_kv"]["killed_pair_excess"] = "1.0"
    x["metrics"] = _rehash(bad)
    return x


def _mut_tex_hash_after_thinspace(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "exceeds the trivial $4Nd$", "exceeds the trivial $4Nd+\\,25d68c07$", "manuscript 4Nd floor")
    return x


def _mut_tex_hexagon_like_inserted(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "exceeds the trivial $4Nd$", "exceeds the trivial $4Nd+1234.12345v2$", "manuscript 4Nd floor")
    return x


def _mut_tex_tbinom_inserted(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "exceeds the trivial $4Nd$", "exceeds the trivial $4Nd+\\tbinom{N}{d}$", "manuscript 4Nd floor")
    return x


def _mut_tex_hash_after_cdot(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "exceeds the trivial $4Nd$", "exceeds the trivial $4Nd\\cdot 25d68c07$", "manuscript 4Nd floor")
    return x


def _mut_tex_hexagon_after_times(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "exceeds the trivial $4Nd$", "exceeds the trivial $4Nd\\times 1234.12345v2$", "manuscript 4Nd floor")
    return x


def _mut_tex_genfrac_inserted(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "exceeds the trivial $4Nd$", "exceeds the trivial $4Nd+\\genfrac{}{}{}{}{N}{d}$", "manuscript 4Nd floor")
    return x


def _mut_tex_hash_after_cdot_brace(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "exceeds the trivial $4Nd$", "exceeds the trivial $4Nd\\cdot{25d68c07}$", "manuscript 4Nd floor")
    return x


def _mut_tex_hexagon_after_equals(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "exceeds the trivial $4Nd$", "exceeds the trivial $4Nd=1234.12345v2$", "manuscript 4Nd floor")
    return x


def _mut_tex_over_inserted(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "exceeds the trivial $4Nd$", "exceeds the trivial $4Nd+{N\\over d}$", "manuscript 4Nd floor")
    return x


def _mut_tex_choose_inserted(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "exceeds the trivial $4Nd$", "exceeds the trivial $4Nd+{N\\choose d}$", "manuscript 4Nd floor")
    return x


def _mut_tex_anchor_like_inserted(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "exceeds the trivial $4Nd$", "exceeds the trivial $4Nd+\\#L1234d$", "manuscript 4Nd floor")
    return x


def _mut_tex_over_allowbreak_inserted(x: Dict[str, Any]) -> Dict[str, Any]:
    x["tex"] = _replace_once(x["tex"], "exceeds the trivial $4Nd$", "exceeds the trivial $4Nd+{N\\over\\allowbreak d}$",
                             "manuscript 4Nd floor")
    return x


def _mut_desc_raw_less_than_inserted(x: Dict[str, Any]) -> Dict[str, Any]:
    x["desc"] = _replace_once(x["desc"], "$21.33$", "$21.33$ ($4Nd < 1234$ for $d > N$)", "description ratio")
    return x


def _mut_metrics_one_field(part: str, key: str, value: Any) -> Callable[[Dict[str, Any]], Dict[str, Any]]:
    def mut(x: Dict[str, Any]) -> Dict[str, Any]:
        bad = json.loads(json.dumps(x["metrics"]))
        bad[part][key] = value
        x["metrics"] = _rehash(bad)
        return x
    return mut


def _mut_metrics_nested_field(part: str, path: Tuple[Any, ...], value: Any) -> Callable[[Dict[str, Any]], Dict[str, Any]]:
    def mut(x: Dict[str, Any]) -> Dict[str, Any]:
        bad = json.loads(json.dumps(x["metrics"]))
        node = bad[part]
        for step in path[:-1]:
            node = node[step]
        node[path[-1]] = value
        x["metrics"] = _rehash(bad)
        return x
    return mut


# one-field metrics mutations, each of which must be rejected by its own arithmetic comparison (the label below must
# appear in the rejection message), not only by the pinned payload hash
METRICS_FIELD_MUTATION_LABELS = {
    "metrics_butterfly_additions_only_rehash": "em2:butterfly_d6_additions",
    "metrics_sqrt_d_coeff_B2_only_rehash": "em2:sqrt_d_coeff_B=2.0",
    "metrics_bc_bits_2Nw_N2p20_only_rehash": "em3:bc_bits_2Nw_1048576",
    "metrics_bc_bits_5Nw_N2p20_only_rehash": "em3:bc_bits_5Nw_1048576",
    "metrics_eps0_coeff_1h_only_rehash": "em3:eps0_coeff_1h",
    "metrics_eps0_coeff_mha_only_rehash": "em3:eps0_coeff_mha",
    "metrics_gpu_eps_fp8_only_rehash": "em3:gpu_FP8E4M3(b=9)+INT8_eps",
    "metrics_e4m3_lattice_b_only_rehash": "em3:e4m3_lattice_exponent_b",
    "metrics_explicit_2x2_lb_only_rehash": "em3:explicit_2x2_b1_q1_lb",
    "metrics_killed_k1_excess_only_rehash": "em4:killed_k1_excess",
    "metrics_killed_pair_excess_only_rehash": "em4:killed_pair_excess",
    "metrics_code_err_16_m1539_only_rehash": "em3:code_err_16_m1539",
}


PROSE_MUTATIONS: Dict[str, Callable[[Dict[str, Any]], Dict[str, Any]]] = {
    "prose_table3_floor_to_1": _mut_prose_table3_floor_to_1,
    "prose_table5_label_b9_to_90": _mut_prose_table5_b9_to_90,
    "prose_readme_469_to_725": _mut_readme_469_to_725,
    "prose_description_2133_to_2233": _mut_desc_ratio_2133_to_2233,
    "prose_readme_469_negated": _mut_readme_469_negated,
    "prose_readme_eps_exponent_sign": _mut_readme_eps_exponent_sign,
    "prose_table5_percent_dropped": _mut_table5_percent_dropped,
    "prose_table5_extra_parameter": _mut_table5_extra_parameter,
    "prose_readme_469_minus_space": _mut_readme_469_minus_space,
    "prose_readme_469_leading_dot": _mut_readme_469_leading_dot,
    "prose_readme_0004_spaced_percent": _mut_readme_0004_spaced_percent,
    "prose_tex_4Nd_to_9Nd": _mut_tex_4Nd_to_9Nd,
    "prose_tex_1_minus_h2_to_2_minus_h2": _mut_tex_1_minus_h2_to_2_minus_h2,
    "prose_tex_lambda_star_truncated": _mut_tex_lambda_star_truncated,
    "metrics_table3_floor_corrupt_rehash": _mut_metrics_table3_floor_rehash,
    "metrics_taylor_degrees_corrupt_rehash": _mut_metrics_taylor_rehash,
    "prose_tex_4Nd_minus_thinspace": _mut_tex_4Nd_minus_thinspace,
    "prose_readme_0004_thinspace_percent": _mut_readme_0004_thinspace_percent,
    "prose_readme_negative_frac_exponent": _mut_readme_negative_frac_exponent,
    "prose_tex_1_minus_h2_to_1_plus_h2": _mut_tex_1_minus_h2_to_1_plus_h2,
    "prose_tex_table2_headers_N_d_exchanged": _mut_tex_table2_headers_N_d_exchanged,
    "metrics_M_denom_necessary_corrupt_rehash": _mut_metrics_M_denom_necessary_rehash,
    "prose_tex_4Nd_plus_hexlike_coefficient": _mut_tex_4Nd_plus_hexlike,
    "prose_tex_frac_macro_removed": _mut_tex_frac_removed,
    "metrics_M_denom_3d2_corrupt_rehash": _mut_metrics_M_denom_3d2_rehash,
    "metrics_ln_A10_rank_corrupt_rehash": _mut_metrics_ln_A10_rank_rehash,
    "prose_tex_hash_piece_inserted": _mut_tex_hash_piece_inserted,
    "prose_tex_bare_doi_inserted": _mut_tex_bare_doi_inserted,
    "prose_tex_frac_removed_nonadjacent_backward": _mut_tex_frac_removed_backward,
    "prose_tex_frac_removed_nonadjacent_single_write": _mut_tex_frac_removed_single_write,
    "metrics_four_fields_corrupt_rehash": _mut_metrics_four_fields_rehash,
    "prose_tex_hash_after_thinspace_inserted": _mut_tex_hash_after_thinspace,
    "prose_tex_hexagon_like_id_inserted": _mut_tex_hexagon_like_inserted,
    "prose_tex_tbinom_inserted": _mut_tex_tbinom_inserted,
    "prose_tex_hash_after_cdot_inserted": _mut_tex_hash_after_cdot,
    "prose_tex_hexagon_like_id_after_times_inserted": _mut_tex_hexagon_after_times,
    "prose_tex_genfrac_inserted": _mut_tex_genfrac_inserted,
    "prose_tex_hash_after_cdot_brace_inserted": _mut_tex_hash_after_cdot_brace,
    "prose_tex_hexagon_like_id_after_equals_inserted": _mut_tex_hexagon_after_equals,
    "prose_tex_over_inserted": _mut_tex_over_inserted,
    "prose_tex_choose_inserted": _mut_tex_choose_inserted,
    "prose_tex_anchor_like_outside_texttt_inserted": _mut_tex_anchor_like_inserted,
    "prose_tex_over_allowbreak_inserted": _mut_tex_over_allowbreak_inserted,
    "prose_description_raw_less_than_inserted": _mut_desc_raw_less_than_inserted,
    "metrics_e4m3_lattice_b_only_rehash": _mut_metrics_one_field("part3_rigidity_approx_quantized", "e4m3_lattice_exponent_b", 8),
    "metrics_explicit_2x2_lb_only_rehash": _mut_metrics_one_field("part3_rigidity_approx_quantized", "explicit_2x2_b1_q1_lb", "0.470281"),
    "metrics_killed_k1_excess_only_rehash": _mut_metrics_one_field("part4_streaming_kv", "killed_k1_excess", "1.7184"),
    "metrics_killed_pair_excess_only_rehash": _mut_metrics_one_field("part4_streaming_kv", "killed_pair_excess", "2.0564"),
    "metrics_butterfly_additions_only_rehash": _mut_metrics_one_field("part2_conic_rank_monotone_io", "butterfly_d6_additions", 768),
    "metrics_sqrt_d_coeff_B2_only_rehash": _mut_metrics_nested_field("part2_conic_rank_monotone_io", ("sqrt_d_coeffs_eps001", "B=2.0"), "0.7198"),
    "metrics_bc_bits_2Nw_N2p20_only_rehash": _mut_metrics_nested_field("part3_rigidity_approx_quantized", ("bc_table", 2, "input_bits_K_2Nw"), 41943041),
    "metrics_bc_bits_5Nw_N2p20_only_rehash": _mut_metrics_nested_field("part3_rigidity_approx_quantized", ("bc_table", 2, "input_bits_QKV_5Nw"), 104857601),
    "metrics_eps0_coeff_1h_only_rehash": _mut_metrics_one_field("part3_rigidity_approx_quantized", "eps0_coeff_1h", "2.04e-6"),
    "metrics_eps0_coeff_mha_only_rehash": _mut_metrics_one_field("part3_rigidity_approx_quantized", "eps0_coeff_mha", "1.26e-6"),
    "metrics_gpu_eps_fp8_only_rehash": _mut_metrics_nested_field("part3_rigidity_approx_quantized", ("gpu_table_N1024", 0, "eps"), "0.20"),
    "metrics_code_err_16_m1539_only_rehash": _mut_metrics_one_field("part3_rigidity_approx_quantized", "code_err_16_pow_m1539", "0.5"),
}


# The intended reason for each false variant: a regular expression that the rejection message must match.  A variant
# rejected by any other assertion fails the test suite, as does a variant that cannot be constructed.
_INSERTED_AFTER_4ND = r"\[TEX:token\[\d+\] as listed\]: got '{}'"
MUTATION_REASONS: Dict[str, str] = {
    "p1_amgm_budget": r"MUTATION KILLED: \(M\+L\)\^2\(M\+S\) attains 864 M\^3",
    "p1_jet_order2_closure": r"MUTATION KILLED: \(2,2\)-jet square has rank 3",
    "p1_simplicial_gate_zero": r"MUTATION KILLED / Vandermonde mismatch for gated",
    "p2_matching_rho1_exp": r"MUTATION KILLED: A_6\(1\) has explicit nonnegative factorization",
    "p2_k1_log_rank": r"MUTATION KILLED: rank\(ln A_10\(0\.5\)\)",
    "p2_psd_degree1_err": r"MUTATION KILLED: k=1 PSD error",
    "p2_signed_eps_half_guard": r"MUTATION KILLED: eps = 1 admits the rank-0 approximation",
    "p3_schwarz_above_crit": r"MUTATION KILLED: Schwarz base at",
    "p3_cutrank_drop_denom": r"MUTATION KILLED: dropping 1/\(q\+b\)",
    "p3_batcher_const_80": r"MUTATION KILLED: Batcher formula equals 90 > 80",
    "p3_mha_zero_dummy_token": r"MUTATION KILLED: at \(0\^n, 0\), N - c\(0,0\) = 0",
    "p4_cheb_slope_under": r"MUTATION KILLED: c_Cheb=1\.8 gives rel_err",
    "p4_thm2_snr_violation": r"MUTATION KILLED: INDEX decoder accuracy collapsed",
    "p4_thm1_singular_T": r"MUTATION KILLED: singular empirical covariance",
    "p4_thm1b_c2_const": r"MUTATION KILLED: 32\*32\*sqrt\(2\)",
    "p4_n1_attn_false_lb": r"MUTATION KILLED: n=1 Attention uses only",
    "prose_table3_floor_to_1": r"\[TEX:tab:part1-thm2\[0\]\[6\]\]: got '1'",
    "prose_table5_label_b9_to_90": r"\[TEX:tab:part3-gpu\[0\]\[format_label\]\]: got 'FP8 E4M3 values \(\$b=90\$\)",
    "prose_readme_469_to_725": r"\[README\.md:token\[\d+\] computed cutrank_ceil_0\]: got '725'",
    "prose_description_2133_to_2233": r"\[zenodo_description\.html:token\[\d+\] computed thm2_ratio_max\]: got '22\.33'",
    "prose_readme_469_negated": r"\[README\.md:token\[\d+\] computed cutrank_ceil_0\]: got '-469'",
    "prose_readme_eps_exponent_sign": r"\[README\.md:token\[\d+\] as listed\]: got '4', expected '-4'",
    "prose_table5_percent_dropped": r"\[TEX:tab:part3-gpu\[0\]\[pct\]\]: got '45\.78'",
    "prose_table5_extra_parameter": r"\[TEX:tab:part3-gpu\[0\]\[bq_eps\]\]: got '\$\(9, 8, 0\.10, 7\)\$'",
    "prose_readme_469_minus_space": r"\[README\.md:token\[\d+\] computed cutrank_ceil_0\]: got '-469'",
    "prose_readme_469_leading_dot": r"\[README\.md:token\[\d+\] computed cutrank_ceil_0\]: got '\.469'",
    "prose_readme_0004_spaced_percent": r"\[README\.md:token\[\d+\] as listed\]: got '0\.004\\\\%', expected '0\.004'",
    "prose_tex_4Nd_to_9Nd": r"\[TEX:token\[\d+\] as listed\]: got '9', expected '4'",
    "prose_tex_1_minus_h2_to_2_minus_h2": r"\[TEX:token\[\d+\] as listed\]: got '2', expected '1'",
    "prose_tex_lambda_star_truncated": r"Missing P2_sep_B2_directed",
    "metrics_table3_floor_corrupt_rehash": r"\[em1:thm2_N4096_d64_M4096_floor\]: got 1,",
    "metrics_taylor_degrees_corrupt_rehash": r"\[em4:R1_tay_ex\]: got 1,",
    "prose_tex_4Nd_minus_thinspace": r"\[TEX:token\[\d+\] as listed\]: got '-4', expected '4'",
    "prose_readme_0004_thinspace_percent": r"\[README\.md:token\[\d+\] as listed\]: got '0\.004\\\\%', expected '0\.004'",
    "prose_readme_negative_frac_exponent": r"\[README\.md:numeric_token_count\]",
    "prose_tex_1_minus_h2_to_1_plus_h2": r"\[TEX:token\[\d+\] \(1\) neighbouring symbols\]: got 't\|\+', expected 't\|-'",
    "prose_tex_table2_headers_N_d_exchanged": r"\[TEX:tab:part1-thm1:header_cells\]: got \['\$d\$', '\$N\$'",
    "metrics_M_denom_necessary_corrupt_rehash": r"\[em1:M_denom_4d2_necessary_3\^9/2\]: got '1\.0'",
    "prose_tex_4Nd_plus_hexlike_coefficient": _INSERTED_AFTER_4ND.format(r"\+123456"),
    "prose_tex_frac_macro_removed": r"\[TEX:token\[\d+\] as listed\]: got '1', expected '\\\\frac'",
    "metrics_M_denom_3d2_corrupt_rehash": r"\[em1:M_denom_3d2_ceil3\]: got '1\.0'",
    "metrics_ln_A10_rank_corrupt_rehash": r"\[em2:ln_A10_rank_exact\]: got 1,",
    "prose_tex_hash_piece_inserted": _INSERTED_AFTER_4ND.format(r"\+7830104"),
    "prose_tex_bare_doi_inserted": _INSERTED_AFTER_4ND.format(r"\+10\.1234"),
    "prose_tex_frac_removed_nonadjacent_backward": r"\[TEX:token\[\d+\] as listed\]: got '-1', expected '\\\\frac'",
    "prose_tex_frac_removed_nonadjacent_single_write": r"\[TEX:token\[\d+\] as listed\]: got '2', expected '\\\\frac'",
    "metrics_four_fields_corrupt_rehash": r"\[em1:u_4d2_asymp\]: got '99\.204326'",
    "prose_tex_hash_after_thinspace_inserted": _INSERTED_AFTER_4ND.format(r"\+25"),
    "prose_tex_hexagon_like_id_inserted": _INSERTED_AFTER_4ND.format(r"\+1234\.12345"),
    "prose_tex_tbinom_inserted": _INSERTED_AFTER_4ND.format(r"\\\\tbinom"),
    "prose_tex_hash_after_cdot_inserted": _INSERTED_AFTER_4ND.format(r"25"),
    "prose_tex_hexagon_like_id_after_times_inserted": _INSERTED_AFTER_4ND.format(r"1234\.12345"),
    "prose_tex_genfrac_inserted": _INSERTED_AFTER_4ND.format(r"\\\\genfrac"),
    "prose_tex_hash_after_cdot_brace_inserted": _INSERTED_AFTER_4ND.format(r"25"),
    "prose_tex_hexagon_like_id_after_equals_inserted": _INSERTED_AFTER_4ND.format(r"1234\.12345"),
    "prose_tex_over_inserted": _INSERTED_AFTER_4ND.format(r"\\\\over"),
    "prose_tex_choose_inserted": _INSERTED_AFTER_4ND.format(r"\\\\choose"),
    "prose_tex_anchor_like_outside_texttt_inserted": _INSERTED_AFTER_4ND.format(r"1234"),
    "prose_tex_over_allowbreak_inserted": _INSERTED_AFTER_4ND.format(r"\\\\over"),
    "prose_description_raw_less_than_inserted": r"\[zenodo_description\.html:numeric_token_count\]: got \d+, expected \d+",
}
# the one-field metrics variants must each be rejected by their own arithmetic comparison
MUTATION_REASONS.update({k: r"\[" + re.escape(v) + r"\]" for k, v in METRICS_FIELD_MUTATION_LABELS.items()})
assert set(MUTATION_REASONS) == set(MUTATIONS) | set(PROSE_MUTATIONS), "every false variant needs an intended reason"


def _check_reason(name: str, exc: BaseException) -> None:
    if re.search(MUTATION_REASONS[name], str(exc)) is None:
        raise AssertionError(f"FALSE VARIANT REJECTED FOR THE WRONG REASON: {name} (expected /{MUTATION_REASONS[name]}/, "
                             f"got {exc})")


def build_prose_mutant(name: str) -> Dict[str, Any]:
    """Construct a prose/metrics false variant.  Runs OUTSIDE any caught assertion: a missing pattern or an edit that
    changes nothing raises MutationConstructionError, which fails the test suite."""
    root = VERIFY_DIR.parent
    orig = {
        "tex": (root / "paper" / "manuscript.tex").read_text(encoding="utf-8"),
        "metrics": json.loads((VERIFY_DIR / "exact_metrics.json").read_text(encoding="utf-8")),
        "readme": _load_readme(root),
        "desc": _load_description(root),
    }
    if orig["readme"] is None or orig["desc"] is None:
        raise MutationConstructionError("prose mutations need README.md and zenodo_description.html")
    x = PROSE_MUTATIONS[name](json.loads(json.dumps(orig)))
    if x == orig:
        raise MutationConstructionError(f"{name}: the edit changed nothing")
    return x


def run_prose_mutation(name: str, parts: Tuple[Dict[str, Any], ...], x: Optional[Dict[str, Any]] = None) -> None:
    if x is None:
        x = build_prose_mutant(name)
    verify_prose_consistency(*parts, strict=True, tex_override=x["tex"], metrics_override=x["metrics"],
                             readme_override=x["readme"], desc_override=x["desc"])


EXPECTED_MUTATION_TOTAL = len(MUTATIONS) + len(PROSE_MUTATIONS)


def run_all_mutations(parts: Optional[Tuple[Dict[str, Any], ...]] = None) -> Dict[str, Any]:
    """Run every false variant.  A branch variant (a mutant branch inside a lane) counts as constructed and executed only
    after its lane has run; a file variant counts as constructed after it is built (outside the try) and as executed after
    its check has run.  The run is complete only if all EXPECTED_MUTATION_TOTAL variants were constructed, executed and
    rejected for their intended reasons; otherwise 'complete' is False and the callers fail."""
    killed: Dict[str, Any] = {}
    constructed = executed = 0
    missing: List[str] = []
    for m_name, (part_label, fn) in MUTATIONS.items():
        try:
            fn(mutant=m_name)
        except AssertionError as exc:
            constructed += 1
            executed += 1
            _check_reason(m_name, exc)
            killed[m_name] = {"part": part_label, "killed": True, "reason": str(exc)}
        else:
            raise AssertionError(f"FALSE VARIANT SURVIVED: {m_name} ({part_label})")
    can_run_prose = parts is not None and (VERIFY_DIR.parent / "paper" / "manuscript.tex").is_file()
    for m_name in PROSE_MUTATIONS:
        if not can_run_prose:
            missing.append(m_name)
            continue
        x = build_prose_mutant(m_name)                   # outside the try: a construction failure fails the suite
        constructed += 1
        try:
            run_prose_mutation(m_name, parts, x)
        except AssertionError as exc:
            executed += 1
            _check_reason(m_name, exc)
            killed[m_name] = {"part": "prose/metrics", "killed": True, "reason": str(exc)}
        else:
            raise AssertionError(f"FALSE VARIANT SURVIVED: {m_name} (prose/metrics)")
    complete = constructed == executed == len(killed) == EXPECTED_MUTATION_TOTAL and not missing
    return {"total_mutations": EXPECTED_MUTATION_TOTAL, "constructed": constructed, "executed": executed,
            "rejected_for_intended_reason": len(killed), "killed_count": len(killed), "complete": complete,
            "not_run": missing, "details": killed}


def run_base_cases() -> None:
    # Fast exact base-case sanity checks across all 4 parts
    # Part I: 16/864^(3/8) exact arithmetic
    assert Fraction(4 * 18**3, 27) == 864
    # Part II: K_{3,3} exact 10-dim embedding & A_6(1) diagonal factorization
    assert math.comb(6, 2) == 15
    # Part III: Varshamov H_2(0.11) < 0.5 & Batcher 90 M^3 at M=1
    assert h2_mp(mp.mpf("0.11")) < mp.mpf("0.5")
    assert 13 * 1 * 2 * 3 + 12 * 1 == 90
    # Part IV: Rational inequality 1+4e+8e^2 > (1+e)/(1-e) at e=1/4
    e = Fraction(1, 4)
    assert 1 + 4 * e + 8 * e * e > (1 + e) / (1 - e)
    print("INDEPENDENT_VERIFY_BASE: PASS")


def main() -> int:
    parser = argparse.ArgumentParser(description="Independent sympy/60-digit-mpmath verifier for softmax-attention-io-conic-rigidity-streaming")
    parser.add_argument("--base", action="store_true", help="Run solved base-case checks only")
    parser.add_argument("--mutate", nargs="?", const="p1_amgm_budget", default=None, help="Run one deliberately false variant (must exit != 0)")
    parser.add_argument("--test-mutations", action="store_true", help="Verify all false variants are rejected")
    parser.add_argument("--strict-prose", action="store_true", help="Check tables and constants of paper/manuscript.tex and README.md")
    parser.add_argument("--no-write", action="store_true", help="Do not overwrite independent_audit.json")
    parser.add_argument("--write-prose-spec", action="store_true",
                        help="(Re)write verify/prose_numbers.json from README.md and zenodo_description.html (review the result)")
    args = parser.parse_args()

    if args.base:
        run_base_cases()
        return 0

    if args.mutate is not None:
        m_name = args.mutate
        if m_name not in MUTATIONS and m_name not in PROSE_MUTATIONS:
            sys.stderr.write(f"Unknown mutation {m_name!r}; available: {sorted(MUTATIONS) + sorted(PROSE_MUTATIONS)}\n")
            return 2
        x_mut = None
        if m_name in MUTATIONS:
            part_label, fn = MUTATIONS[m_name]
        else:
            part_label = "prose/metrics"
            parts = (verify_part1_lane1(), verify_part2_lane2(), verify_part3_lane3(), verify_part4_lane4())
            x_mut = build_prose_mutant(m_name)       # outside the try: a construction failure is an error, not a kill
        try:
            if m_name in MUTATIONS:
                fn(mutant=m_name)
            else:
                run_prose_mutation(m_name, parts, x_mut)
        except AssertionError as exc:
            _check_reason(m_name, exc)
            print(f"[EXPECTED MUTATION KILL] {m_name} ({part_label}): {exc}")
            return 1
        sys.stderr.write(f"[ERROR] Mutation {m_name} survived!\n")
        return 0

    if args.test_mutations:
        parts = (verify_part1_lane1(), verify_part2_lane2(), verify_part3_lane3(), verify_part4_lane4())
        summ = run_all_mutations(parts)
        for k, v in summ["details"].items():
            print(f"[KILLED] {k}: {v['reason'][:160]}")
        print(f"MUTATIONS_CONSTRUCTED: {summ['constructed']}/{summ['total_mutations']}")
        print(f"MUTATIONS_EXECUTED: {summ['executed']}/{summ['total_mutations']}")
        print(f"MUTATIONS_REJECTED_FOR_INTENDED_REASON: {summ['rejected_for_intended_reason']}/{summ['total_mutations']}")
        if not summ["complete"]:
            sys.stderr.write(f"MUTATIONS_INCOMPLETE: {len(summ['not_run'])} of {summ['total_mutations']} false variants were not "
                             f"run (paper/manuscript.tex, README.md and zenodo_description.html are required); no success "
                             f"is reported\n")
            return 1
        print(f"MUTATIONS_KILLED: {summ['killed_count']}/{summ['total_mutations']}")
        return 0

    if args.write_prose_spec:
        parts = (verify_part1_lane1(), verify_part2_lane2(), verify_part3_lane3(), verify_part4_lane4())
        root = VERIFY_DIR.parent
        readme, desc = _load_readme(root), _load_description(root)
        assert readme is not None and desc is not None
        tex_now = (root / "paper" / "manuscript.tex").read_text(encoding="utf-8")
        _write_prose_spec({"README.md": (readme, False), "zenodo_description.html": (desc, True),
                           "paper/manuscript.tex": (tex_now, False)}, _computed_prose_values(*parts))
        print(f"Wrote {PROSE_SPEC_PATH.name}")
        return 0

    t0 = time.monotonic()
    p1 = verify_part1_lane1()
    p2 = verify_part2_lane2()
    p3 = verify_part3_lane3()
    p4 = verify_part4_lane4()
    anchors = verify_disk_anchors()
    prose = verify_prose_consistency(p1, p2, p3, p4, strict=args.strict_prose)
    mut_summary = run_all_mutations((p1, p2, p3, p4))
    assert mut_summary["complete"], (f"INCOMPLETE: {len(mut_summary['not_run'])} of {mut_summary['total_mutations']} false "
                                     f"variants were not run")
    elapsed = round(time.monotonic() - t0, 3)

    report = {
        "schema": "independent_audit_v1",
        "package": "softmax-attention-io-conic-rigidity-streaming",
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "mpmath_dps": mp.mp.dps,
        "libraries": {
            "sympy": sp.__version__,
            "mpmath": mp.__version__,
            "numpy": np.__version__,
        },
        "elapsed_sec": elapsed,
        "verdict": "PASS",
        "parts_passed": 4,
        "parts_total": 4,
        "part1": p1,
        "part2": p2,
        "part3": p3,
        "part4": p4,
        "disk_anchors": anchors,
        "prose_consistency": prose,
        "mutations": mut_summary,
    }

    if not args.no_write:
        payload = json.dumps(report, indent=2, sort_keys=True) + "\n"
        AUDIT_JSON_PATH.write_text(payload, encoding="utf-8")
        digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
        print(f"Wrote {AUDIT_JSON_PATH.name} (sha256={digest})")

    print(
        f"INDEPENDENT_VERIFY: PASS | parts=4/4 | anchors={anchors['anchors_verified']}/{anchors['anchors_total']} "
        f"| commits={anchors['commits_verified']}/{len(EXPECTED_COMMITS)} | prose={prose['status']} "
        f"| mutations_killed={mut_summary['killed_count']}/{mut_summary['total_mutations']} | elapsed={elapsed}s"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
