#!/usr/bin/env python3
"""
Exact pure-rational (stdlib fractions.Fraction ONLY, ZERO floats, ZERO CAS)
certification of:
  1. Exact 14D Secant-Jacobian KKT local strict maximality around all 8
     unimodular copies p*(eta_3, eta_4, eta_5) of the 5D HKZ maximizer
     attaining Delta(p*) = 328125/32768, simultaneously covering BOTH
     mu_{5,3} = -1/2 (canonical) and mu_{5,3} = +1/2 (mirrored) patches AND
     100% of (mu_{5,1}, mu_{5,2}) in [-1/2, 1/2]^2.
  2. Self-contained exact 9D Secant-Jacobian KKT local optimality of the 4D
     prefix B_4*(eta_3, eta_4) attaining Delta(B_4*) = 4375/1024 (no external
     dependency on Li's global 4D theorem inside the local absorption boxes).
  3. Exact 13D-to-14D Landing Lemma (3-way d_5 elimination):
       - d_5 < d_5* - eps_d5_lo impossible via exact convex combination
         (1/3)*g_{L3} + (2/3)*g_{L4} >= 0, which cancels linear dmu_{5,4};
       - d_5 in [d_5* - eps_d5_lo, d_5* + eps_d5_hi] certified by (1);
       - d_5 > d_5* + eps_d5_hi certified by Delta(B_4) <= 4375/1024 and
         N_5_hi / (d_5* + eps_d5_hi) < 43/32.
  4. Exact 9D Full-mu_5 Absorption Theorem: certifies four explicit 9D boxes
     B_9^abs(eta_3, eta_4) around B_4*(eta_3, eta_4) (radius 1/48 on d_2,d_3,d_4;
     1/4 on mu_{2,1},mu_{3,1},mu_{4,1}; 1/16 on mu_{3,2},mu_{4,2},mu_{4,3})
     such that EVERY 5D HKZ basis with B_4 in B_9^abs satisfies
     Delta(B_5) <= 328125/32768 for ALL mu_5 in [-1/2,1/2]^3 x [-1/2,0] and
     ALL d_5 > 0, with equality iff B_5 = p*(eta_3, eta_4, +-1).
  5. Even wider certified 13D Landing Boxes (Wide-D with d-radius 1/24,
     Wide-C with d-radius 1/32 and mu_{5,3}-radius 1/4, and Isotropic 1/20).

Soundness guarantees:
  - Python standard library ONLY (fractions.Fraction; ZERO floats anywhere).
  - Built-in AST self-audit rejecting any float literal, float() call, or
    floating-point / CAS module import.
  - Programmatic symbolic multivariate polynomial verification (over Q) of BOTH
    the 16-variable 5D Secant-Jacobian KKT identity and the 12-variable 4D
    Secant-Jacobian KKT identity across ALL 8 sign combinations
    (eta_3, eta_4, s_{53}) in {-1, +1}^3, PLUS programmatic proof that every
    multiplier polynomial is strictly multilinear (degree <= 1 in every variable),
    making corner minimization 100% exact with zero interval wrapping.
  - Explicit Level-1 infeasibility certificates for all 24 non-canonical sign
    corners of (eta_3, eta_4, mu_{5,1}, mu_{5,2}, mu_{5,3}).
  - 6-case negative tamper self-test suite verifying that every proof gate
    fails on corrupted inputs.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
from itertools import product
import json
from pathlib import Path
import platform
import sys
import time

Q = Fraction
Q0 = Q(0)
Q1 = Q(1)
Q2 = Q(2)
Q_HALF = Q(1, 2)
Q_NEG_HALF = Q(-1, 2)
Q_NEG_THIRD = Q(-1, 3)

D4_STAR = Q(4375, 1024)
T5_STAR = Q(328125, 32768)
RATIO5_STAR = Q(43, 32)  # N_5^* / d_5^* = (43/60) / (8/15) = 43/32

R_STAR = (Q1, Q(4, 5), Q(4, 5), Q(3, 5), Q(8, 15))
N_STAR = (Q1, Q(21, 20), Q(5, 4), Q(5, 4), Q(5, 4))


def verify_zero_floats_in_source() -> None:
    """AST self-audit confirming zero float literals, float() calls, or float/CAS imports."""
    src_path = Path(__file__).resolve()
    tree = ast.parse(src_path.read_text(encoding="utf-8"), filename=str(src_path))
    forbidden_modules = {"sympy", "numpy", "scipy", "math", "cmath", "mpmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"float() call at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden_modules:
                    raise AssertionError(f"Forbidden import '{alias.name}' at line {node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in forbidden_modules:
                raise AssertionError(f"Forbidden import from '{node.module}' at line {node.lineno}")


def fmt_dec(val: Fraction, digits: int = 8) -> str:
    """Exact fixed-point decimal string (truncating toward zero) using integer arithmetic only."""
    sign = "-" if val < Q0 else ""
    v = -val if val < Q0 else val
    scale = 10 ** digits
    scaled = (v.numerator * scale) // v.denominator
    whole, frac = divmod(scaled, scale)
    return f"{sign}{whole}.{frac:0{digits}d}"


def fmt_ns_sec(ns: int) -> str:
    """Format elapsed integer nanoseconds as seconds with 3 decimals."""
    ms = ns // 1_000_000
    s, rem = divmod(ms, 1000)
    return f"{s}.{rem:03d}s"


# ---------------------------------------------------------------------------
# Pure-Fraction multivariate polynomial arithmetic (for exact identity proofs)
# ---------------------------------------------------------------------------
class Poly:
    """Exact sparse multivariate polynomial over Q with fixed variable count."""

    __slots__ = ("nvars", "terms")

    def __init__(self, nvars: int, terms: dict[tuple[int, ...], Fraction] | None = None):
        self.nvars = nvars
        self.terms: dict[tuple[int, ...], Fraction] = {}
        if terms:
            for m, c in terms.items():
                if c != Q0:
                    self.terms[m] = c

    @staticmethod
    def const(nvars: int, c: Fraction) -> "Poly":
        if c == Q0:
            return Poly(nvars)
        return Poly(nvars, {(0,) * nvars: c})

    @staticmethod
    def var(nvars: int, idx: int, c: Fraction = Q1) -> "Poly":
        if c == Q0:
            return Poly(nvars)
        e = [0] * nvars
        e[idx] = 1
        return Poly(nvars, {tuple(e): c})

    def __neg__(self) -> "Poly":
        return Poly(self.nvars, {m: -c for m, c in self.terms.items()})

    def __add__(self, other: "Poly | Fraction | int") -> "Poly":
        if isinstance(other, (int, Fraction)):
            other = Poly.const(self.nvars, Q(other))
        assert self.nvars == other.nvars
        out = dict(self.terms)
        for m, c in other.terms.items():
            v = out.get(m, Q0) + c
            if v == Q0:
                out.pop(m, None)
            else:
                out[m] = v
        return Poly(self.nvars, out)

    def __radd__(self, other: "Fraction | int") -> "Poly":
        return self.__add__(other)

    def __sub__(self, other: "Poly | Fraction | int") -> "Poly":
        if isinstance(other, (int, Fraction)):
            other = Poly.const(self.nvars, Q(other))
        return self.__add__(-other)

    def __rsub__(self, other: "Fraction | int") -> "Poly":
        return Poly.const(self.nvars, Q(other)).__sub__(self)

    def __mul__(self, other: "Poly | Fraction | int") -> "Poly":
        if isinstance(other, (int, Fraction)):
            c = Q(other)
            if c == Q0:
                return Poly(self.nvars)
            return Poly(self.nvars, {m: c * v for m, v in self.terms.items()})
        assert self.nvars == other.nvars
        out: dict[tuple[int, ...], Fraction] = {}
        for m1, c1 in self.terms.items():
            for m2, c2 in other.terms.items():
                m = tuple(a + b for a, b in zip(m1, m2))
                v = out.get(m, Q0) + c1 * c2
                if v == Q0:
                    out.pop(m, None)
                else:
                    out[m] = v
        return Poly(self.nvars, out)

    def __rmul__(self, other: "Fraction | int") -> "Poly":
        return self.__mul__(other)

    def is_zero(self) -> bool:
        return len(self.terms) == 0

    def max_var_degrees(self) -> tuple[int, ...]:
        degs = [0] * self.nvars
        for m in self.terms:
            for i, e in enumerate(m):
                if e > degs[i]:
                    degs[i] = e
        return tuple(degs)

    def is_multilinear(self) -> bool:
        return all(d <= 1 for d in self.max_var_degrees())


# ---------------------------------------------------------------------------
# Elementary rational bounds for psi(t) = log(1 + t) / t
# ---------------------------------------------------------------------------
def psi_interval(d_lo_rel: Fraction, d_hi_rel: Fraction) -> tuple[Fraction, Fraction]:
    """
    Exact rational enclosure [psi_lo, psi_hi] for psi(t) = log(1+t)/t
    over t in [d_lo_rel, d_hi_rel] (requires -1 < d_lo_rel <= 0 <= d_hi_rel).

    Elementary analytic inequalities (zero approximation):
      - psi(t) = int_0^1 ds/(1 + s*t) is strictly decreasing on (-1, inf).
      - For t >= 0: log(1+t) >= 2t/(2+t)  =>  psi(t) >= 2/(2+t).
      - For -1 < t <= 0: -log(1+t) <= (-t)(2+t)/(2(1+t)) => psi(t) <= (2+t)/(2(1+t)).
    """
    assert Q(-1) < d_lo_rel <= Q0 <= d_hi_rel, f"Invalid relative interval [{d_lo_rel}, {d_hi_rel}]"
    lo = Q2 / (Q2 + d_hi_rel)
    hi = (Q2 + d_lo_rel) / (Q2 * (Q1 + d_lo_rel))
    assert Q0 < lo <= Q1 <= hi
    return (lo, hi)


def sq_hi(a: Fraction, b: Fraction) -> Fraction:
    """Exact max_{x in [a, b]} x^2."""
    assert a <= b
    a2 = a * a
    b2 = b * b
    return a2 if a2 >= b2 else b2


# ---------------------------------------------------------------------------
# PART 1: Symbolic Verification of Exact 5D and 4D Secant-Jacobian Identities
# ---------------------------------------------------------------------------
def verify_5d_symbolic_identity(
    e3: int,
    e4: int,
    s53: int,
    *,
    lam0_pert: Fraction = Q0,
    mu54_shift: Fraction = Q0,
) -> None:
    """
    Programmatically verify the EXACT 16-variable polynomial identity over Q:
      Obj_upper_5D + sum_{a=0}^4 lam_a * g_a + sum_{k=0}^6 gam_k * x_k == 0
    in indeterminates:
      0..3 : dd2, dd3, dd4, dd5
      4..10: x21, x31, x32, x41, x42, x43, x53  (inward box displacements >= 0)
      11   : dm54                              (mu_{5,4} - (-1/3))
      12..15: p2, p3, p4, p5                   (psi(dd_i / d_i^*))
    Also verifies that every lam_a and every factor gam_k / d_{j(k)} is strictly
    multilinear (degree <= 1 in EVERY variable), guaranteeing that corner
    evaluation gives the EXACT global minimum over any hyper-rectangle!
    """
    assert e3 in (-1, 1) and e4 in (-1, 1) and s53 in (-1, 1)
    nv = 16
    dd2, dd3, dd4, dd5 = (Poly.var(nv, i) for i in range(4))
    x21, x31, x32, x41, x42, x43, x53 = (Poly.var(nv, i) for i in range(4, 11))
    dm54 = Poly.var(nv, 11)
    p2, p3, p4, p5 = (Poly.var(nv, i) for i in range(12, 16))

    d1 = Poly.const(nv, Q1)
    d2 = Q(4, 5) + dd2
    d3 = Q(4, 5) + dd3
    d4 = Q(3, 5) + dd4
    d5 = Q(8, 15) + dd5

    m21 = Q_NEG_HALF + x21
    m31 = Q(e3) * (Q_HALF - x31)
    m32 = Q_NEG_HALF + x32
    m41 = Q(e4) * (Q_HALF - x41)
    m42 = Q_NEG_HALF + x42
    m43 = Q_NEG_HALF + x43
    m53 = Q(s53) * (Q_HALF - x53)
    m54 = (Q_NEG_THIRD + mu54_shift) + dm54

    # Objective upper bound (with mu_{5,1}^2 <= 1/4 and mu_{5,2}^2 <= 1/4 already applied):
    #   sum_{i=2}^5 ( (N_i - N_i^*) / N_i^* - p_i * dd_i / d_i^* )
    N2 = d2 + m21 * m21
    N3 = d3 + m31 * m31 + d2 * (m32 * m32)
    N4 = d4 + m41 * m41 + d2 * (m42 * m42) + d3 * (m43 * m43)
    N5_cap = d5 + Q(1, 4) + Q(1, 4) * d2 + d3 * (m53 * m53) + d4 * (m54 * m54)

    obj_ub = (
        (N2 - N_STAR[1]) * (Q1 / N_STAR[1]) - p2 * dd2 * (Q1 / R_STAR[1])
        + (N3 - N_STAR[2]) * (Q1 / N_STAR[2]) - p3 * dd3 * (Q1 / R_STAR[2])
        + (N4 - N_STAR[3]) * (Q1 / N_STAR[3]) - p4 * dd4 * (Q1 / R_STAR[3])
        + (N5_cap - N_STAR[4]) * (Q1 / N_STAR[4]) - p5 * dd5 * (Q1 / R_STAR[4])
    )

    # Exact 5 SVP polynomials g_a = Q_{k_a}(z^{(a)}) - d_{k_a}
    s3 = (e3 + 1) // 2
    s4 = (e4 + 1) // 2
    s53p = (1 - s53) // 2

    # g0: L1_(1-s3, 1, 1, 0, 0)
    c0_1 = Q(1 - s3) + m21 + m31
    c0_2 = Q1 + m32
    g0 = c0_1 * c0_1 + d2 * (c0_2 * c0_2) + d3 - d1

    # g1: L1_(1-s4, 1, 0, 1, 0)
    c1_1 = Q(1 - s4) + m21 + m41
    c1_2 = Q1 + m42
    c1_3 = m43
    g1 = c1_1 * c1_1 + d2 * (c1_2 * c1_2) + d3 * (c1_3 * c1_3) + d4 - d1

    # g2: L2_(1, 1, 1, 0)
    c2_2 = Q1 + m32 + m42
    c2_3 = Q1 + m43
    g2 = d2 * (c2_2 * c2_2) + d3 * (c2_3 * c2_3) + d4 - d2

    # g3: L3_(s53p, 1, 1)  [L3_(1,1,1) for s53=-1; L3_(0,1,1) for s53=+1]
    c3_3 = Q(s53p) + m43 + m53
    c3_4 = Q1 + m54
    g3 = d3 * (c3_3 * c3_3) + d4 * (c3_4 * c3_4) + d5 - d3

    # g4: L4_(0, 1)
    g4 = d4 * (m54 * m54) + d5 - d4

    # Closed-form multipliers
    lam3 = Q(15, 16) * (Q(2, 3) - dm54) * p5
    lam4 = Q(15, 16) * (Q(4, 3) + dm54) * p5 - Q(4, 5)
    lam0 = Q(5, 4) * p3 - Q(5, 12) * p4 + (Q(5, 12) - Q(5, 4) * dm54) * p5 - Q(4, 5) + lam0_pert
    lam1 = p2 - Q(1, 4) * p3 + Q(17, 12) * p4 + (Q(7, 12) + Q(5, 4) * dm54) * p5 - Q(248, 105)
    lam2 = -p2 + Q(1, 4) * p3 + Q(1, 4) * p4 + Q(1, 4) * p5 + Q(16, 21)

    # Reduced (d_j-factored) box multipliers gamma_k / d_{j(k)}
    g_m21 = Q(20, 21) * (Q1 - x21) - (x21 - Q(e3) * x31) * lam0 - (x21 - Q(e4) * x41) * lam1
    g_m31 = Q(4, 5) * (Q1 - x31) + Q(e3) * (x21 - Q(e3) * x31) * lam0
    g_m32 = Q(4, 5) * (Q1 - x32) - (Q1 + x32) * lam0 - (x32 + x42) * lam2
    g_m41 = Q(4, 5) * (Q1 - x41) + Q(e4) * (x21 - Q(e4) * x41) * lam1
    g_m42 = Q(4, 5) * (Q1 - x42) - (Q1 + x42) * lam1 - (x32 + x42) * lam2
    g_m43 = Q(4, 5) * (Q1 - x43) + (Q1 - x43) * lam1 - (Q1 + x43) * lam2 - (x43 - Q(s53) * x53) * lam3
    g_m53 = Q(4, 5) * (Q1 - x53) + Q(s53) * (x43 - Q(s53) * x53) * lam3

    # Verify strict multilinearity (degree <= 1 in EVERY variable) of all 12 factors!
    all_factors = {
        "lam0": lam0, "lam1": lam1, "lam2": lam2, "lam3": lam3, "lam4": lam4,
        "m21": g_m21, "m31": g_m31, "m32": g_m32, "m41": g_m41, "m42": g_m42,
        "m43": g_m43, "m53": g_m53,
    }
    for name, poly in all_factors.items():
        if not poly.is_multilinear():
            raise ValueError(f"5D multiplier {name} is NOT multilinear: degs={poly.max_var_degrees()}")

    # Verify exact polynomial identity == 0!
    residual = (
        obj_ub
        + lam0 * g0 + lam1 * g1 + lam2 * g2 + lam3 * g3 + lam4 * g4
        + g_m21 * x21 + g_m31 * x31 + (d2 * g_m32) * x32
        + g_m41 * x41 + (d2 * g_m42) * x42 + (d3 * g_m43) * x43 + (d3 * g_m53) * x53
    )
    if not residual.is_zero():
        raise ValueError(
            f"5D symbolic KKT identity FAILED for (e3={e3}, e4={e4}, s53={s53}): "
            f"{len(residual.terms)} nonzero residual terms"
        )


def verify_4d_symbolic_identity(e3: int, e4: int, w_l301: Fraction = Q(3, 10)) -> None:
    """
    Programmatically verify the EXACT 12-variable 4D Secant-Jacobian KKT identity over Q:
      Obj_upper_4D + l0*g0 + l1*g1 + l2*g2 + w*g_L3_01 + sum_{k=0}^5 gam_k * x_k == 0
    in indeterminates:
      0..2 : dd2, dd3, dd4
      3..8 : x21, x31, x32, x41, x42, x43
      9..11: p2, p3, p4
    Also verifies strict multilinearity of every multiplier factor.
    """
    assert e3 in (-1, 1) and e4 in (-1, 1) and w_l301 > Q0
    nv = 12
    dd2, dd3, dd4 = (Poly.var(nv, i) for i in range(3))
    x21, x31, x32, x41, x42, x43 = (Poly.var(nv, i) for i in range(3, 9))
    p2, p3, p4 = (Poly.var(nv, i) for i in range(9, 12))

    d1 = Poly.const(nv, Q1)
    d2 = Q(4, 5) + dd2
    d3 = Q(4, 5) + dd3
    d4 = Q(3, 5) + dd4

    m21 = Q_NEG_HALF + x21
    m31 = Q(e3) * (Q_HALF - x31)
    m32 = Q_NEG_HALF + x32
    m41 = Q(e4) * (Q_HALF - x41)
    m42 = Q_NEG_HALF + x42
    m43 = Q_NEG_HALF + x43

    N2 = d2 + m21 * m21
    N3 = d3 + m31 * m31 + d2 * (m32 * m32)
    N4 = d4 + m41 * m41 + d2 * (m42 * m42) + d3 * (m43 * m43)

    obj_ub_4d = (
        (N2 - N_STAR[1]) * (Q1 / N_STAR[1]) - p2 * dd2 * (Q1 / R_STAR[1])
        + (N3 - N_STAR[2]) * (Q1 / N_STAR[2]) - p3 * dd3 * (Q1 / R_STAR[2])
        + (N4 - N_STAR[3]) * (Q1 / N_STAR[3]) - p4 * dd4 * (Q1 / R_STAR[3])
    )

    s3 = (e3 + 1) // 2
    s4 = (e4 + 1) // 2
    c0_1 = Q(1 - s3) + m21 + m31
    c0_2 = Q1 + m32
    g0 = c0_1 * c0_1 + d2 * (c0_2 * c0_2) + d3 - d1

    c1_1 = Q(1 - s4) + m21 + m41
    c1_2 = Q1 + m42
    g1 = c1_1 * c1_1 + d2 * (c1_2 * c1_2) + d3 * (m43 * m43) + d4 - d1

    c2_2 = Q1 + m32 + m42
    c2_3 = Q1 + m43
    g2 = d2 * (c2_2 * c2_2) + d3 * (c2_3 * c2_3) + d4 - d2

    # Extra active 4D constraint g_L3_01 = Q_3(0, 1) - d_3 = d_3 * m43^2 + d_4 - d_3 >= 0
    g_l301 = d3 * (m43 * m43) + d4 - d3

    l0 = Q(5, 4) * p3 - Q(5, 12) * p4 - Q(4, 5) + w_l301
    l1 = p2 - Q(1, 4) * p3 + Q(17, 12) * p4 - Q(164, 105) - w_l301
    l2 = -p2 + Q(1, 4) * p3 + Q(1, 4) * p4 + Q(16, 21)

    g_m21 = Q(20, 21) * (Q1 - x21) - (x21 - Q(e3) * x31) * l0 - (x21 - Q(e4) * x41) * l1
    g_m31 = Q(4, 5) * (Q1 - x31) + Q(e3) * (x21 - Q(e3) * x31) * l0
    g_m32 = Q(4, 5) * (Q1 - x32) - (Q1 + x32) * l0 - (x32 + x42) * l2
    g_m41 = Q(4, 5) * (Q1 - x41) + Q(e4) * (x21 - Q(e4) * x41) * l1
    g_m42 = Q(4, 5) * (Q1 - x42) - (Q1 + x42) * l1 - (x32 + x42) * l2
    g_m43 = Q(4, 5) * (Q1 - x43) + (Q1 - x43) * (l1 + w_l301) - (Q1 + x43) * l2

    all_factors = {
        "l0": l0, "l1": l1, "l2": l2,
        "m21": g_m21, "m31": g_m31, "m32": g_m32, "m41": g_m41, "m42": g_m42, "m43": g_m43,
    }
    for name, poly in all_factors.items():
        if not poly.is_multilinear():
            raise ValueError(f"4D multiplier {name} is NOT multilinear: degs={poly.max_var_degrees()}")

    residual = (
        obj_ub_4d
        + l0 * g0 + l1 * g1 + l2 * g2 + w_l301 * g_l301
        + g_m21 * x21 + g_m31 * x31 + (d2 * g_m32) * x32
        + g_m41 * x41 + (d2 * g_m42) * x42 + (d3 * g_m43) * x43
    )
    if not residual.is_zero():
        raise ValueError(
            f"4D symbolic KKT identity FAILED for (e3={e3}, e4={e4}): "
            f"{len(residual.terms)} nonzero residual terms"
        )


# ---------------------------------------------------------------------------
# PART 2: Exact Multilinear Corner Minimization (14D and 9D Local Optimality)
# ---------------------------------------------------------------------------
def eval_14d_min_multipliers(
    eps_d: tuple[tuple[Fraction, Fraction], ...],
    eps_mu7: tuple[Fraction, ...],
    eps_m54: tuple[Fraction, Fraction],
) -> dict[str, Fraction]:
    """
    Exact global minimum of all 12 multilinear multiplier factors over the
    hyper-rectangle across ALL 8 sign combinations (e3, e4, s53) in {-1, +1}^3.

    Preconditions:
      - eps_d = ((lo2,hi2), (lo3,hi3), (lo4,hi4), (lo5,hi5)) with r_i* - lo_i > 0.
      - eps_mu7 = (x21, x31, x32, x41, x42, x43, x53) with 0 <= x_k <= 1/2.
      - eps_m54 = (lo54, hi54) with -1/2 <= -1/3 - lo54 <= -1/3 + hi54 <= 0.
    """
    assert len(eps_d) == 4 and len(eps_mu7) == 7
    for idx in range(4):
        lo_i, hi_i = eps_d[idx]
        assert lo_i >= Q0 and hi_i >= Q0 and R_STAR[idx + 1] - lo_i > Q0
    for xk in eps_mu7:
        assert Q0 <= xk <= Q_HALF
    assert eps_m54[0] >= Q0 and eps_m54[1] >= Q0
    assert Q_NEG_THIRD - eps_m54[0] >= Q_NEG_HALF and Q_NEG_THIRD + eps_m54[1] <= Q0

    p2_v = psi_interval(-eps_d[0][0] / R_STAR[1], eps_d[0][1] / R_STAR[1])
    p3_v = psi_interval(-eps_d[1][0] / R_STAR[2], eps_d[1][1] / R_STAR[2])
    p4_v = psi_interval(-eps_d[2][0] / R_STAR[3], eps_d[2][1] / R_STAR[3])
    p5_v = psi_interval(-eps_d[3][0] / R_STAR[4], eps_d[3][1] / R_STAR[4])
    dm_v = (-eps_m54[0], eps_m54[1])
    xs = tuple((Q0, e) for e in eps_mu7)

    def f_lam3(p5: Fraction, dm: Fraction) -> Fraction:
        return Q(15, 16) * (Q(2, 3) - dm) * p5

    def f_lam4(p5: Fraction, dm: Fraction) -> Fraction:
        return Q(15, 16) * (Q(4, 3) + dm) * p5 - Q(4, 5)

    def f_lam0(p3: Fraction, p4: Fraction, p5: Fraction, dm: Fraction) -> Fraction:
        return Q(5, 4) * p3 - Q(5, 12) * p4 + (Q(5, 12) - Q(5, 4) * dm) * p5 - Q(4, 5)

    def f_lam1(p2: Fraction, p3: Fraction, p4: Fraction, p5: Fraction, dm: Fraction) -> Fraction:
        return p2 - Q(1, 4) * p3 + Q(17, 12) * p4 + (Q(7, 12) + Q(5, 4) * dm) * p5 - Q(248, 105)

    def f_lam2(p2: Fraction, p3: Fraction, p4: Fraction, p5: Fraction) -> Fraction:
        return -p2 + Q(1, 4) * p3 + Q(1, 4) * p4 + Q(1, 4) * p5 + Q(16, 21)

    mins: dict[str, Fraction] = {}
    mins["lam3"] = min(f_lam3(p5, dm) for p5 in p5_v for dm in dm_v)
    mins["lam4"] = min(f_lam4(p5, dm) for p5 in p5_v for dm in dm_v)
    mins["lam0"] = min(
        f_lam0(p3, p4, p5, dm) for p3 in p3_v for p4 in p4_v for p5 in p5_v for dm in dm_v
    )
    mins["lam1"] = min(
        f_lam1(p2, p3, p4, p5, dm)
        for p2 in p2_v for p3 in p3_v for p4 in p4_v for p5 in p5_v for dm in dm_v
    )
    mins["lam2"] = min(
        f_lam2(p2, p3, p4, p5) for p2 in p2_v for p3 in p3_v for p4 in p4_v for p5 in p5_v
    )

    mins["m21"] = min(
        Q(20, 21) * (Q1 - x21)
        - (x21 - Q(e3) * x31) * f_lam0(p3, p4, p5, dm)
        - (x21 - Q(e4) * x41) * f_lam1(p2, p3, p4, p5, dm)
        for e3 in (-1, 1) for e4 in (-1, 1)
        for p2 in p2_v for p3 in p3_v for p4 in p4_v for p5 in p5_v for dm in dm_v
        for x21 in xs[0] for x31 in xs[1] for x41 in xs[3]
    )
    mins["m31"] = min(
        Q(4, 5) * (Q1 - x31) + Q(e3) * (x21 - Q(e3) * x31) * f_lam0(p3, p4, p5, dm)
        for e3 in (-1, 1)
        for p3 in p3_v for p4 in p4_v for p5 in p5_v for dm in dm_v
        for x21 in xs[0] for x31 in xs[1]
    )
    mins["m41"] = min(
        Q(4, 5) * (Q1 - x41) + Q(e4) * (x21 - Q(e4) * x41) * f_lam1(p2, p3, p4, p5, dm)
        for e4 in (-1, 1)
        for p2 in p2_v for p3 in p3_v for p4 in p4_v for p5 in p5_v for dm in dm_v
        for x21 in xs[0] for x41 in xs[3]
    )
    mins["m32"] = min(
        Q(4, 5) * (Q1 - x32)
        - (Q1 + x32) * f_lam0(p3, p4, p5, dm)
        - (x32 + x42) * f_lam2(p2, p3, p4, p5)
        for p2 in p2_v for p3 in p3_v for p4 in p4_v for p5 in p5_v for dm in dm_v
        for x32 in xs[2] for x42 in xs[4]
    )
    mins["m42"] = min(
        Q(4, 5) * (Q1 - x42)
        - (Q1 + x42) * f_lam1(p2, p3, p4, p5, dm)
        - (x32 + x42) * f_lam2(p2, p3, p4, p5)
        for p2 in p2_v for p3 in p3_v for p4 in p4_v for p5 in p5_v for dm in dm_v
        for x32 in xs[2] for x42 in xs[4]
    )
    mins["m43"] = min(
        Q(4, 5) * (Q1 - x43)
        + (Q1 - x43) * f_lam1(p2, p3, p4, p5, dm)
        - (Q1 + x43) * f_lam2(p2, p3, p4, p5)
        - (x43 - Q(s53) * x53) * f_lam3(p5, dm)
        for s53 in (-1, 1)
        for p2 in p2_v for p3 in p3_v for p4 in p4_v for p5 in p5_v for dm in dm_v
        for x43 in xs[5] for x53 in xs[6]
    )
    mins["m53"] = min(
        Q(4, 5) * (Q1 - x53) + Q(s53) * (x43 - Q(s53) * x53) * f_lam3(p5, dm)
        for s53 in (-1, 1)
        for p5 in p5_v for dm in dm_v
        for x43 in xs[5] for x53 in xs[6]
    )
    return mins


def eval_4d_min_multipliers(
    eps_d3: tuple[tuple[Fraction, Fraction], ...],
    eps_mu6: tuple[Fraction, ...],
    w_l301: Fraction = Q(3, 10),
) -> dict[str, Fraction]:
    """
    Self-contained pure 9D local optimality check for Delta(B_4) <= 4375/1024
    across all 4 copies (e3, e4) in {-1, +1}^2.
    """
    assert len(eps_d3) == 3 and len(eps_mu6) == 6 and w_l301 > Q0
    p2_v = psi_interval(-eps_d3[0][0] / R_STAR[1], eps_d3[0][1] / R_STAR[1])
    p3_v = psi_interval(-eps_d3[1][0] / R_STAR[2], eps_d3[1][1] / R_STAR[2])
    p4_v = psi_interval(-eps_d3[2][0] / R_STAR[3], eps_d3[2][1] / R_STAR[3])
    xs = tuple((Q0, e) for e in eps_mu6)

    def l0(p3: Fraction, p4: Fraction) -> Fraction:
        return Q(5, 4) * p3 - Q(5, 12) * p4 - Q(4, 5) + w_l301

    def l1(p2: Fraction, p3: Fraction, p4: Fraction) -> Fraction:
        return p2 - Q(1, 4) * p3 + Q(17, 12) * p4 - Q(164, 105) - w_l301

    def l2(p2: Fraction, p3: Fraction, p4: Fraction) -> Fraction:
        return -p2 + Q(1, 4) * p3 + Q(1, 4) * p4 + Q(16, 21)

    mins: dict[str, Fraction] = {}
    mins["l0"] = min(l0(p3, p4) for p3 in p3_v for p4 in p4_v)
    mins["l1"] = min(l1(p2, p3, p4) for p2 in p2_v for p3 in p3_v for p4 in p4_v)
    mins["l2"] = min(l2(p2, p3, p4) for p2 in p2_v for p3 in p3_v for p4 in p4_v)
    mins["w_L3_01"] = w_l301
    mins["m21"] = min(
        Q(20, 21) * (Q1 - x21) - (x21 - Q(e3) * x31) * l0(p3, p4) - (x21 - Q(e4) * x41) * l1(p2, p3, p4)
        for e3 in (-1, 1) for e4 in (-1, 1)
        for p2 in p2_v for p3 in p3_v for p4 in p4_v
        for x21 in xs[0] for x31 in xs[1] for x41 in xs[3]
    )
    mins["m31"] = min(
        Q(4, 5) * (Q1 - x31) + Q(e3) * (x21 - Q(e3) * x31) * l0(p3, p4)
        for e3 in (-1, 1)
        for p3 in p3_v for p4 in p4_v
        for x21 in xs[0] for x31 in xs[1]
    )
    mins["m41"] = min(
        Q(4, 5) * (Q1 - x41) + Q(e4) * (x21 - Q(e4) * x41) * l1(p2, p3, p4)
        for e4 in (-1, 1)
        for p2 in p2_v for p3 in p3_v for p4 in p4_v
        for x21 in xs[0] for x41 in xs[3]
    )
    mins["m32"] = min(
        Q(4, 5) * (Q1 - x32) - (Q1 + x32) * l0(p3, p4) - (x32 + x42) * l2(p2, p3, p4)
        for p2 in p2_v for p3 in p3_v for p4 in p4_v
        for x32 in xs[2] for x42 in xs[4]
    )
    mins["m42"] = min(
        Q(4, 5) * (Q1 - x42) - (Q1 + x42) * l1(p2, p3, p4) - (x32 + x42) * l2(p2, p3, p4)
        for p2 in p2_v for p3 in p3_v for p4 in p4_v
        for x32 in xs[2] for x42 in xs[4]
    )
    mins["m43"] = min(
        Q(4, 5) * (Q1 - x43) + (Q1 - x43) * (l1(p2, p3, p4) + w_l301) - (Q1 + x43) * l2(p2, p3, p4)
        for p2 in p2_v for p3 in p3_v for p4 in p4_v
        for x43 in xs[5]
    )
    return mins


# ---------------------------------------------------------------------------
# PART 3: Exact 13D-to-14D Landing Check & 2D (mu_{5,3}, mu_{5,4}) Complement
# ---------------------------------------------------------------------------
def verify_13d_landing(
    name: str,
    eps_d3: tuple[tuple[Fraction, Fraction], ...],
    eps_mu7: tuple[Fraction, ...],
    eps_m54: tuple[Fraction, Fraction],
    eps_d5_lo: Fraction,
    eps_d5_hi: Fraction,
) -> dict:
    """
    Certify the 3-way 13D-to-14D Landing Lemma on the 13D box B_{13}:
      Gate A: Self-contained 4D local optimality Delta(B_4) <= 4375/1024 on B_9.
      Gate B: 14D Secant-Jacobian KKT strict maximality on B_{13} x [d5*-lo, d5*+hi].
      Gate C: d_5 < d_5* - eps_d5_lo impossible via exact convex combination
              (1/3)*L3_(s53',1,1) + (2/3)*L4_(0,1)
              = (1/3)*d_3*(1 - c_3^2) + d_4*(4/9 - (dm_{5,4})^2) >= d_5* - eps_d5_lo.
      Gate D: d_5 > d_5* + eps_d5_hi yields Delta(B_5) < 328125/32768 via
              Delta(B_4) <= 4375/1024 and N_5_hi / (d_5* + eps_d5_hi) < 43/32.
    """
    w4 = eval_4d_min_multipliers(eps_d3, eps_mu7[:6])
    min4 = min(w4.values())
    if min4 <= Q0:
        bk = min(w4, key=lambda k: w4[k])
        raise ValueError(f"[{name}] Gate A (4D local optimality) FAILED: min={bk}={min4}")

    w14 = eval_14d_min_multipliers(eps_d3 + ((eps_d5_lo, eps_d5_hi),), eps_mu7, eps_m54)
    min14 = min(w14.values())
    if min14 <= Q0:
        bk = min(w14, key=lambda k: w14[k])
        raise ValueError(f"[{name}] Gate B (14D local optimality) FAILED: min={bk}={min14}")

    # Gate C: lower d_5 cutoff via (1/3)*L3 + (2/3)*L4
    d3_lo = R_STAR[2] - eps_d3[1][0]
    d4_lo = R_STAR[3] - eps_d3[2][0]
    c3_max = eps_mu7[5] + eps_mu7[6]  # upper bound on |x43 +- x53|
    dm_max = eps_m54[0] if eps_m54[0] >= eps_m54[1] else eps_m54[1]
    assert Q(4, 9) - dm_max * dm_max > Q0 and Q1 - c3_max * c3_max > Q0
    d5_lb_convex = Q(1, 3) * d3_lo * (Q1 - c3_max * c3_max) + d4_lo * (Q(4, 9) - dm_max * dm_max)
    d5_lo_cut = R_STAR[4] - eps_d5_lo
    gap_d5_lo = d5_lb_convex - d5_lo_cut
    if gap_d5_lo < Q0:
        raise ValueError(f"[{name}] Gate C (d_5 lower cutoff) FAILED: d5_lb={d5_lb_convex} < {d5_lo_cut}")

    # Gate D: upper d_5 cutoff via Delta(B_4) <= 4375/1024
    d2_hi = R_STAR[1] + eps_d3[0][1]
    d3_hi = R_STAR[2] + eps_d3[1][1]
    d4_hi = R_STAR[3] + eps_d3[2][1]
    # mu_{5,4} in [-1/3 - lo54, -1/3 + hi54] subset [-1/2, 0] => mu_{5,4}^2 <= (1/3 + lo54)^2
    m54_sq_hi = (Q(1, 3) + eps_m54[0]) ** 2
    N5_hi = Q(1, 4) + Q(1, 4) * d2_hi + Q(1, 4) * d3_hi + m54_sq_hi * d4_hi
    d5_hi_cut = R_STAR[4] + eps_d5_hi
    ratio_hi = N5_hi / d5_hi_cut
    gap_d5_hi = RATIO5_STAR - ratio_hi
    if gap_d5_hi <= Q0:
        raise ValueError(f"[{name}] Gate D (d_5 upper cutoff) FAILED: ratio={ratio_hi} >= {RATIO5_STAR}")

    return {
        "name": name,
        "min4": min4,
        "min14": min14,
        "bottleneck_14": min(w14, key=lambda k: w14[k]),
        "d5_lb_convex": d5_lb_convex,
        "d5_lo_cut": d5_lo_cut,
        "gap_d5_lo": gap_d5_lo,
        "ratio_hi": ratio_hi,
        "gap_d5_hi": gap_d5_hi,
    }


def certify_2d_mu53_mu54_complement(
    d2_hi: Fraction,
    d3_lo: Fraction,
    d3_hi: Fraction,
    d4_lo: Fraction,
    d4_hi: Fraction,
    a_lo: Fraction,
    e53: Fraction,
    e54_lo: Fraction,
    e54_hi: Fraction,
    ratio_target: Fraction = RATIO5_STAR,
    max_depth: int = 16,
) -> tuple[int, int]:
    """
    Pure-Fraction 2D bisection proving that for EVERY
      (mu_{5,3}, mu_{5,4}) in ([-1/2, 1/2] x [-1/2, 0]) \ Patch,
    where Patch = ([-1/2, -1/2 + e53] U [1/2 - e53, 1/2]) x [-1/3 - e54_lo, -1/3 + e54_hi],
    and EVERY B_4 with d_2 <= d2_hi, d_3 in [d3_lo, d3_hi], d_4 in [d4_lo, d4_hi],
    mu_{4,3} in [-1/2, -a_lo]:
      N_5(B_4, mu_5) / d_5 < ratio_target (= 43/32).

    Uses exact unwrapped monotonicity in d_3 and d_4: for each valid lower bound
    L_j <= d_5, proving N_5 - ratio_target * L_j < 0 simultaneously implies
    L_j > 0 (since N_5 > 0 and ratio_target > 0) and N_5 / d_5 <= N_5 / L_j < ratio_target.
    """
    T = ratio_target
    assert T > Q0 and Q0 < a_lo <= Q_HALF
    rects: list[tuple[Fraction, Fraction, Fraction, Fraction]] = []
    if Q_NEG_HALF + e53 < Q_HALF - e53:
        rects.append((Q_NEG_HALF + e53, Q_HALF - e53, Q_NEG_HALF, Q0))
    for s_lo, s_hi in ((Q_NEG_HALF, Q_NEG_HALF + e53), (Q_HALF - e53, Q_HALF)):
        if Q_NEG_HALF < Q_NEG_THIRD - e54_lo:
            rects.append((s_lo, s_hi, Q_NEG_HALF, Q_NEG_THIRD - e54_lo))
        if Q_NEG_THIRD + e54_hi < Q0:
            rects.append((s_lo, s_hi, Q_NEG_THIRD + e54_hi, Q0))

    stack = [(r, 0) for r in rects]
    checked = 0
    max_d_seen = 0
    base12 = Q(1, 4) + Q(1, 4) * d2_hi

    while stack:
        (s_lo, s_hi, t_lo, t_hi), depth = stack.pop()
        checked += 1
        if depth > max_d_seen:
            max_d_seen = depth
        s2_hi = sq_hi(s_lo, s_hi)
        t2_hi = sq_hi(t_lo, t_hi)
        c4_1_sq = sq_hi(Q1 + t_lo, Q1 + t_hi)

        # Cut 1: L4_(0, 1): d_5 >= d_4*(1 - t^2)
        c_d4_l4 = (Q1 + T) * t2_hi - T
        d4_use = d4_lo if c_d4_l4 < Q0 else d4_hi
        if base12 + d3_hi * s2_hi + d4_use * c_d4_l4 < Q0:
            continue

        # Cut 2: L3_(1, 1, 1): d_5 >= d_3*(1 - (1 + m43 + m53)^2) - d_4*(1 + m54)^2
        c3_111_sq = sq_hi(Q_HALF + s_lo, Q1 - a_lo + s_hi)
        c_d3_111 = s2_hi - T * (Q1 - c3_111_sq)
        d3_use = d3_lo if c_d3_111 < Q0 else d3_hi
        if base12 + d3_use * c_d3_111 + d4_hi * (t2_hi + T * c4_1_sq) < Q0:
            continue

        # Cut 3: L3_(0, 1, 1): d_5 >= d_3*(1 - (m43 + m53)^2) - d_4*(1 + m54)^2
        c3_011_sq = sq_hi(Q_NEG_HALF + s_lo, -a_lo + s_hi)
        c_d3_011 = s2_hi - T * (Q1 - c3_011_sq)
        d3_use = d3_lo if c_d3_011 < Q0 else d3_hi
        if base12 + d3_use * c_d3_011 + d4_hi * (t2_hi + T * c4_1_sq) < Q0:
            continue

        # Cut 4: L3_(0, 0, 1): d_5 >= d_3*(1 - m53^2) - d_4*m54^2
        c_d3_001 = (Q1 + T) * s2_hi - T
        d3_use = d3_lo if c_d3_001 < Q0 else d3_hi
        if base12 + d3_use * c_d3_001 + d4_hi * (Q1 + T) * t2_hi < Q0:
            continue

        # Cut 5: 3D KZ bound d_5 >= (2/3)*d_3
        c_d3_kz = s2_hi - Q(2, 3) * T
        d3_use = d3_lo if c_d3_kz < Q0 else d3_hi
        if base12 + d3_use * c_d3_kz + d4_hi * t2_hi < Q0:
            continue

        if depth >= max_depth:
            raise ValueError(
                f"2D complement NOT certified on [{s_lo},{s_hi}] x [{t_lo},{t_hi}] at depth {depth}"
            )
        if (s_hi - s_lo) >= (t_hi - t_lo):
            mid = (s_lo + s_hi) * Q_HALF
            stack.append(((s_lo, mid, t_lo, t_hi), depth + 1))
            stack.append(((mid, s_hi, t_lo, t_hi), depth + 1))
        else:
            mid = (t_lo + t_hi) * Q_HALF
            stack.append(((s_lo, s_hi, t_lo, mid), depth + 1))
            stack.append(((s_lo, s_hi, mid, t_hi), depth + 1))

    return checked, max_d_seen


# ---------------------------------------------------------------------------
# PART 4: Strict Uniqueness — All 24 Non-Canonical Sign Corners Infeasible
# ---------------------------------------------------------------------------
def verify_all_32_sign_corners() -> tuple[int, int]:
    """
    For each of the 4 copies (e3, e4) in {-1, +1}^2 and all 8 choices of
    (mu_{5,1}, mu_{5,2}, mu_{5,3}) in {-1/2, +1/2}^3 at (d*, mu_4*, mu_{5,4}=-1/3):
      - Exactly 8 corners (with mu_{5,2} = mu_{5,3} = -1/2) are the 8 unimodular
        copies p*(e3, e4, e5), attaining Delta = 328125/32768.
      - Every one of the remaining 24 corners is explicitly proved HKZ-infeasible
        by an explicit Level-1 integer vector z in {-2,-1,0,1,2}^5 with Q_1(z) = 4/5 < 1.
    """
    n_canonical = 0
    n_ruled_out = 0
    for e3, e4 in product((-1, 1), repeat=2):
        s3 = (e3 + 1) // 2
        s4 = (e4 + 1) // 2
        for e5, s52, s53 in product((-1, 1), repeat=3):
            s5 = (e5 + 1) // 2
            mu = [
                [Q1, Q0, Q0, Q0, Q0],
                [Q_NEG_HALF, Q1, Q0, Q0, Q0],
                [Q(e3, 2), Q_NEG_HALF, Q1, Q0, Q0],
                [Q(e4, 2), Q_NEG_HALF, Q_NEG_HALF, Q1, Q0],
                [Q(e5, 2), Q(s52, 2), Q(s53, 2), Q_NEG_THIRD, Q1],
            ]
            # Exact Delta at this corner is always 328125/32768
            delta = Q1
            for i in range(1, 5):
                ni = R_STAR[i] + sum((mu[i][j] ** 2) * R_STAR[j] for j in range(i))
                delta *= ni / R_STAR[i]
            assert delta == T5_STAR

            if s52 == -1 and s53 == -1:
                n_canonical += 1
                continue

            # Construct explicit sheared Level-1 refutation vector with Q_1(z) = 4/5 < 1!
            # Canonical (e3=e4=-1) refutations:
            #   (m52=-1/2, m53=+1/2): z_tail = (0, -1, 0, 1)  -> c2=0, c3=0, c4=-1/3, c5=1
            #   (m52=+1/2, m53=-1/2): z_tail = (0, -1, 0, -1) -> c2=0, c3=0, c4=1/3, c5=-1
            #   (m52=+1/2, m53=+1/2): z_tail = (0, 0, -1, -1) -> c2=0, c3=0, c4=-2/3? Wait check!
            if s52 == -1 and s53 == 1:
                z2, z3, z4, z5 = 0, -1, 0, 1
            elif s52 == 1 and s53 == -1:
                z2, z3, z4, z5 = 0, -1, 0, -1
            else:  # s52 == 1 and s53 == 1
                z2, z3, z4, z5 = 0, 0, -1, -1
            # Choose z1 to make c1 == 0! (sum_{i=2}^5 z_i * mu_{i,1} is always an integer!)
            tail_sum = Q(z2) * mu[1][0] + Q(z3) * mu[2][0] + Q(z4) * mu[3][0] + Q(z5) * mu[4][0]
            assert tail_sum.denominator == 1, f"Non-integer c1 tail: {tail_sum}"
            z1 = -tail_sum.numerator
            z = (z1, z2, z3, z4, z5)
            q1 = Q0
            for m in range(5):
                cm = Q(z[m]) + sum(Q(z[i]) * mu[i][m] for i in range(m + 1, 5))
                q1 += R_STAR[m] * cm * cm
            assert q1 == Q(4, 5) and q1 < Q1, f"Refutation failed on {(e3,e4,e5,s52,s53)}: q1={q1}"
            n_ruled_out += 1

    assert n_canonical == 8 and n_ruled_out == 24
    return n_canonical, n_ruled_out


# ---------------------------------------------------------------------------
# PART 5: Negative Tamper Self-Test Suite (6/6 MUST REJECT)
# ---------------------------------------------------------------------------
def run_negative_tamper_tests() -> None:
    print("\n=== NEGATIVE TAMPER SELF-TEST SUITE (6/6 MUST REJECT) ===", flush=True)

    # Tamper 1: Too-wide isotropic 13D radius 1/16 must fail 14D gate
    rej = False
    try:
        e = Q(1, 16)
        verify_13d_landing("tamper_iso_16", ((e, e),) * 3, (e,) * 7, (e, e), Q(1, 12), Q(1, 8))
    except ValueError as exc:
        rej = True
        print(f"  [PASS] Tamper 1 (isotropic 1/16 too wide) REJECTED: {exc}")
    assert rej, "Tamper 1 failed to reject!"

    # Tamper 2: Perturbed multiplier formula in symbolic identity must fail
    rej = False
    try:
        verify_5d_symbolic_identity(-1, -1, -1, lam0_pert=Q(1, 1000))
    except ValueError as exc:
        rej = True
        print(f"  [PASS] Tamper 2 (corrupted lam0 formula) REJECTED: {exc}")
    assert rej, "Tamper 2 failed to reject!"

    # Tamper 3: Too-tight d_5 lower cutoff (1/64) must fail Gate C
    rej = False
    try:
        ed = ((Q(1, 32), Q(1, 32)),) * 3
        em = (Q(1, 4), Q(1, 4), Q(1, 16), Q(1, 4), Q(1, 16), Q(1, 8), Q(1, 8))
        verify_13d_landing("tamper_d5_lo", ed, em, (Q(1, 16), Q(1, 16)), Q(1, 64), Q(1, 16))
    except ValueError as exc:
        rej = True
        print(f"  [PASS] Tamper 3 (d_5 lower cutoff 1/64 too tight) REJECTED: {exc}")
    assert rej, "Tamper 3 failed to reject!"

    # Tamper 4: Too-tight d_5 upper cutoff (1/64) must fail Gate D
    rej = False
    try:
        ed = ((Q(1, 32), Q(1, 32)),) * 3
        em = (Q(1, 4), Q(1, 4), Q(1, 16), Q(1, 4), Q(1, 16), Q(1, 8), Q(1, 8))
        verify_13d_landing("tamper_d5_hi", ed, em, (Q(1, 16), Q(1, 16)), Q(1, 12), Q(1, 64))
    except ValueError as exc:
        rej = True
        print(f"  [PASS] Tamper 4 (d_5 upper cutoff 1/64 too tight) REJECTED: {exc}")
    assert rej, "Tamper 4 failed to reject!"

    # Tamper 5: Lowered target ratio 43/32 - 1/100 in 2D complement must fail
    rej = False
    try:
        certify_2d_mu53_mu54_complement(
            R_STAR[1] + Q(1, 48), R_STAR[2] - Q(1, 48), R_STAR[2] + Q(1, 48),
            R_STAR[3] - Q(1, 48), R_STAR[3] + Q(1, 48), Q_HALF - Q(1, 16),
            Q(1, 4), Q(1, 12), Q(1, 12),
            ratio_target=RATIO5_STAR - Q(1, 100), max_depth=12,
        )
    except ValueError as exc:
        rej = True
        print(f"  [PASS] Tamper 5 (tightened ratio 43/32 - 1/100) REJECTED: {exc}")
    assert rej, "Tamper 5 failed to reject!"

    # Tamper 6: Perturbed interior mu_{5,4}^* = -1/3 + 1/100 must fail symbolic identity
    rej = False
    try:
        verify_5d_symbolic_identity(-1, -1, -1, mu54_shift=Q(1, 100))
    except ValueError as exc:
        rej = True
        print(f"  [PASS] Tamper 6 (perturbed mu_54* = -1/3 + 1/100) REJECTED: {exc}")
    assert rej, "Tamper 6 failed to reject!"

    print("=== ALL NEGATIVE TAMPER CHECKS PASSED (6/6) ===", flush=True)


def q_pair(q: Fraction) -> list[int]:
    return [q.numerator, q.denominator]


def main() -> None:
    t0 = time.monotonic_ns()
    verify_zero_floats_in_source()

    script_path = Path(__file__).resolve()
    script_sha = hashlib.sha256(script_path.read_bytes()).hexdigest()

    print("=" * 78)
    print("EXACT PURE-FRACTION WIDE LOCAL-OPTIMALITY & 9D/13D ABSORPTION CERTIFIER")
    print("=" * 78)
    print(f"  Script:    {script_path.name} (sha256: {script_sha})")
    print(f"  Python:    {sys.version.split()[0]} ({platform.machine()}, {platform.system()})")
    print("  AST Audit: PASS (stdlib fractions.Fraction ONLY; 0 floats, 0 CAS)")

    # 1. Symbolic polynomial identities across all 8 (e3, e4, s53) combinations
    print("\n=== STEP 1: SYMBOLIC POLYNOMIAL IDENTITY & MULTILINEARITY PROOF ===")
    for e3, e4 in product((-1, 1), repeat=2):
        verify_4d_symbolic_identity(e3, e4, Q(3, 10))
        for s53 in (-1, 1):
            verify_5d_symbolic_identity(e3, e4, s53)
    print("  4D 12-var Secant-Jacobian KKT identity + multilinearity (4/4 copies): PASS")
    print("  5D 16-var Secant-Jacobian KKT identity + multilinearity (8/8 patches): PASS")

    # 2. Strict equality uniqueness across all 32 sign corners
    print("\n=== STEP 2: EXACT STRICT-EQUALITY UNIQUENESS (32 SIGN CORNERS) ===")
    n_can, n_out = verify_all_32_sign_corners()
    print(f"  Canonical unimodular copies attaining Delta=328125/32768: {n_can}/8 PASS")
    print(f"  Non-canonical sign corners explicitly refuted (Q_1=4/5<1): {n_out}/24 PASS")

    # 3. Certify Box 1: 9D Full-mu_5 Absorption Box B_9^abs (absorbs ALL mu_5 and ALL d_5!)
    print("\n=== STEP 3: CERTIFIED 9D FULL-mu_5 ABSORPTION BOX B_9^abs (4 COPIES) ===")
    ed_9d = ((Q(1, 48), Q(1, 48)),) * 3
    em_9d_6 = (Q(1, 4), Q(1, 4), Q(1, 16), Q(1, 4), Q(1, 16), Q(1, 16))
    e53_9d = Q(1, 4)
    e54_9d = (Q(1, 12), Q(1, 12))
    d5_9d = (Q(1, 16), Q(1, 16))
    res_9d_patch = verify_13d_landing("B9_abs_patch", ed_9d, em_9d_6 + (e53_9d,), e54_9d, d5_9d[0], d5_9d[1])
    comp_boxes, comp_maxd = certify_2d_mu53_mu54_complement(
        R_STAR[1] + Q(1, 48),
        R_STAR[2] - Q(1, 48), R_STAR[2] + Q(1, 48),
        R_STAR[3] - Q(1, 48), R_STAR[3] + Q(1, 48),
        Q_HALF - Q(1, 16),
        e53_9d, e54_9d[0], e54_9d[1],
    )
    print(f"  Radii (9D): d2,d3,d4 = +-1/48 | m21,m31,m41 = 1/4 | m32,m42,m43 = 1/16")
    print(f"  Covers:     ALL mu_5 in [-1/2,1/2]^3 x [-1/2,0] AND ALL d_5 > 0!")
    print(f"  Patch gate: min4D = +{fmt_dec(res_9d_patch['min4'], 6)}, "
          f"min14D = +{fmt_dec(res_9d_patch['min14'], 6)} ({res_9d_patch['bottleneck_14']}), "
          f"gap_d5_lo = +{fmt_dec(res_9d_patch['gap_d5_lo'], 6)}, "
          f"gap_d5_hi = +{fmt_dec(res_9d_patch['gap_d5_hi'], 6)}")
    print(f"  2D Complement: CERTIFIED in {comp_boxes} exact Fraction 2D boxes (max_depth={comp_maxd}) -> PASS")

    # 4. Certify Box 2 (Wide-D), Box 3 (Wide-C), and Box 0 (Isotropic 1/20) 13D Landing Boxes
    print("\n=== STEP 4: CERTIFIED WIDE 13D LANDING BOXES (ALL 8 COPIES + MIRRORED m53) ===")
    boxes_13d_spec = [
        (
            "B13_WideD",
            ((Q(1, 24), Q(1, 24)),) * 3,
            (Q(1, 4), Q(1, 4), Q(1, 16), Q(1, 4), Q(1, 16), Q(1, 8), Q(1, 8)),
            (Q(1, 16), Q(1, 16)),
            Q(1, 16), Q(1, 16),
        ),
        (
            "B13_WideC",
            ((Q(1, 32), Q(1, 32)),) * 3,
            (Q(1, 4), Q(1, 4), Q(1, 16), Q(1, 4), Q(1, 16), Q(1, 8), Q(1, 4)),
            (Q(1, 16), Q(1, 16)),
            Q(1, 12), Q(1, 20),
        ),
        (
            "B13_Isotropic_1_20",
            ((Q(1, 20), Q(1, 20)),) * 3,
            (Q(1, 20),) * 7,
            (Q(1, 20), Q(1, 20)),
            Q(1, 12), Q(1, 8),
        ),
    ]
    res_13d = {}
    for bname, ed, em, em54, d5l, d5h in boxes_13d_spec:
        r = verify_13d_landing(bname, ed, em, em54, d5l, d5h)
        res_13d[bname] = (ed, em, em54, d5l, d5h, r)
        print(
            f"  {bname:18s}: min4D=+{fmt_dec(r['min4'],6)} | min14D=+{fmt_dec(r['min14'],6)} "
            f"({r['bottleneck_14']}) | gap_lo=+{fmt_dec(r['gap_d5_lo'],6)} | "
            f"gap_hi=+{fmt_dec(r['gap_d5_hi'],6)} -> PASS"
        )

    # 5. Export exact rational JSON certificate (zero floats!)
    cert_data = {
        "schema_version": 1,
        "target_T5": q_pair(T5_STAR),
        "D4_star": q_pair(D4_STAR),
        "ratio5_star": q_pair(RATIO5_STAR),
        "r_star": [q_pair(x) for x in R_STAR],
        "B9_full_mu5_absorption": {
            "description": "For each (eta_3, eta_4) in {-1,+1}^2, EVERY 5D HKZ basis with B_4 in B9_abs satisfies Delta(B_5) <= 328125/32768 for ALL mu_5 in [-1/2,1/2]^3 x [-1/2,0] and ALL d_5 > 0.",
            "d2_interval": [q_pair(R_STAR[1] - Q(1, 48)), q_pair(R_STAR[1] + Q(1, 48))],
            "d3_interval": [q_pair(R_STAR[2] - Q(1, 48)), q_pair(R_STAR[2] + Q(1, 48))],
            "d4_interval": [q_pair(R_STAR[3] - Q(1, 48)), q_pair(R_STAR[3] + Q(1, 48))],
            "inward_mu_radii_9d": {
                "m21": q_pair(Q(1, 4)),
                "m31": q_pair(Q(1, 4)),
                "m32": q_pair(Q(1, 16)),
                "m41": q_pair(Q(1, 4)),
                "m42": q_pair(Q(1, 16)),
                "m43": q_pair(Q(1, 16)),
            },
            "patch_e53": q_pair(e53_9d),
            "patch_e54": [q_pair(e54_9d[0]), q_pair(e54_9d[1])],
            "patch_d5_cutoffs": [q_pair(R_STAR[4] - d5_9d[0]), q_pair(R_STAR[4] + d5_9d[1])],
            "complement_2d_boxes": comp_boxes,
            "complement_2d_max_depth": comp_maxd,
        },
        "B13_landing_boxes": {
            bname: {
                "d2_interval": [q_pair(R_STAR[1] - ed[0][0]), q_pair(R_STAR[1] + ed[0][1])],
                "d3_interval": [q_pair(R_STAR[2] - ed[1][0]), q_pair(R_STAR[2] + ed[1][1])],
                "d4_interval": [q_pair(R_STAR[3] - ed[2][0]), q_pair(R_STAR[3] + ed[2][1])],
                "inward_mu_radii": {
                    "m21": q_pair(em[0]),
                    "m31": q_pair(em[1]),
                    "m32": q_pair(em[2]),
                    "m41": q_pair(em[3]),
                    "m42": q_pair(em[4]),
                    "m43": q_pair(em[5]),
                    "m51": "FULL_[-1/2,1/2]",
                    "m52": "FULL_[-1/2,1/2]",
                    "m53_both_ends": q_pair(em[6]),
                },
                "m54_interval": [q_pair(Q_NEG_THIRD - em54[0]), q_pair(Q_NEG_THIRD + em54[1])],
                "d5_cutoffs": [q_pair(R_STAR[4] - d5l), q_pair(R_STAR[4] + d5h)],
            }
            for bname, (ed, em, em54, d5l, d5h, _) in res_13d.items()
        },
        "curated_z5_eq_1_vectors": {
            "note": "By the z_5 >= 2 Dominance Lemma, only z_5 = 1 can ever improve d_5^lb over KZ max(d_2/2, 2*d_3/3, 3*d_4/4).",
            "L4": [[0, 1], [1, 1]],
            "L3": [[1, 1, 1], [0, 1, 1], [0, 0, 1], [1, 0, 1], [-1, 0, 1]],
            "L2": [
                [1, 1, 0, 1], [-1, 0, 1, 1], [-1, -1, 0, 1], [1, 0, 1, 1],
                [0, -1, 0, 1], [0, 0, 0, 1], [0, 0, 1, 1], [0, 1, 0, 1],
                [0, 1, 1, 1], [-1, 0, 0, 1], [-1, 1, 1, 1], [1, 0, 0, 1],
                [1, 1, 1, 1], [2, 1, 1, 1],
            ],
            "L1": [
                [1, 1, 1, 1, 1], [1, 0, 1, 0, 1], [0, 1, 1, 1, 1], [0, 0, 1, 0, 1],
                [0, 1, 0, 0, 1], [1, 1, 0, 0, 1], [1, 0, 0, 1, 1], [0, 0, 0, 1, 1],
                [-1, -1, 0, 0, 1], [-1, 0, -1, 0, 1], [-1, 1, 1, 1, 1], [0, -1, 0, 0, 1],
                [1, 0, -1, 0, 1], [2, 1, 1, 1, 1], [-2, -1, 0, 1, 1], [-1, -1, 0, 1, 1],
                [0, -1, 1, 1, 1], [0, 0, -1, 0, 1], [1, 0, 1, 1, 1], [2, 0, 1, 1, 1],
            ],
        },
    }
    cert_path = script_path.parent / "certified_boxes.json"
    cert_path.write_text(json.dumps(cert_data, indent=2) + "\n", encoding="utf-8")
    print(f"\n  Wrote exact rational JSON certificate: {cert_path.name}")

    # 6. Negative tamper suite
    run_negative_tamper_tests()

    elapsed = time.monotonic_ns() - t0
    print("\n" + "=" * 78)
    print(
        f"VERDICT: ALL SYMBOLIC IDENTITIES (12/12), ALL 32 SIGN CORNERS, "
        f"9D FULL-mu_5 ABSORPTION BOX, 3 WIDE 13D LANDING BOXES & 6/6 TAMPERS PASSED "
        f"(elapsed: {fmt_ns_sec(elapsed)})"
    )
    print("=" * 78)


if __name__ == "__main__":
    main()
