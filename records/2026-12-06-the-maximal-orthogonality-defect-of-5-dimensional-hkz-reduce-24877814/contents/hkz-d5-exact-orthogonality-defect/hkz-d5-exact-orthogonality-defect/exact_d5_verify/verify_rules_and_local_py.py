#!/usr/bin/env python3
"""
Clean-Room Pure-Python Exact Verifier for D_5 = 328125/32768
=============================================================
Zero floats, zero CAS (no sympy/numpy/scipy/mpmath/decimal).
Pure Python 3 stdlib: fractions.Fraction, math.isqrt, ast, hashlib, json, struct.

Independently verifies from first principles:
  0. AST zero-float self-audit of this file.
  1. Lower-bound witness (theory/witness_d5_exact.json) and all 8 unimodular copies
     via exact Fincke-Pohst / norm-bound HKZ enumeration (zero Novikova assumption).
  2. Stage 0 analytic unbounded tails (d2 >= 2, d2 < 2 <= d3, d2,d3 < 2 <= d4).
  3. Exact symbolic multivariate polynomial identities (4D 12-var, 5D 16-var),
     strict multilinearity, 32 sign-corner uniqueness, Gates A/B/C/D for all
     certified local boxes (B9_abs, B13_WideD, B13_WideC, B13_Isotropic_1_20),
     and the exact 2D complement cover for B9_abs.
  4. Algebraic soundness checks for lag (8-copy KKT stationarity + Baumann form),
     PR, conv, mono, psi9+, psi13.
  5. Full manifest + root_tree.bin structural audit and deterministic stratified
     pure-Fraction replay of cert_d5_exact/ covering 100% of all loc9 + loc13
     leaves and >= 2,500 leaves spanning every active opcode and every shard.
  6. 6 independent negative tamper tests (all must hard-fail).
"""

import ast
from fractions import Fraction
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import struct
import sys
import time


# =============================================================================
# 0. AST ZERO-FLOAT SELF-AUDIT
# =============================================================================

ALLOWED_IMPORTS = {
    "ast", "fractions", "hashlib", "itertools", "json", "math",
    "os", "pathlib", "struct", "sys", "time",
}
FORBIDDEN_CALLS = {
    "float", "complex", "round",
}
FORBIDDEN_MATH_ATTRS = {
    "sqrt", "log", "log2", "log10", "exp", "sin", "cos", "tan",
    "pow", "floor", "ceil", "fabs", "fsum", "hypot", "ldexp", "frexp",
}


def ast_zero_float_self_audit(filepath: Path) -> None:
    src = filepath.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(filepath))
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                assert top in ALLOWED_IMPORTS, f"Forbidden import: {alias.name}"
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            assert mod in ALLOWED_IMPORTS, f"Forbidden import-from: {node.module}"
        elif isinstance(node, ast.Constant):
            assert not isinstance(node.value, (float, complex)), (
                f"Float/complex literal forbidden at line {node.lineno}: {node.value!r}"
            )
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                assert node.func.id not in FORBIDDEN_CALLS, (
                    f"Forbidden call {node.func.id}() at line {node.lineno}"
                )
            elif isinstance(node.func, ast.Attribute):
                if isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                    assert node.func.attr not in FORBIDDEN_MATH_ATTRS, (
                        f"Forbidden math.{node.func.attr}() at line {node.lineno}"
                    )
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            # Guard against raw integer/integer true-division literals producing float
            if (isinstance(node.left, ast.Constant) and isinstance(node.left.value, int)
                    and isinstance(node.right, ast.Constant) and isinstance(node.right.value, int)):
                raise AssertionError(
                    f"Raw int/int true division produces float at line {node.lineno}"
                )


def fmt_frac_dec(x: Fraction, digits: int = 6) -> str:
    """Exact decimal string rounded toward zero, zero floats."""
    assert isinstance(x, Fraction)
    neg = x < 0
    ax = -x if neg else x
    scale = 10 ** digits
    scaled = (ax.numerator * scale) // ax.denominator
    whole = scaled // scale
    rem = scaled % scale
    return f"{'-' if neg else ''}{whole}.{rem:0{digits}d}"


def floor_sqrt_frac(x: Fraction, shift: int = 40) -> Fraction:
    """Exact rational lower bound u <= sqrt(x) with u = floor(2^shift * sqrt(x)) / 2^shift."""
    assert isinstance(x, Fraction)
    if x <= 0:
        return Fraction(0)
    num = (x.numerator << (2 * shift)) // x.denominator
    root = math.isqrt(num)
    u = Fraction(root, 1 << shift)
    assert u * u <= x, "floor_sqrt_frac soundness violation"
    u_hi = Fraction(root + 1, 1 << shift)
    assert u_hi * u_hi > x, "floor_sqrt_frac tightness violation"
    return u


# =============================================================================
# 1. EXACT WITNESS VERIFICATION (LOWER BOUND D_5 >= 328125/32768)
# =============================================================================

T5_EXACT = Fraction(328125, 32768)
D4_EXACT = Fraction(4375, 1024)
D3_EXACT = Fraction(25, 12)
RATIO5_STAR = Fraction(43, 32)
Q_GRID = 3932160
H_GRID = Q_GRID // 2


def exact_hkz_check_5d(d_list, mu_mat) -> dict:
    """
    Exact Fincke-Pohst / recursive enumeration verifying HKZ Definition 2.1
    in pure Fraction arithmetic:
      1. |mu[i][j]| <= 1/2 for all 0 <= j < i < 5
      2. For each level k in 0..4, min_{z != 0} Q_k(z) == d_k (with no vector < d_k).
    Returns dict of tight vectors per level.
    """
    half = Fraction(1, 2)
    for i in range(5):
        assert d_list[i] > 0, f"d_{i+1} must be positive"
        assert mu_mat[i][i] == Fraction(1)
        for j in range(i):
            assert -half <= mu_mat[i][j] <= half, f"|mu_{i+1},{j+1}| > 1/2"
        for j in range(i + 1, 5):
            assert mu_mat[i][j] == Fraction(0)

    tight = {}
    for k in range(5):
        target = d_list[k]
        z_cur = [0] * 5
        tight_k = []

        def rec(j: int, rem: Fraction) -> None:
            # Determine valid z[j] such that d_j * (z_j + shift)^2 <= rem
            shift = Fraction(0)
            for i in range(j + 1, 5):
                if z_cur[i] != 0:
                    shift += Fraction(z_cur[i]) * mu_mat[i][j]
            # bound = floor(sqrt(rem / d_j))
            q_rad = rem / d_list[j]
            # Find exact integer range of z_j with (z_j + shift)^2 <= q_rad
            # Let r_up = ceil(sqrt(q_rad)) safely via isqrt
            rad_floor = math.isqrt(q_rad.numerator // q_rad.denominator)
            r_up = rad_floor + 1
            # center ~ -shift (exact integer floor, zero math.floor)
            neg_shift = -shift
            s_floor = neg_shift.numerator // neg_shift.denominator
            z_lo = s_floor - r_up - 1
            z_hi = s_floor + r_up + 2
            for zv in range(z_lo, z_hi + 1):
                c = Fraction(zv) + shift
                contrib = d_list[j] * c * c
                if contrib <= rem:
                    z_cur[j] = zv
                    if j == k:
                        if any(z_cur[m] != 0 for m in range(k, 5)):
                            norm = target - (rem - contrib)
                            assert norm >= target, (
                                f"HKZ violation at level {k+1}: z={z_cur[k:]} has Q={norm} < {target}"
                            )
                            if norm == target:
                                tight_k.append(tuple(z_cur[k:]))
                    else:
                        rec(j - 1, rem - contrib)
            z_cur[j] = 0

        rec(4, target)
        # Ensure trivial basis vector e_k is present
        triv = tuple([1] + [0] * (4 - k))
        assert triv in tight_k, f"Trivial vector missing at level {k+1}"
        tight[k + 1] = tight_k
    return tight


def verify_witness_and_8_copies(witness_path: Path) -> None:
    data = json.loads(witness_path.read_text(encoding="utf-8"))
    d_base = [Fraction(num, den) for num, den in data["r"]]
    mu_base = [
        [Fraction(num, den) for num, den in row]
        for row in data["mu"]
    ]
    assert d_base == [Fraction(1), Fraction(4, 5), Fraction(4, 5), Fraction(3, 5), Fraction(8, 15)]

    # Verify Gram matrix and Delta directly
    gram_calc = [[Fraction(0)] * 5 for _ in range(5)]
    for i in range(5):
        for j in range(5):
            s = Fraction(0)
            for m in range(min(i, j) + 1):
                s += mu_base[i][m] * mu_base[j][m] * d_base[m]
            gram_calc[i][j] = s
    gram_json = [
        [Fraction(num, den) for num, den in row]
        for row in data["gram_matrix"]
    ]
    assert gram_calc == gram_json, "Gram matrix mismatch with GSO"

    prod_norms = Fraction(1)
    det_g = Fraction(1)
    for i in range(5):
        prod_norms *= gram_calc[i][i]
        det_g *= d_base[i]
    delta = prod_norms / det_g
    assert det_g == Fraction(128, 625)
    assert delta == T5_EXACT, f"Witness Delta {delta} != {T5_EXACT}"

    # Verify exact HKZ reduction on all 8 unimodular shear copies p*(eta3, eta4, eta5)
    for eta3, eta4, eta5 in itertools.product((-1, 1), repeat=3):
        mu = [row[:] for row in mu_base]
        mu[2][0] = Fraction(eta3, 2)
        mu[3][0] = Fraction(eta4, 2)
        mu[4][0] = Fraction(eta5, 2)
        tight = exact_hkz_check_5d(d_base, mu)
        # Recompute Delta for this copy
        prod_n = Fraction(1)
        for i in range(5):
            ni = d_base[i] + sum(mu[i][j] * mu[i][j] * d_base[j] for j in range(i))
            prod_n *= ni
        assert prod_n / det_g == T5_EXACT
        assert len(tight[1]) >= 10  # at least 5 pairs at L1
    print(f"[PASS] Witness & all 8 unimodular copies verified exact HKZ with Delta = {T5_EXACT}")


# =============================================================================
# 2. STAGE 0 ANALYTIC UNBOUNDED TAILS
# =============================================================================

def verify_analytic_tails(target: Fraction) -> None:
    # From KZ inequalities: d2 >= 3/4, d3 >= max(2/3, 3/4 d2),
    # d4 >= max(1/2, 2/3 d2, 3/4 d3), d5 >= max(1/2 d2, 2/3 d3, 3/4 d4), |mu| <= 1/2.
    # Universal F4 bound: 1 + (1 + d2 + d3)/(4 d4) <= 1 + 1/2 + 3/8 + 1/3 = 53/24
    f4_univ = Fraction(1) + Fraction(1, 2) + Fraction(3, 8) + Fraction(1, 3)
    assert f4_univ == Fraction(53, 24)

    # Tail 1: d2 >= 2
    # F2 <= 1 + 1/(4*2) = 9/8
    # F3 <= 1 + (1 + d2)/(3 d2) = 4/3 + 1/(3 d2) <= 4/3 + 1/6 = 3/2
    # F5 <= 1 + 1/(4 d5) + d2/(4 d5) + d3/(4 d5) + d4/(4 d5)
    #    <= 1 + 1/4 + 1/2 + 3/8 + 1/3 = 59/24  (using d5 >= d2/2 >= 1)
    f2_t1 = Fraction(1) + Fraction(1, 8)
    f3_t1 = Fraction(4, 3) + Fraction(1, 6)
    f5_t1 = Fraction(1) + Fraction(1, 4) + Fraction(1, 2) + Fraction(3, 8) + Fraction(1, 3)
    tail1 = f2_t1 * f3_t1 * f4_univ * f5_t1
    assert tail1 == Fraction(9381, 1024), f"Tail 1 mismatch: {tail1}"

    # Tail 2: d2 < 2 <= d3
    # F2 <= 1 + 1/(4*(3/4)) = 4/3
    # F3 < 1 + (1 + 2)/(4*2) = 11/8
    # F5 < 1 + 1/(4*(4/3)) + 2/(4*(4/3)) + 3/8 + 1/3 = 1 + 3/16 + 3/8 + 3/8 + 1/3 = 109/48
    f2_t2 = Fraction(1) + Fraction(1, 3)
    f3_t2 = Fraction(1) + Fraction(3, 8)
    f5_t2 = Fraction(1) + Fraction(3, 16) + Fraction(3, 8) + Fraction(3, 8) + Fraction(1, 3)
    tail2 = f2_t2 * f3_t2 * f4_univ * f5_t2
    assert tail2 == Fraction(63547, 6912), f"Tail 2 mismatch: {tail2}"

    # Tail 3: d2 < 2, d3 < 2 <= d4
    # Delta(B_3) <= D_3 = 25/12
    # F4 < 1 + (1 + 2 + 2)/(4*2) = 13/8
    # F5 < 1 + (1 + 2 + 2 + d4)/(3 d4) = 4/3 + 5/(3 d4) <= 4/3 + 5/6 = 13/6
    f4_t3 = Fraction(1) + Fraction(5, 8)
    f5_t3 = Fraction(4, 3) + Fraction(5, 6)
    tail3 = D3_EXACT * f4_t3 * f5_t3
    assert tail3 == Fraction(4225, 576), f"Tail 3 mismatch: {tail3}"

    assert tail1 < target, f"Tail 1 {tail1} >= target {target}"
    assert tail2 < target, f"Tail 2 {tail2} >= target {target}"
    assert tail3 < target, f"Tail 3 {tail3} >= target {target}"
    print(
        f"[PASS] Stage 0 analytic tails: "
        f"T1={tail1} ({fmt_frac_dec(tail1)}), "
        f"T2={tail2} ({fmt_frac_dec(tail2)}), "
        f"T3={tail3} ({fmt_frac_dec(tail3)}) < {target} ({fmt_frac_dec(target)})"
    )


# =============================================================================
# 3. EXACT MULTIVARIATE POLYNOMIAL RING & LOCAL THEOREMS 1, 2, 3, 4
# =============================================================================

class Poly:
    """Exact sparse multivariate polynomial over Q (Fraction)."""
    __slots__ = ("nvars", "terms")

    def __init__(self, nvars: int, terms: dict):
        self.nvars = nvars
        self.terms = {k: v for k, v in terms.items() if v != 0}

    @staticmethod
    def const(nvars: int, c) -> "Poly":
        fc = Fraction(c) if not isinstance(c, Fraction) else c
        if fc == 0:
            return Poly(nvars, {})
        return Poly(nvars, {(0,) * nvars: fc})

    @staticmethod
    def var(nvars: int, idx: int) -> "Poly":
        e = [0] * nvars
        e[idx] = 1
        return Poly(nvars, {tuple(e): Fraction(1)})

    def _coerce(self, other) -> "Poly":
        if isinstance(other, Poly):
            assert other.nvars == self.nvars
            return other
        return Poly.const(self.nvars, other)

    def __add__(self, other) -> "Poly":
        o = self._coerce(other)
        res = dict(self.terms)
        for k, v in o.terms.items():
            nv = res.get(k, Fraction(0)) + v
            if nv == 0:
                res.pop(k, None)
            else:
                res[k] = nv
        return Poly(self.nvars, res)

    def __radd__(self, other) -> "Poly":
        return self._coerce(other) + self

    def __neg__(self) -> "Poly":
        return Poly(self.nvars, {k: -v for k, v in self.terms.items()})

    def __sub__(self, other) -> "Poly":
        return self + (-self._coerce(other))

    def __rsub__(self, other) -> "Poly":
        return self._coerce(other) - self

    def __mul__(self, other) -> "Poly":
        o = self._coerce(other)
        res = {}
        for k1, v1 in self.terms.items():
            for k2, v2 in o.terms.items():
                k = tuple(a + b for a, b in zip(k1, k2))
                nv = res.get(k, Fraction(0)) + v1 * v2
                if nv == 0:
                    res.pop(k, None)
                else:
                    res[k] = nv
        return Poly(self.nvars, res)

    def __rmul__(self, other) -> "Poly":
        return self._coerce(other) * self

    def is_zero(self) -> bool:
        return len(self.terms) == 0

    def max_degree_per_var(self) -> list:
        degs = [0] * self.nvars
        for exp in self.terms:
            for i, e in enumerate(exp):
                if e > degs[i]:
                    degs[i] = e
        return degs

    def is_multilinear(self) -> bool:
        return all(d <= 1 for d in self.max_degree_per_var())

    def eval_at(self, vals: list) -> Fraction:
        total = Fraction(0)
        for exp, coeff in self.terms.items():
            term = coeff
            for i, e in enumerate(exp):
                if e:
                    term *= vals[i] ** e
            total += term
        return total

    def active_vars(self) -> list:
        degs = self.max_degree_per_var()
        return [i for i, d in enumerate(degs) if d > 0]

    def exact_multilinear_min(self, intervals: list) -> Fraction:
        """Exact minimum of a multilinear polynomial over a Cartesian box."""
        assert self.is_multilinear(), "Polynomial is not multilinear!"
        av = self.active_vars()
        best = None
        vals = [Fraction(0)] * self.nvars
        for bits in itertools.product((0, 1), repeat=len(av)):
            for idx, b in zip(av, bits):
                vals[idx] = intervals[idx][b]
            v = self.eval_at(vals)
            if best is None or v < best:
                best = v
        assert best is not None
        return best


def psi_interval(d_lo: Fraction, d_hi: Fraction, d_star: Fraction) -> tuple:
    """Lemma 2 exact rational enclosure for psi((d - d*)/d*) on [d_lo, d_hi]."""
    assert d_lo > 0 and d_lo <= d_star <= d_hi
    alpha = (d_star - d_lo) / d_star
    beta = (d_hi - d_star) / d_star
    assert Fraction(0) <= alpha < Fraction(1), f"alpha out of [0,1): {alpha}"
    assert beta >= Fraction(0), f"beta < 0: {beta}"
    p_lo = Fraction(2) / (Fraction(2) + beta)
    p_hi = (Fraction(2) - alpha) / (Fraction(2) * (Fraction(1) - alpha))
    assert p_lo <= Fraction(1) <= p_hi
    return (p_lo, p_hi)


def build_4d_system(eta3: int, eta4: int, lam0_perturb: Fraction = Fraction(0)):
    """
    Theorem 1: 12 variables:
      0..2: dd2, dd3, dd4
      3..8: x21, x31, x32, x41, x42, x43
      9..11: p2, p3, p4
    """
    n = 12
    dd2, dd3, dd4 = [Poly.var(n, i) for i in range(3)]
    x21, x31, x32, x41, x42, x43 = [Poly.var(n, i) for i in range(3, 9)]
    p2, p3, p4 = [Poly.var(n, i) for i in range(9, 12)]

    d2 = dd2 + Fraction(4, 5)
    d3 = dd3 + Fraction(4, 5)
    d4 = dd4 + Fraction(3, 5)

    m21 = -Fraction(1, 2) + x21
    m31 = Fraction(eta3) * (Fraction(1, 2) - x31)
    m32 = -Fraction(1, 2) + x32
    m41 = Fraction(eta4) * (Fraction(1, 2) - x41)
    m42 = -Fraction(1, 2) + x42
    m43 = -Fraction(1, 2) + x43

    N2 = d2 + m21 * m21
    N3 = d3 + m31 * m31 + d2 * m32 * m32
    N4 = d4 + m41 * m41 + d2 * m42 * m42 + d3 * m43 * m43

    U4 = (
        (N2 - Fraction(21, 20)) * Fraction(20, 21) - p2 * dd2 * Fraction(5, 4)
        + (N3 - Fraction(5, 4)) * Fraction(4, 5) - p3 * dd3 * Fraction(5, 4)
        + (N4 - Fraction(5, 4)) * Fraction(4, 5) - p4 * dd4 * Fraction(5, 3)
    )

    s3 = (eta3 + 1) // 2
    s4 = (eta4 + 1) // 2
    # g0 = Q1(1-s3, 1, 1, 0) - 1
    c0_1 = Fraction(1 - s3) + m21 + m31
    c0_2 = Fraction(1) + m32
    g0 = c0_1 * c0_1 + d2 * c0_2 * c0_2 + d3 - Fraction(1)

    # g1 = Q1(1-s4, 1, 0, 1) - 1
    c1_1 = Fraction(1 - s4) + m21 + m41
    c1_2 = Fraction(1) + m42
    c1_3 = m43
    g1 = c1_1 * c1_1 + d2 * c1_2 * c1_2 + d3 * c1_3 * c1_3 + d4 - Fraction(1)

    # g2 = Q2(1, 1, 1) - d2
    c2_2 = Fraction(1) + m32 + m42
    c2_3 = Fraction(1) + m43
    g2 = d2 * c2_2 * c2_2 + d3 * c2_3 * c2_3 + d4 - d2

    # g_aux = Q3(0, 1) - d3
    g_aux = d3 * m43 * m43 + d4 - d3

    w = Fraction(3, 10)
    l0 = Fraction(5, 4) * p3 - Fraction(5, 12) * p4 - Fraction(4, 5) + w + lam0_perturb
    l1 = p2 - Fraction(1, 4) * p3 + Fraction(17, 12) * p4 - Fraction(164, 105) - w
    l2 = -p2 + Fraction(1, 4) * p3 + Fraction(1, 4) * p4 + Fraction(16, 21)

    g21 = Fraction(20, 21) * (Fraction(1) - x21) - (x21 - Fraction(eta3) * x31) * l0 - (x21 - Fraction(eta4) * x41) * l1
    g31 = Fraction(4, 5) * (Fraction(1) - x31) + Fraction(eta3) * (x21 - Fraction(eta3) * x31) * l0
    g32 = Fraction(4, 5) * (Fraction(1) - x32) - (Fraction(1) + x32) * l0 - (x32 + x42) * l2
    g41 = Fraction(4, 5) * (Fraction(1) - x41) + Fraction(eta4) * (x21 - Fraction(eta4) * x41) * l1
    g42 = Fraction(4, 5) * (Fraction(1) - x42) - (Fraction(1) + x42) * l1 - (x32 + x42) * l2
    g43 = Fraction(4, 5) * (Fraction(1) - x43) + (Fraction(1) - x43) * (l1 + w) - (Fraction(1) + x43) * l2

    residual = (
        U4 + l0 * g0 + l1 * g1 + l2 * g2 + w * g_aux
        + g21 * x21 + g31 * x31 + d2 * g32 * x32 + g41 * x41 + d2 * g42 * x42 + d3 * g43 * x43
    )
    mults = {
        "l0": l0, "l1": l1, "l2": l2,
        "g21": g21, "g31": g31, "g32": g32, "g41": g41, "g42": g42, "g43": g43,
    }
    return residual, mults


def build_5d_system(eta3: int, eta4: int, s53: int, lam0_perturb: Fraction = Fraction(0)):
    """
    Theorem 2: 16 variables:
      0..3: dd2, dd3, dd4, dd5
      4: dm54
      5..11: x21, x31, x32, x41, x42, x43, x53
      12..15: p2, p3, p4, p5
    """
    n = 16
    dd2, dd3, dd4, dd5 = [Poly.var(n, i) for i in range(4)]
    dm54 = Poly.var(n, 4)
    x21, x31, x32, x41, x42, x43, x53 = [Poly.var(n, i) for i in range(5, 12)]
    p2, p3, p4, p5 = [Poly.var(n, i) for i in range(12, 16)]

    d2 = dd2 + Fraction(4, 5)
    d3 = dd3 + Fraction(4, 5)
    d4 = dd4 + Fraction(3, 5)
    d5 = dd5 + Fraction(8, 15)

    m21 = -Fraction(1, 2) + x21
    m31 = Fraction(eta3) * (Fraction(1, 2) - x31)
    m32 = -Fraction(1, 2) + x32
    m41 = Fraction(eta4) * (Fraction(1, 2) - x41)
    m42 = -Fraction(1, 2) + x42
    m43 = -Fraction(1, 2) + x43
    m53 = Fraction(s53) * (Fraction(1, 2) - x53)
    m54 = -Fraction(1, 3) + dm54

    N2 = d2 + m21 * m21
    N3 = d3 + m31 * m31 + d2 * m32 * m32
    N4 = d4 + m41 * m41 + d2 * m42 * m42 + d3 * m43 * m43
    N5_cap = d5 + Fraction(1, 4) + Fraction(1, 4) * d2 + d3 * m53 * m53 + d4 * m54 * m54

    U5 = (
        (N2 - Fraction(21, 20)) * Fraction(20, 21) - p2 * dd2 * Fraction(5, 4)
        + (N3 - Fraction(5, 4)) * Fraction(4, 5) - p3 * dd3 * Fraction(5, 4)
        + (N4 - Fraction(5, 4)) * Fraction(4, 5) - p4 * dd4 * Fraction(5, 3)
        + (N5_cap - Fraction(5, 4)) * Fraction(4, 5) - p5 * dd5 * Fraction(15, 8)
    )

    s3 = (eta3 + 1) // 2
    s4 = (eta4 + 1) // 2
    s53p = (1 - s53) // 2

    # Active projected-SVP constraints from HKZ Definition 2.1
    g0 = (Fraction(1 - s3) + m21 + m31) * (Fraction(1 - s3) + m21 + m31) + d2 * (Fraction(1) + m32) * (Fraction(1) + m32) + d3 - Fraction(1)
    g1 = (Fraction(1 - s4) + m21 + m41) * (Fraction(1 - s4) + m21 + m41) + d2 * (Fraction(1) + m42) * (Fraction(1) + m42) + d3 * m43 * m43 + d4 - Fraction(1)
    g2 = d2 * (Fraction(1) + m32 + m42) * (Fraction(1) + m32 + m42) + d3 * (Fraction(1) + m43) * (Fraction(1) + m43) + d4 - d2
    g3 = d3 * (Fraction(s53p) + m43 + m53) * (Fraction(s53p) + m43 + m53) + d4 * (Fraction(1) + m54) * (Fraction(1) + m54) + d5 - d3
    g4 = d4 * m54 * m54 + d5 - d4

    lam3 = Fraction(15, 16) * (Fraction(2, 3) - dm54) * p5
    lam4 = Fraction(15, 16) * (Fraction(4, 3) + dm54) * p5 - Fraction(4, 5)
    lam0 = Fraction(5, 4) * p3 - Fraction(5, 12) * p4 + (Fraction(5, 12) - Fraction(5, 4) * dm54) * p5 - Fraction(4, 5) + lam0_perturb
    lam1 = p2 - Fraction(1, 4) * p3 + Fraction(17, 12) * p4 + (Fraction(7, 12) + Fraction(5, 4) * dm54) * p5 - Fraction(248, 105)
    lam2 = -p2 + Fraction(1, 4) * p3 + Fraction(1, 4) * p4 + Fraction(1, 4) * p5 + Fraction(16, 21)

    g21 = Fraction(20, 21) * (Fraction(1) - x21) - (x21 - Fraction(eta3) * x31) * lam0 - (x21 - Fraction(eta4) * x41) * lam1
    g31 = Fraction(4, 5) * (Fraction(1) - x31) + Fraction(eta3) * (x21 - Fraction(eta3) * x31) * lam0
    g32 = Fraction(4, 5) * (Fraction(1) - x32) - (Fraction(1) + x32) * lam0 - (x32 + x42) * lam2
    g41 = Fraction(4, 5) * (Fraction(1) - x41) + Fraction(eta4) * (x21 - Fraction(eta4) * x41) * lam1
    g42 = Fraction(4, 5) * (Fraction(1) - x42) - (Fraction(1) + x42) * lam1 - (x32 + x42) * lam2
    g53 = Fraction(4, 5) * (Fraction(1) - x53) + Fraction(s53) * (x43 - Fraction(s53) * x53) * lam3
    g43 = Fraction(4, 5) * (Fraction(1) - x43) + (Fraction(1) - x43) * lam1 - (Fraction(1) + x43) * lam2 - (x43 - Fraction(s53) * x53) * lam3

    residual = (
        U5 + lam0 * g0 + lam1 * g1 + lam2 * g2 + lam3 * g3 + lam4 * g4
        + g21 * x21 + g31 * x31 + d2 * g32 * x32 + g41 * x41 + d2 * g42 * x42
        + d3 * g43 * x43 + d3 * g53 * x53
    )
    mults = {
        "lam0": lam0, "lam1": lam1, "lam2": lam2, "lam3": lam3, "lam4": lam4,
        "g21": g21, "g31": g31, "g32": g32, "g41": g41, "g42": g42, "g43": g43, "g53": g53,
    }
    return residual, mults


def verify_symbolic_identities_and_32_corners():
    mults_4d = {}
    for eta3, eta4 in itertools.product((-1, 1), repeat=2):
        res, mults = build_4d_system(eta3, eta4)
        assert res.is_zero(), f"4D identity failed for {(eta3, eta4)}: {len(res.terms)} terms"
        for name, poly in mults.items():
            assert poly.is_multilinear(), f"4D mult {name} not multilinear"
        mults_4d[(eta3, eta4)] = mults

    mults_5d = {}
    for eta3, eta4, s53 in itertools.product((-1, 1), repeat=3):
        res, mults = build_5d_system(eta3, eta4, s53)
        assert res.is_zero(), f"5D identity failed for {(eta3, eta4, s53)}: {len(res.terms)} terms"
        for name, poly in mults.items():
            assert poly.is_multilinear(), f"5D mult {name} not multilinear"
        mults_5d[(eta3, eta4, s53)] = mults

    # Verify all 32 sign corners at d*, m54 = -1/3
    d_star = [Fraction(1), Fraction(4, 5), Fraction(4, 5), Fraction(3, 5), Fraction(8, 15)]
    canonical_count = 0
    refuted_count = 0
    for eta3, eta4 in itertools.product((-1, 1), repeat=2):
        for s51, s52, s53 in itertools.product((-1, 1), repeat=3):
            m31 = Fraction(eta3, 2)
            m41 = Fraction(eta4, 2)
            m51 = Fraction(s51, 2)
            m52 = Fraction(s52, 2)
            m53 = Fraction(s53, 2)
            mu = [
                [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
                [-Fraction(1, 2), Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
                [m31, -Fraction(1, 2), Fraction(1), Fraction(0), Fraction(0)],
                [m41, -Fraction(1, 2), -Fraction(1, 2), Fraction(1), Fraction(0)],
                [m51, m52, m53, -Fraction(1, 3), Fraction(1)],
            ]
            if s52 == -1 and s53 == -1:
                canonical_count += 1
            else:
                if s52 == -1 and s53 == 1:
                    z1 = -(s51 - eta3) // 2
                    z = (z1, 0, -1, 0, 1)
                elif s52 == 1 and s53 == -1:
                    z1 = (eta3 + s51) // 2
                    z = (z1, 0, -1, 0, -1)
                else:
                    z1 = (eta4 + s51) // 2
                    z = (z1, 0, 0, -1, -1)
                # Compute Q_1(z)
                q1 = Fraction(0)
                for j in range(5):
                    cj = Fraction(z[j]) + sum(Fraction(z[i]) * mu[i][j] for i in range(j + 1, 5))
                    q1 += d_star[j] * cj * cj
                assert q1 == Fraction(4, 5) < Fraction(1), f"Corner refutation failed: Q1={q1}"
                refuted_count += 1
    assert canonical_count == 8 and refuted_count == 24
    print("[PASS] Symbolic identities (4x 4D 12-var + 8x 5D 16-var, all multilinear) & 32 sign-corner uniqueness")
    return mults_4d, mults_5d


def verify_landing_box_gates(
    name: str,
    d2_iv: tuple, d3_iv: tuple, d4_iv: tuple,
    r21: Fraction, r31: Fraction, r32: Fraction,
    r41: Fraction, r42: Fraction, r43: Fraction,
    r53: Fraction,
    m54_iv: tuple,
    d5_cut_iv: tuple,
    mults_4d: dict,
    mults_5d: dict,
    ratio_target: Fraction = RATIO5_STAR,
) -> dict:
    """Verify Gates A, B, C, D of Theorem 3 across all 8 sign triples."""
    d2_lo, d2_hi = d2_iv
    d3_lo, d3_hi = d3_iv
    d4_lo, d4_hi = d4_iv
    m54_lo, m54_hi = m54_iv
    d5_lo, d5_hi = d5_cut_iv

    p2_iv = psi_interval(d2_lo, d2_hi, Fraction(4, 5))
    p3_iv = psi_interval(d3_lo, d3_hi, Fraction(4, 5))
    p4_iv = psi_interval(d4_lo, d4_hi, Fraction(3, 5))
    p5_iv = psi_interval(d5_lo, d5_hi, Fraction(8, 15))

    # Gate A: 4D multilinear corner minima > 0 for all 4 copies
    iv_4d = [
        (d2_lo - Fraction(4, 5), d2_hi - Fraction(4, 5)),
        (d3_lo - Fraction(4, 5), d3_hi - Fraction(4, 5)),
        (d4_lo - Fraction(3, 5), d4_hi - Fraction(3, 5)),
        (Fraction(0), r21),
        (Fraction(0), r31),
        (Fraction(0), r32),
        (Fraction(0), r41),
        (Fraction(0), r42),
        (Fraction(0), r43),
        p2_iv, p3_iv, p4_iv,
    ]
    min_4d = None
    for (eta3, eta4), mults in mults_4d.items():
        for mname, poly in mults.items():
            mv = poly.exact_multilinear_min(iv_4d)
            assert mv > 0, f"[{name}] Gate A FAIL on ({eta3},{eta4}) {mname} = {mv}"
            if min_4d is None or mv < min_4d:
                min_4d = mv

    # Gate B: 14D multilinear corner minima > 0 for all 8 triples
    dm54_lo = m54_lo + Fraction(1, 3)
    dm54_hi = m54_hi + Fraction(1, 3)
    iv_5d = [
        (d2_lo - Fraction(4, 5), d2_hi - Fraction(4, 5)),
        (d3_lo - Fraction(4, 5), d3_hi - Fraction(4, 5)),
        (d4_lo - Fraction(3, 5), d4_hi - Fraction(3, 5)),
        (d5_lo - Fraction(8, 15), d5_hi - Fraction(8, 15)),
        (dm54_lo, dm54_hi),
        (Fraction(0), r21),
        (Fraction(0), r31),
        (Fraction(0), r32),
        (Fraction(0), r41),
        (Fraction(0), r42),
        (Fraction(0), r43),
        (Fraction(0), r53),
        p2_iv, p3_iv, p4_iv, p5_iv,
    ]
    min_5d = None
    for (eta3, eta4, s53), mults in mults_5d.items():
        for mname, poly in mults.items():
            mv = poly.exact_multilinear_min(iv_5d)
            assert mv > 0, f"[{name}] Gate B FAIL on ({eta3},{eta4},{s53}) {mname} = {mv}"
            if min_5d is None or mv < min_5d:
                min_5d = mv

    # Gate C: lower d5 cutoff via 1/3 g3 + 2/3 g4
    c3_max = r43 + r53
    assert c3_max < Fraction(1), f"[{name}] Gate C precondition c3_max >= 1: {c3_max}"
    dmax = max(-dm54_lo, dm54_hi)
    assert dmax < Fraction(2, 3), f"[{name}] Gate C precondition delta_max >= 2/3: {dmax}"
    d5_lb_cvx = Fraction(1, 3) * d3_lo * (Fraction(1) - c3_max * c3_max) + d4_lo * (Fraction(4, 9) - dmax * dmax)
    gate_c_gap = d5_lb_cvx - d5_lo
    assert gate_c_gap >= 0, f"[{name}] Gate C FAIL: d5_lb_cvx={d5_lb_cvx} < d5_lo={d5_lo}"

    # Gate D: upper d5 cutoff
    assert -Fraction(1, 2) <= m54_lo <= m54_hi <= Fraction(0), f"[{name}] m54 interval out of [-1/2,0]"
    s54_max = m54_lo * m54_lo
    n5_ub = Fraction(1, 4) + Fraction(1, 4) * d2_hi + Fraction(1, 4) * d3_hi + s54_max * d4_hi
    ratio_ub = n5_ub / d5_hi
    gate_d_gap = ratio_target - ratio_ub
    assert gate_d_gap > 0, f"[{name}] Gate D FAIL: ratio_ub={ratio_ub} >= {ratio_target}"

    return {
        "min_4d": min_4d,
        "min_5d": min_5d,
        "gate_c_gap": gate_c_gap,
        "gate_d_gap": gate_d_gap,
    }


def interval_sq_max(lo: Fraction, hi: Fraction) -> Fraction:
    a = lo * lo
    b = hi * hi
    return a if a >= b else b


def interval_sq_min(lo: Fraction, hi: Fraction) -> Fraction:
    if lo <= 0 <= hi:
        return Fraction(0)
    a = lo * lo
    b = hi * hi
    return a if a <= b else b


def verify_b9_2d_complement(
    d2_iv: tuple, d3_iv: tuple, d4_iv: tuple, m43_iv: tuple,
    patch_e53: Fraction, patch_m54_iv: tuple,
    ratio_target: Fraction = RATIO5_STAR,
) -> tuple:
    """
    Theorem 4: Exact pure-Fraction 2D cover of P^c = ([-1/2,1/2] x [-1/2,0]) \ P
    using Lemma 1(3) unwrapped monotonicity on the 5 valid suffix lower bounds:
      L4_(0,1), L3_(1,1,1), L3_(0,1,1), L3_(0,0,1), and 3D KZ (2/3 d3).
    """
    d2_lo, d2_hi = d2_iv
    d3_lo, d3_hi = d3_iv
    d4_lo, d4_hi = d4_iv
    m43_lo, m43_hi = m43_iv
    half = Fraction(1, 2)
    p53_cut = half - patch_e53  # 1/4
    p54_lo, p54_hi = patch_m54_iv  # -5/12, -1/4

    # 5 disjoint rectangles covering P^c exactly
    init_rects = [
        (-p53_cut, p53_cut, -half, Fraction(0)),
        (-half, -p53_cut, -half, p54_lo),
        (-half, -p53_cut, p54_hi, Fraction(0)),
        (p53_cut, half, -half, p54_lo),
        (p53_cut, half, p54_hi, Fraction(0)),
    ]
    # Exact area conservation check: Area(P) + sum Area(R_i) == 1/2
    area_p = Fraction(2) * patch_e53 * (p54_hi - p54_lo)
    area_r = sum((x1 - x0) * (y1 - y0) for x0, x1, y0, y1 in init_rects)
    assert area_p + area_r == half, "2D complement area conservation failed!"
    # Pairwise interior disjointness among R_1..R_5 and P_left, P_right
    all_rects = init_rects + [
        (-half, -p53_cut, p54_lo, p54_hi),
        (p53_cut, half, p54_lo, p54_hi),
    ]
    for i in range(len(all_rects)):
        ax0, ax1, ay0, ay1 = all_rects[i]
        assert ax0 < ax1 and ay0 < ay1
        assert -half <= ax0 and ax1 <= half and -half <= ay0 and ay1 <= 0
        for j in range(i + 1, len(all_rects)):
            bx0, bx1, by0, by1 = all_rects[j]
            ov_x = max(ax0, bx0) < min(ax1, bx1)
            ov_y = max(ay0, by0) < min(ay1, by1)
            assert not (ov_x and ov_y), f"Overlapping 2D rectangles {i} and {j}"

    def can_prune_2d(x0: Fraction, x1: Fraction, y0: Fraction, y1: Fraction) -> bool:
        s53 = interval_sq_max(x0, x1)
        s54 = interval_sq_max(y0, y1)
        # Constant + d2 terms of N5^(0): 1/4 + 1/4 d2 (both positive coeff -> use d2_hi)
        base12 = Fraction(1, 4) + Fraction(1, 4) * d2_hi

        # Bound 1: L4_(0,1): d5 >= d4 * (1 - m54^2)
        # F = base12 + d3 * s53 + d4 * (s54 - T * (1 - s54))
        c4 = s54 - ratio_target * (Fraction(1) - s54)
        f1 = base12 + d3_hi * s53 + (d4_hi if c4 >= 0 else d4_lo) * c4
        if f1 < 0:
            return True

        # Bound 2: 3D KZ: d5 >= 2/3 d3
        c3_kz = s53 - ratio_target * Fraction(2, 3)
        f_kz = base12 + (d3_hi if c3_kz >= 0 else d3_lo) * c3_kz + d4_hi * s54
        if f_kz < 0:
            return True

        # Bounds 3, 4, 5: L3_(z3, z4, 1) for (z3, z4) in {(1,1), (0,1), (0,0)}
        for z3, z4 in ((1, 1), (0, 1), (0, 0)):
            # c3 = z3 + z4 * m43 + m53
            c3_lo = Fraction(z3) + Fraction(z4) * m43_lo + x0
            c3_hi = Fraction(z3) + Fraction(z4) * m43_hi + x1
            c3_sq = interval_sq_max(c3_lo, c3_hi)
            # c4 = z4 + m54
            c4_lo = Fraction(z4) + y0
            c4_hi = Fraction(z4) + y1
            c4_sq = interval_sq_max(c4_lo, c4_hi)
            # L = d3*(1 - c3^2) - d4*c4^2
            coeff3 = s53 + ratio_target * (c3_sq - Fraction(1))
            coeff4 = s54 + ratio_target * c4_sq
            fv = base12 + (d3_hi if coeff3 >= 0 else d3_lo) * coeff3 + d4_hi * coeff4
            if fv < 0:
                return True
        return False

    stack = [(r[0], r[1], r[2], r[3], 0) for r in reversed(init_rects)]
    leaves = 0
    max_depth = 0
    while stack:
        x0, x1, y0, y1, dep = stack.pop()
        if dep > max_depth:
            max_depth = dep
        if can_prune_2d(x0, x1, y0, y1):
            leaves += 1
            continue
        assert dep < 22, f"2D complement failed to close at depth {dep}: {(x0,x1,y0,y1)}"
        if (x1 - x0) >= (y1 - y0):
            xm = (x0 + x1) * Fraction(1, 2)
            stack.append((xm, x1, y0, y1, dep + 1))
            stack.append((x0, xm, y0, y1, dep + 1))
        else:
            ym = (y0 + y1) * Fraction(1, 2)
            stack.append((x0, x1, ym, y1, dep + 1))
            stack.append((x0, x1, y0, ym, dep + 1))
    return leaves, max_depth


def parse_frac_pair(pair) -> Fraction:
    return Fraction(pair[0], pair[1])


def verify_all_certified_boxes(boxes_json_path: Path, mults_4d: dict, mults_5d: dict) -> None:
    cfg = json.loads(boxes_json_path.read_text(encoding="utf-8"))
    assert parse_frac_pair(cfg["target_T5"]) == T5_EXACT
    assert parse_frac_pair(cfg["D4_star"]) == D4_EXACT
    assert parse_frac_pair(cfg["ratio5_star"]) == RATIO5_STAR

    # 1. Verify B9_full_mu5_absorption (Theorem 4)
    b9 = cfg["B9_full_mu5_absorption"]
    d2_iv = (parse_frac_pair(b9["d2_interval"][0]), parse_frac_pair(b9["d2_interval"][1]))
    d3_iv = (parse_frac_pair(b9["d3_interval"][0]), parse_frac_pair(b9["d3_interval"][1]))
    d4_iv = (parse_frac_pair(b9["d4_interval"][0]), parse_frac_pair(b9["d4_interval"][1]))
    # Cross-check exact endpoints against CERT_FORMAT.md
    assert d2_iv == (Fraction(187, 240), Fraction(197, 240))
    assert d3_iv == (Fraction(187, 240), Fraction(197, 240))
    assert d4_iv == (Fraction(139, 240), Fraction(149, 240))
    rad9 = {k: parse_frac_pair(v) for k, v in b9["inward_mu_radii_9d"].items()}
    assert rad9 == {
        "m21": Fraction(1, 4), "m31": Fraction(1, 4), "m32": Fraction(1, 16),
        "m41": Fraction(1, 4), "m42": Fraction(1, 16), "m43": Fraction(1, 16),
    }
    e53 = parse_frac_pair(b9["patch_e53"])
    e54_lo = parse_frac_pair(b9["patch_e54"][0])
    e54_hi = parse_frac_pair(b9["patch_e54"][1])
    m54_iv = (-Fraction(1, 3) - e54_lo, -Fraction(1, 3) + e54_hi)
    d5_cut = (parse_frac_pair(b9["patch_d5_cutoffs"][0]), parse_frac_pair(b9["patch_d5_cutoffs"][1]))
    res_b9 = verify_landing_box_gates(
        "B9_abs_patch", d2_iv, d3_iv, d4_iv,
        rad9["m21"], rad9["m31"], rad9["m32"], rad9["m41"], rad9["m42"], rad9["m43"],
        e53, m54_iv, d5_cut, mults_4d, mults_5d,
    )
    comp_boxes, comp_depth = verify_b9_2d_complement(
        d2_iv, d3_iv, d4_iv, (-Fraction(1, 2), -Fraction(1, 2) + rad9["m43"]),
        e53, m54_iv,
    )
    print(
        f"[PASS] B9_abs (Theorem 4): GateA>={fmt_frac_dec(res_b9['min_4d'])}, "
        f"GateB>={fmt_frac_dec(res_b9['min_5d'])}, GateC_gap={fmt_frac_dec(res_b9['gate_c_gap'])}, "
        f"GateD_gap={fmt_frac_dec(res_b9['gate_d_gap'])}, 2D_complement={comp_boxes} boxes (depth {comp_depth})"
    )

    # 2. Verify all three 13D landing boxes (Theorem 3)
    expected_b13 = {
        "B13_WideD": (
            (Fraction(91, 120), Fraction(101, 120)),
            (Fraction(67, 120), Fraction(77, 120)),
            Fraction(1, 4), Fraction(1, 16), Fraction(1, 8), Fraction(1, 8),
            (Fraction(-19, 48), Fraction(-13, 48)),
        ),
        "B13_WideC": (
            (Fraction(123, 160), Fraction(133, 160)),
            (Fraction(91, 160), Fraction(101, 160)),
            Fraction(1, 4), Fraction(1, 16), Fraction(1, 8), Fraction(1, 4),
            (Fraction(-19, 48), Fraction(-13, 48)),
        ),
        "B13_Isotropic_1_20": (
            (Fraction(3, 4), Fraction(17, 20)),
            (Fraction(11, 20), Fraction(13, 20)),
            Fraction(1, 20), Fraction(1, 20), Fraction(1, 20), Fraction(1, 20),
            (Fraction(-23, 60), Fraction(-17, 60)),
        ),
    }
    for bname, exp in expected_b13.items():
        b = cfg["B13_landing_boxes"][bname]
        d2_iv = (parse_frac_pair(b["d2_interval"][0]), parse_frac_pair(b["d2_interval"][1]))
        d3_iv = (parse_frac_pair(b["d3_interval"][0]), parse_frac_pair(b["d3_interval"][1]))
        d4_iv = (parse_frac_pair(b["d4_interval"][0]), parse_frac_pair(b["d4_interval"][1]))
        rm = b["inward_mu_radii"]
        assert rm["m51"] == "FULL_[-1/2,1/2]" and rm["m52"] == "FULL_[-1/2,1/2]"
        r21 = parse_frac_pair(rm["m21"])
        r31 = parse_frac_pair(rm["m31"])
        r32 = parse_frac_pair(rm["m32"])
        r41 = parse_frac_pair(rm["m41"])
        r42 = parse_frac_pair(rm["m42"])
        r43 = parse_frac_pair(rm["m43"])
        r53 = parse_frac_pair(rm["m53_both_ends"])
        m54_iv = (parse_frac_pair(b["m54_interval"][0]), parse_frac_pair(b["m54_interval"][1]))
        d5_cut = (parse_frac_pair(b["d5_cutoffs"][0]), parse_frac_pair(b["d5_cutoffs"][1]))
        # Cross-check exact match with CERT_FORMAT.md table
        assert d2_iv == exp[0] and d3_iv == exp[0] and d4_iv == exp[1]
        assert r21 == r31 == r41 == exp[2]
        assert r32 == r42 == exp[3]
        assert r43 == exp[4] and r53 == exp[5]
        assert m54_iv == exp[6]

        res = verify_landing_box_gates(
            bname, d2_iv, d3_iv, d4_iv,
            r21, r31, r32, r41, r42, r43, r53,
            m54_iv, d5_cut, mults_4d, mults_5d,
        )
        print(
            f"[PASS] {bname} (Theorem 3): GateA>={fmt_frac_dec(res['min_4d'])}, "
            f"GateB>={fmt_frac_dec(res['min_5d'])}, GateC_gap={fmt_frac_dec(res['gate_c_gap'])}, "
            f"GateD_gap={fmt_frac_dec(res['gate_d_gap'])}"
        )


# =============================================================================
# 4. EXACT RATIONAL INTERVAL ARITHMETIC & FORWARD-MODE AD FOR LEAF RULES
# =============================================================================

class Iv:
    """Exact closed Fraction interval [lo, hi]."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Fraction, hi: Fraction = None):
        if hi is None:
            hi = lo
        assert lo <= hi, f"Empty interval [{lo}, {hi}]"
        self.lo = lo
        self.hi = hi

    def __add__(self, o):
        if not isinstance(o, Iv):
            return Iv(self.lo + o, self.hi + o)
        return Iv(self.lo + o.lo, self.hi + o.hi)

    def __radd__(self, o):
        return Iv(o + self.lo, o + self.hi)

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __sub__(self, o):
        if not isinstance(o, Iv):
            return Iv(self.lo - o, self.hi - o)
        return Iv(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, o):
        return Iv(o - self.hi, o - self.lo)

    def __mul__(self, o):
        if not isinstance(o, Iv):
            if o >= 0:
                return Iv(self.lo * o, self.hi * o)
            return Iv(self.hi * o, self.lo * o)
        p1 = self.lo * o.lo
        p2 = self.lo * o.hi
        p3 = self.hi * o.lo
        p4 = self.hi * o.hi
        return Iv(min(p1, p2, p3, p4), max(p1, p2, p3, p4))

    def __rmul__(self, o):
        return self.__mul__(o)

    def sq(self) -> "Iv":
        return Iv(interval_sq_min(self.lo, self.hi), interval_sq_max(self.lo, self.hi))

    def inv(self) -> "Iv":
        assert self.lo > 0 or self.hi < 0, f"Division by interval containing 0: [{self.lo}, {self.hi}]"
        return Iv(Fraction(1) / self.hi, Fraction(1) / self.lo)

    def __truediv__(self, o):
        if not isinstance(o, Iv):
            assert o != 0
            return self * (Fraction(1) / o)
        return self * o.inv()


class Jet13:
    """Exact Fraction-interval forward-mode AD (value + 13 partial derivatives)."""
    __slots__ = ("v", "g")

    def __init__(self, v: Iv, g: list):
        self.v = v
        self.g = g

    @staticmethod
    def const(c: Fraction) -> "Jet13":
        z = Iv(Fraction(0))
        return Jet13(Iv(c), [z] * 13)

    @staticmethod
    def var(iv: Iv, idx: int) -> "Jet13":
        z = Iv(Fraction(0))
        g = [z] * 13
        g[idx] = Iv(Fraction(1))
        return Jet13(iv, g)

    def __add__(self, o):
        if isinstance(o, Jet13):
            return Jet13(self.v + o.v, [a + b for a, b in zip(self.g, o.g)])
        return Jet13(self.v + o, self.g)

    def __radd__(self, o):
        return self.__add__(o)

    def __neg__(self):
        return Jet13(-self.v, [-a for a in self.g])

    def __sub__(self, o):
        if isinstance(o, Jet13):
            return Jet13(self.v - o.v, [a - b for a, b in zip(self.g, o.g)])
        return Jet13(self.v - o, self.g)

    def __rsub__(self, o):
        return Jet13(o - self.v, [-a for a in self.g])

    def __mul__(self, o):
        if isinstance(o, Jet13):
            return Jet13(
                self.v * o.v,
                [self.v * b + o.v * a for a, b in zip(self.g, o.g)],
            )
        return Jet13(self.v * o, [a * o for a in self.g])

    def __rmul__(self, o):
        return self.__mul__(o)

    def sq(self) -> "Jet13":
        two_v = self.v * Fraction(2)
        return Jet13(self.v.sq(), [two_v * a for a in self.g])

    def __truediv__(self, o):
        assert isinstance(o, Jet13)
        inv_o = o.v.inv()
        inv_o2 = (o.v * o.v).inv()
        # (u/v)' = u'/v - u*v'/v^2
        # For d_j denominators (only 1 component has v' != 0), this is exact
        return Jet13(
            self.v * inv_o,
            [a * inv_o - (self.v * b) * inv_o2 for a, b in zip(self.g, o.g)],
        )


def eval_H_eta_jet(x_ivs: list, eta: int, target: Fraction, w_a=None) -> Jet13:
    """
    Evaluate H_eta(x) and all 13 partial derivatives via exact Fraction-interval AD.
    Coord order:
      0:d2, 1:d3, 2:d4, 3:m21, 4:m31, 5:m32, 6:m41, 7:m42, 8:m43,
      9:m51, 10:m52, 11:m53, 12:m54
    """
    if w_a is None:
        w_a = (Fraction(32, 903), Fraction(52, 903), Fraction(14, 43), Fraction(25, 43))
    assert sum(w_a) == Fraction(1) and all(w > 0 for w in w_a)

    eta3 = 1 if (eta & 4) else -1
    eta5 = 1 if (eta & 1) else -1
    z1_5 = Fraction((1 - eta5) // 2)
    z1_3 = Fraction((1 - eta3) // 2)

    d2, d3, d4 = Jet13.var(x_ivs[0], 0), Jet13.var(x_ivs[1], 1), Jet13.var(x_ivs[2], 2)
    m21, m31, m32 = Jet13.var(x_ivs[3], 3), Jet13.var(x_ivs[4], 4), Jet13.var(x_ivs[5], 5)
    m41, m42, m43 = Jet13.var(x_ivs[6], 6), Jet13.var(x_ivs[7], 7), Jet13.var(x_ivs[8], 8)
    m51, m52, m53, m54 = (
        Jet13.var(x_ivs[9], 9), Jet13.var(x_ivs[10], 10),
        Jet13.var(x_ivs[11], 11), Jet13.var(x_ivs[12], 12),
    )

    f2 = Fraction(1) + m21.sq() / d2
    f3 = Fraction(1) + (m31.sq() + d2 * m32.sq()) / d3
    f4 = Fraction(1) + (m41.sq() + d2 * m42.sq() + d3 * m43.sq()) / d4
    delta4 = f2 * f3 * f4

    n5 = m51.sq() + d2 * m52.sq() + d3 * m53.sq() + d4 * m54.sq()

    # D1: k=1, z=(z1_5, 1, 0, 0, 1)
    c1 = z1_5 + m21 + m51
    c2 = Fraction(1) + m52
    D1 = (Fraction(1) - c1.sq()) - d2 * c2.sq() - d3 * m53.sq() - d4 * m54.sq()

    # D2: k=2, z=(0, 1, 1, 0, 1)
    c2_2 = Fraction(1) + m32 + m52
    c3_2 = Fraction(1) + m53
    D2 = d2 * (Fraction(1) - c2_2.sq()) - d3 * c3_2.sq() - d4 * m54.sq()

    # D3a: k=3, z=(0, 0, 0, 0, 1)
    D3a = d3 * (Fraction(1) - m53.sq()) - d4 * m54.sq()

    # D3b: k=3, z=(0, 0, 1, 1, 1)
    c3_b = Fraction(1) + m43 + m53
    c4_b = Fraction(1) + m54
    D3b = d3 * (Fraction(1) - c3_b.sq()) - d4 * c4_b.sq()

    A_eta = w_a[0] * D1 + w_a[1] * D2 + w_a[2] * D3a + w_a[3] * D3b

    # g1 = Q1(z1_3, 1, 1, 0, 0) - 1
    g1 = (z1_3 + m21 + m31).sq() + d2 * (Fraction(1) + m32).sq() + d3 - Fraction(1)
    # g2 = Q2(0, 1, 1, 1, 0) - d2
    g2 = d2 * (Fraction(1) + m32 + m42).sq() + d3 * (Fraction(1) + m43).sq() + d4 - d2

    # Group as delta4 * n5 + (delta4 - target) * A_eta to minimize interval wrapping
    H = delta4 * n5 + (delta4 - target) * A_eta + Fraction(4375, 1024) * g1 + Fraction(39375, 16384) * g2
    return H


def verify_rule_algebraic_identities() -> None:
    """
    Verify exact algebraic identities underlying PR, M3_lb, conv, mono, psi9+, psi13:
      - h(d4, R) continuity & crossing identity: d4 - (2*d4 - R)^2/(4*d4) == R - R^2/(4*d4)
      - PR P-term identity: d4*(1 - b^2) - (d4_lo + b_lo^2*(d4_hi - d4_lo) - d4_hi*b^2)
                            == (d4 - d4_lo)*(1 - b_lo^2) + (b^2 - b_lo^2)*(d4_hi - d4) >= 0
      - PR interior crossing identity: P - D4*((D4+P-R)/(2*D4))^2 == (4*D4*P - (D4+P-R)^2)/(4*D4)
      - PR crossing equality: P - D4*b*^2 == R - D4*(1-b*)^2
      - Gate C linear cancellation: 1/3*(d3*(1-c3^2) - d4*(1+m54)^2) + 2/3*(d4*(1-m54^2))
                                    == 1/3*d3*(1-c3^2) + d4*(4/9 - (m54 + 1/3)^2)
      - Synthetic unit test of opcode 0x14 (vecU) so all 10 opcodes are exercised.
    """
    # 1. PR P-term polynomial identity in (d4, d4_lo, d4_hi, b, b_lo)
    n = 5
    d4, d4_lo, d4_hi, b, b_lo = [Poly.var(n, i) for i in range(5)]
    lhs_p = d4 * (Fraction(1) - b * b) - (d4_lo + b_lo * b_lo * (d4_hi - d4_lo) - d4_hi * b * b)
    rhs_p = (d4 - d4_lo) * (Fraction(1) - b_lo * b_lo) + (b * b - b_lo * b_lo) * (d4_hi - d4)
    assert (lhs_p - rhs_p).is_zero(), "PR P-term polynomial identity failed"

    # 2. PR crossing equality & formula in (D4, P, R) after clearing 4*D4
    D4, P, R = [Poly.var(3, i) for i in range(3)]
    num_b = D4 + P - R  # b* = num_b / (2*D4)
    # 4*D4 * (P - D4*b*^2) = 4*D4*P - num_b^2
    # 4*D4 * (R - D4*(1 - b*)^2) = 4*D4*R - (2*D4 - num_b)^2
    e1 = Fraction(4) * D4 * P - num_b * num_b
    e2 = Fraction(4) * D4 * R - (Fraction(2) * D4 - num_b) * (Fraction(2) * D4 - num_b)
    assert (e1 - e2).is_zero(), "PR crossing equality failed"

    # 3. h(d4, R) identity: 4*d4*(d4 - (2*d4 - R)^2/(4*d4)) == 4*d4*R - R^2
    d4p, Rp = Poly.var(2, 0), Poly.var(2, 1)
    h1 = Fraction(4) * d4p * d4p - (Fraction(2) * d4p - Rp) * (Fraction(2) * d4p - Rp)
    h2 = Fraction(4) * d4p * Rp - Rp * Rp
    assert (h1 - h2).is_zero(), "h(d4, R) identity failed"

    # 4. Gate C convex-combination linear cancellation in (d3, d4, c3, dm54)
    d3g, d4g, c3g, dm54g = [Poly.var(4, i) for i in range(4)]
    m54g = -Fraction(1, 3) + dm54g
    lhs_c = Fraction(1, 3) * (d3g * (Fraction(1) - c3g * c3g) - d4g * (Fraction(1) + m54g) * (Fraction(1) + m54g)) + Fraction(2, 3) * d4g * (Fraction(1) - m54g * m54g)
    rhs_c = Fraction(1, 3) * d3g * (Fraction(1) - c3g * c3g) + d4g * (Fraction(4, 9) - dm54g * dm54g)
    assert (lhs_c - rhs_c).is_zero(), "Gate C linear cancellation identity failed"

    # 5. Synthetic exact unit test of opcode 0x14 (vecU) with k=4, z=(0,0,0,0,1) on a clean box
    lo_u = [Q_GRID, Q_GRID, Q_GRID, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    hi_u = [Q_GRID, Q_GRID, Q_GRID, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    assert verify_leaf_exact_fraction(0x14, (4, (0, 0, 0, 0, 1)), True, lo_u, hi_u, Q_GRID, T5_EXACT, 1)
    assert not verify_leaf_exact_fraction(0x14, (4, (0, 0, 0, 0, 0)), True, lo_u, hi_u, Q_GRID, T5_EXACT, 1)

    print("[PASS] Algebraic identities verified for PR, M3_lb/h, Gate C cancellation, and opcode 0x14 unit test")


def verify_lag_8copy_stationarity(w_a=None) -> None:
    """Verify exact KKT stationarity of H_eta at all 8 unimodular copies p*(eta)."""
    for eta in range(8):
        eta3 = 1 if (eta & 4) else -1
        eta4 = 1 if (eta & 2) else -1
        eta5 = 1 if (eta & 1) else -1
        pt = [
            Fraction(4, 5), Fraction(4, 5), Fraction(3, 5),
            -Fraction(1, 2), Fraction(eta3, 2), -Fraction(1, 2),
            Fraction(eta4, 2), -Fraction(1, 2), -Fraction(1, 2),
            Fraction(eta5, 2), -Fraction(1, 2), -Fraction(1, 2), -Fraction(1, 3),
        ]
        ivs = [Iv(v) for v in pt]
        H = eval_H_eta_jet(ivs, eta, T5_EXACT, w_a=w_a)
        assert H.v.lo == 0 and H.v.hi == 0, f"H_{eta}(p*) != 0: {H.v.lo}"
        # Interior variables d2(0), d3(1), d4(2), m54(12): exact 0 partial derivative
        for idx in (0, 1, 2, 12):
            assert H.g[idx].lo == 0 and H.g[idx].hi == 0, (
                f"Nonzero interior partial dH_{eta}/dx_{idx} = {H.g[idx].lo}"
            )
        # Boundary variables: at -1/2 inward is +, so dH/dx <= 0; at +1/2 inward is -, so dH/dx >= 0
        for idx in (3, 4, 5, 6, 7, 8, 9, 10, 11):
            gval = H.g[idx].lo
            if pt[idx] == -Fraction(1, 2):
                assert gval <= 0, f"Wrong boundary sign at idx {idx} (-1/2): {gval}"
            else:
                assert gval >= 0, f"Wrong boundary sign at idx {idx} (+1/2): {gval}"
    print("[PASS] Opcode 0x17 (lag): exact H_eta(p*)=0 and KKT stationarity verified on all 8 copies")


# =============================================================================
# 5. COMPLETE EXACT FRACTION LEAF VERIFIER (ALL 10 LEAF OPCODES)
# =============================================================================

HKZ4_CONSTRAINTS = [
    (3, (0, 0, 0, 1)),
    (2, (0, 0, 1, 0)),
    (2, (0, 0, 0, 1)),
    (2, (0, 0, 1, 1)),
    (2, (0, 1, 1, 1)),
    (1, (0, 1, 0, 0)),
    (1, (0, 0, 1, 0)),
    (1, (0, 1, 1, 0)),
    (1, (1, 1, 1, 0)),
    (1, (-1, -1, 0, 1)),
    (1, (0, -1, 0, 1)),
    (1, (0, 0, 0, 1)),
    (1, (0, 1, 0, 1)),
    (1, (1, 1, 0, 1)),
    (1, (-1, -1, 1, 1)),
    (1, (0, -1, 1, 1)),
    (1, (-1, 0, 1, 1)),
    (1, (0, 0, 1, 1)),
    (1, (1, 0, 1, 1)),
    (1, (0, 1, 1, 1)),
    (1, (1, 1, 1, 1)),
]

# Lower-triangular mu(i, j) (1-indexed 1 <= j < i <= 5) -> box coordinate index
MU_IDX = {
    (2, 1): 3,
    (3, 1): 4, (3, 2): 5,
    (4, 1): 6, (4, 2): 7, (4, 3): 8,
    (5, 1): 9, (5, 2): 10, (5, 3): 11, (5, 4): 12,
}


def box_frac(lo_int: list, hi_int: list, q: int) -> tuple:
    return (
        [Fraction(v, q) for v in lo_int],
        [Fraction(v, q) for v in hi_int],
    )


def delta4_sbar(d2: Fraction, d3: Fraction, d4: Fraction, s_hi: dict, s43_override: Fraction = None) -> Fraction:
    s43 = s_hi[(4, 3)] if s43_override is None else s43_override
    f2 = Fraction(1) + s_hi[(2, 1)] / d2
    f3 = Fraction(1) + (s_hi[(3, 1)] + d2 * s_hi[(3, 2)]) / d3
    f4 = Fraction(1) + (s_hi[(4, 1)] + d2 * s_hi[(4, 2)] + d3 * s43) / d4
    return f2 * f3 * f4


def compute_delta4_bar(lo: list, hi: list, s_hi: dict) -> Fraction:
    best = Fraction(0)
    for d2 in (lo[0], hi[0]):
        for d3 in (lo[1], hi[1]):
            v = delta4_sbar(d2, d3, lo[2], s_hi)
            if v > best:
                best = v
    return best if best < D4_EXACT else D4_EXACT


def h_func(d4: Fraction, R: Fraction) -> Fraction:
    if R <= d4:
        return Fraction(3, 4) * d4
    if R >= Fraction(2) * d4:
        return d4
    return R - (R * R) / (Fraction(4) * d4)


def eval_psi_bar(lo: list, hi: list, s5_hi: tuple, d5_extra: Fraction) -> Fraction:
    """Exact Fraction evaluation of Psi_bar from CERT_FORMAT.md Sec 3.2."""
    d2_lo, d2_hi = lo[0], hi[0]
    d3_lo, d3_hi = lo[1], hi[1]
    d4_lo, d4_hi = lo[2], hi[2]
    assert d2_lo > 0 and d3_lo > 0 and d4_lo > 0

    s_hi = {}
    s_lo = {}
    for (i, j), idx in MU_IDX.items():
        if i <= 4:
            s_hi[(i, j)] = interval_sq_max(lo[idx], hi[idx])
            s_lo[(i, j)] = interval_sq_min(lo[idx], hi[idx])

    s51, s52, s53, s54 = s5_hi
    d4_bar = compute_delta4_bar(lo, hi, s_hi)

    # M_3^lb (if 4*d4_hi < 3*d3_lo, box is strictly KZ-infeasible -> return 0)
    if Fraction(4) * d4_hi < Fraction(3) * d3_lo:
        return Fraction(0)

    a_lo = -hi[8] if hi[8] < 0 else (lo[8] if lo[8] > 0 else Fraction(0))
    assert a_lo >= 0 and a_lo <= Fraction(1, 2)
    half_minus_a = Fraction(1, 2) - a_lo
    A = h_func(d4_lo, d3_lo * (Fraction(1) - half_minus_a * half_minus_a))
    one_minus_a = Fraction(1) - a_lo
    B_raw = d3_lo * (Fraction(1) - (one_minus_a * one_minus_a) / Fraction(4)) - Fraction(1, 4) * d4_hi
    B = B_raw if B_raw > 0 else Fraction(0)
    u2_arg = Fraction(1) - d4_hi / d3_lo
    u2_min = floor_sqrt_frac(u2_arg, shift=40) if u2_arg > 0 else Fraction(0)
    c_arg = one_minus_a - u2_min
    if c_arg < 0:
        c_arg = Fraction(0)
    C = h_func(d4_lo, d3_lo * (Fraction(1) - c_arg * c_arg))
    m3_lb = min(A, B, C)

    m_lo = max(
        Fraction(1, 2) * d2_lo,
        Fraction(2, 3) * d3_lo,
        Fraction(3, 4) * d4_lo,
        m3_lb,
        (Fraction(1) - s54) * d4_lo,
        d5_extra,
    )
    assert m_lo > 0

    def N5(d2, d3, d4):
        return s51 + d2 * s52 + d3 * s53 + d4 * s54

    # Branch 1 (U1)
    u1_candidates = []
    # D in {1/2 d2, 2/3 d3, m_lo}
    for mode in (0, 1, 2):
        mx = Fraction(0)
        for d2 in (d2_lo, d2_hi):
            for d3 in (d3_lo, d3_hi):
                for d4 in (d4_lo, d4_hi):
                    D = Fraction(1, 2) * d2 if mode == 0 else (Fraction(2, 3) * d3 if mode == 1 else m_lo)
                    val = delta4_sbar(d2, d3, d4, s_hi) * (Fraction(1) + N5(d2, d3, d4) / D)
                    if val > mx:
                        mx = val
        u1_candidates.append(mx)
    # D = (1 - s54) * d4_lo (4 corners)
    mx = Fraction(0)
    D4_s54 = (Fraction(1) - s54) * d4_lo
    for d2 in (d2_lo, d2_hi):
        for d3 in (d3_lo, d3_hi):
            val = delta4_sbar(d2, d3, d4_lo, s_hi) * (Fraction(1) + N5(d2, d3, d4_lo) / D4_s54)
            if val > mx:
                mx = val
    u1_candidates.append(mx)
    # d4_bar * (1 + N5(hi) / m_lo)
    u1_candidates.append(d4_bar * (Fraction(1) + N5(d2_hi, d3_hi, d4_hi) / m_lo))
    U1 = min(u1_candidates)

    # Branch 2 (U2)
    def A2(d2, d3, s43):
        f2 = Fraction(1) + s_hi[(2, 1)] / d2
        f3 = Fraction(1) + (s_hi[(3, 1)] + d2 * s_hi[(3, 2)]) / d3
        return D3_EXACT * f2 * f3 * (Fraction(1) + (s_hi[(4, 1)] + d2 * s_hi[(4, 2)]) / (d4_lo + d3 * s43))

    u2_candidates = []
    for mode in (0, 1, 2, 3):
        mx = Fraction(0)
        for d2 in (d2_lo, d2_hi):
            for d3 in (d3_lo, d3_hi):
                for s43 in (s_lo[(4, 3)], s_hi[(4, 3)]):
                    if mode == 0:
                        D = Fraction(1, 2) * d2
                    elif mode == 1:
                        D = Fraction(2, 3) * d3
                    elif mode == 2:
                        D = D4_s54
                    else:
                        D = m_lo
                    val = A2(d2, d3, s43) + delta4_sbar(d2, d3, d4_lo, s_hi, s43_override=s43) * (s51 + d2 * s52) / D
                    if val > mx:
                        mx = val
        u2_candidates.append(mx)

    a2_max_d2 = max(A2(d2_lo, d3_lo, s_lo[(4, 3)]), A2(d2_hi, d3_lo, s_lo[(4, 3)]))
    a2_d3sq = Fraction(625, 144) * (Fraction(1) + (s_hi[(4, 1)] + d2_hi * s_hi[(4, 2)]) / (d4_lo + d3_lo * s_lo[(4, 3)]))
    u2_candidates.append(min(a2_max_d2, a2_d3sq) + d4_bar * (s51 + d2_hi * s52) / m_lo)
    U2 = min(u2_candidates)

    # Branch 3 (U3)
    U3 = (
        D4_EXACT
        * (Fraction(1) + s_hi[(2, 1)] / d2_lo)
        * (Fraction(1) + s_hi[(3, 1)] / (d3_lo + d2_lo * s_lo[(3, 2)]))
        * (Fraction(1) + s_hi[(4, 1)] / (d4_lo + d2_lo * s_lo[(4, 2)] + d3_lo * s_lo[(4, 3)]))
        + d4_bar * s51 / m_lo
    )
    return min(U1, U2, U3)


def c_sq_bar_vec5(lo: list, hi: list, k: int, z: tuple, max_m: int = 4) -> dict:
    """Compute exact upper bound c_m^2_bar for m in k..max_m."""
    assert 1 <= k <= 4
    for m in range(1, k):
        assert z[m - 1] == 0, f"vec5 nonzero below level k={k}: z={z}"
    out = {}
    for m in range(k, max_m + 1):
        c_lo = Fraction(z[m - 1])
        c_hi = Fraction(z[m - 1])
        for i in range(m + 1, 6):
            zi = z[i - 1]
            if zi != 0:
                idx = MU_IDX[(i, m)]
                if zi > 0:
                    c_lo += Fraction(zi) * lo[idx]
                    c_hi += Fraction(zi) * hi[idx]
                else:
                    c_lo += Fraction(zi) * hi[idx]
                    c_hi += Fraction(zi) * lo[idx]
        out[m] = interval_sq_max(c_lo, c_hi)
    return out


def verify_leaf_exact_fraction(
    op: int, payload, is_13d: bool, lo_int: list, hi_int: list,
    q: int, target: Fraction, local_amp: int,
) -> bool:
    """Exact pure-Fraction verification of a single leaf against CERT_FORMAT.md."""
    lo, hi = box_frac(lo_int, hi_int, q)

    if op == 0x10:
        w = payload
        if w == -1:
            return (
                Fraction(4) * hi[0] < Fraction(3)
                or Fraction(3) * hi[1] < Fraction(2)
                or Fraction(2) * hi[2] < Fraction(1)
                or Fraction(4) * hi[1] < Fraction(3) * lo[0]
                or Fraction(4) * hi[2] < Fraction(3) * lo[1]
                or Fraction(3) * hi[2] < Fraction(2) * lo[0]
            )
        if not (0 <= w <= 20):
            return False
        f, z4 = HKZ4_CONSTRAINTS[w]
        d_lo = [None, Fraction(1), lo[0], lo[1], lo[2]]
        d_hi = [None, Fraction(1), hi[0], hi[1], hi[2]]
        total = Fraction(0)
        for j in range(f, 5):
            c_lo = Fraction(z4[j - 1])
            c_hi = Fraction(z4[j - 1])
            for k_i in range(j + 1, 5):
                zk = z4[k_i - 1]
                if zk != 0:
                    idx = MU_IDX[(k_i, j)]
                    if zk > 0:
                        c_lo += Fraction(zk) * lo[idx]
                        c_hi += Fraction(zk) * hi[idx]
                    else:
                        c_lo += Fraction(zk) * hi[idx]
                        c_hi += Fraction(zk) * lo[idx]
            csq = interval_sq_max(c_lo, c_hi)
            if j == f:
                diff = csq - Fraction(1)
                total += (d_hi[f] if diff >= 0 else d_lo[f]) * diff
            else:
                total += d_hi[j] * csq
        return total < 0

    if op == 0x11:
        assert not is_13d
        s5 = (Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4))
        return eval_psi_bar(lo, hi, s5, Fraction(0)) < target

    if op == 0x12:
        assert is_13d
        s5 = tuple(interval_sq_max(lo[9 + i], hi[9 + i]) for i in range(4))
        return eval_psi_bar(lo, hi, s5, Fraction(0)) < target

    if op == 0x13:
        assert is_13d
        k, z = payload
        if not (1 <= k <= 4 and z[4] == 1 and all(z[m] == 0 for m in range(k - 1))):
            return False
        s_hi = {(i, j): interval_sq_max(lo[idx], hi[idx]) for (i, j), idx in MU_IDX.items() if i <= 4}
        d4_bar = compute_delta4_bar(lo, hi, s_hi)
        if not (d4_bar < target):
            return False
        t_eff = target / d4_bar - Fraction(1)
        if not (t_eff > 0):
            return False
        csq = c_sq_bar_vec5(lo, hi, k, z, max_m=4)
        s5 = [None] + [interval_sq_max(lo[9 + i], hi[9 + i]) for i in range(4)]
        d_lo = [None, Fraction(1), lo[0], lo[1], lo[2]]
        d_hi = [None, Fraction(1), hi[0], hi[1], hi[2]]
        total = Fraction(0)
        for m in range(1, 5):
            cm = s5[m]
            if m == k:
                cm += t_eff * (csq[m] - Fraction(1))
            elif m > k:
                cm += t_eff * csq[m]
            total += cm * (d_hi[m] if cm >= 0 else d_lo[m])
        return total < 0

    if op == 0x14:
        assert is_13d
        k, z = payload
        if not (1 <= k <= 4 and z[4] >= 1 and all(z[m] == 0 for m in range(k - 1))):
            return False
        csq = c_sq_bar_vec5(lo, hi, k, z, max_m=4)
        if not (csq[k] < Fraction(1)):
            return False
        d_lo = [None, Fraction(1), lo[0], lo[1], lo[2]]
        d_hi = [None, Fraction(1), hi[0], hi[1], hi[2]]
        d_min = d_lo[k] * (Fraction(1) - csq[k]) - sum(d_hi[m] * csq[m] for m in range(k + 1, 5))
        if not (d_min > 0):
            return False
        d5_lb = d_min / Fraction(z[4] * z[4])
        s5 = tuple(interval_sq_max(lo[9 + i], hi[9 + i]) for i in range(4))
        return eval_psi_bar(lo, hi, s5, d5_lb) < target

    if op == 0x15:
        assert is_13d
        k, z = payload
        if not (1 <= k <= 4 and z[4] >= 1 and all(z[m] == 0 for m in range(k - 1))):
            return False
        csq = c_sq_bar_vec5(lo, hi, k, z, max_m=4)
        if not (csq[k] < Fraction(1)):
            return False
        d_lo = [None, Fraction(1), lo[0], lo[1], lo[2]]
        d_hi = [None, Fraction(1), hi[0], hi[1], hi[2]]
        d_min = d_lo[k] * (Fraction(1) - csq[k]) - sum(d_hi[m] * csq[m] for m in range(k + 1, 5))
        if not (d_min > 0):
            return False
        s_hi = {(i, j): interval_sq_max(lo[idx], hi[idx]) for (i, j), idx in MU_IDX.items() if i <= 4}
        s5 = [interval_sq_max(lo[9 + i], hi[9 + i]) for i in range(4)]
        z5sq = Fraction(z[4] * z[4])
        for d2 in (lo[0], hi[0]):
            for d3 in (lo[1], hi[1]):
                for d4 in (lo[2], hi[2]):
                    dv = [None, Fraction(1), d2, d3, d4]
                    denom = dv[k] * (Fraction(1) - csq[k]) - sum(dv[m] * csq[m] for m in range(k + 1, 5))
                    assert denom >= d_min > 0
                    num = z5sq * (s5[0] + d2 * s5[1] + d3 * s5[2] + d4 * s5[3])
                    val = delta4_sbar(d2, d3, d4, s_hi) * (Fraction(1) + num / denom)
                    if not (val < target):
                        return False
        return True

    if op == 0x16:
        assert is_13d
        (kP, zP), (kR, zR) = payload
        if not (1 <= kP <= 4 and zP[4] == 1 and zP[3] == 0 and all(zP[m] == 0 for m in range(kP - 1))):
            return False
        if not (1 <= kR <= 3 and zR[4] == 1 and zR[3] == 1 and all(zR[m] == 0 for m in range(kR - 1))):
            return False
        b_lo = -hi[12]
        b_hi = -lo[12]
        if not (Fraction(0) <= b_lo <= b_hi <= Fraction(1, 2)):
            return False
        d_lo = [None, Fraction(1), lo[0], lo[1], lo[2]]
        d_hi = [None, Fraction(1), hi[0], hi[1], hi[2]]
        D4 = hi[2]
        if kP <= 3:
            csqP = c_sq_bar_vec5(lo, hi, kP, zP, max_m=3)
            p_raw = d_lo[kP] * (Fraction(1) - csqP[kP]) - sum(d_hi[m] * csqP[m] for m in range(kP + 1, 4))
            P_vec = p_raw if p_raw > 0 else Fraction(0)
        else:
            P_vec = Fraction(0)
        P_base = lo[2] + b_lo * b_lo * (hi[2] - lo[2])
        P = P_vec if P_vec > P_base else P_base

        csqR = c_sq_bar_vec5(lo, hi, kR, zR, max_m=3)
        R = d_lo[kR] * (Fraction(1) - csqR[kR]) - sum(d_hi[m] * csqR[m] for m in range(kR + 1, 4))
        if not (R > 0):
            return False

        b_star = (D4 + P - R) / (Fraction(2) * D4)
        b_mid = b_lo if b_star < b_lo else (b_hi if b_star > b_hi else b_star)

        def d5_pr(b: Fraction) -> Fraction:
            v1 = P - D4 * b * b
            v2 = R - D4 * (Fraction(1) - b) * (Fraction(1) - b)
            return v1 if v1 >= v2 else v2

        d5_mid = d5_pr(b_mid)
        if not (d5_mid > 0):
            return False
        d5_bhi = d5_pr(b_hi)
        assert d5_bhi >= d5_mid > 0

        # Check (a): 4 corners quasiconvex bound
        s_hi = {(i, j): interval_sq_max(lo[idx], hi[idx]) for (i, j), idx in MU_IDX.items() if i <= 4}
        s51, s52, s53, s54 = (interval_sq_max(lo[9 + i], hi[9 + i]) for i in range(4))
        ok_a = True
        for d2 in (lo[0], hi[0]):
            for d3 in (lo[1], hi[1]):
                S = s51 + d2 * s52 + d3 * s53
                r_mid = (S + D4 * b_mid * b_mid) / d5_mid
                r_hi = (S + D4 * b_hi * b_hi) / d5_bhi
                rmax = r_mid if r_mid >= r_hi else r_hi
                val = delta4_sbar(d2, d3, lo[2], s_hi) * (Fraction(1) + rmax)
                if not (val < target):
                    ok_a = False
                    break
            if not ok_a:
                break
        if ok_a:
            return True
        # Check (b): coupled bound with d5_mid
        return eval_psi_bar(lo, hi, (s51, s52, s53, s54), d5_mid) < target

    if op == 0x17:
        assert is_13d
        eta = payload
        if not (0 <= eta <= 7):
            return False
        s_hi = {(i, j): interval_sq_max(lo[idx], hi[idx]) for (i, j), idx in MU_IDX.items() if i <= 4}
        d4_bar = compute_delta4_bar(lo, hi, s_hi)
        if not (d4_bar < target):
            return False
        x_ivs = [Iv(lo[i], hi[i]) for i in range(13)]
        H_box = eval_H_eta_jet(x_ivs, eta, target)
        x0 = []
        for i in range(13):
            if H_box.g[i].lo >= 0:
                x0.append(hi[i])
            elif H_box.g[i].hi <= 0:
                x0.append(lo[i])
            else:
                # exact integer grid midpoint matches CERT_FORMAT.md
                mid_int = lo_int[i] + (hi_int[i] - lo_int[i]) // 2
                x0.append(Fraction(mid_int, q))
        H_x0 = eval_H_eta_jet([Iv(v) for v in x0], eta, target)
        assert H_x0.v.lo == H_x0.v.hi
        ub = H_x0.v.hi
        for i in range(13):
            e1 = H_box.g[i].hi * (hi[i] - x0[i])
            e2 = (-H_box.g[i].lo) * (x0[i] - lo[i])
            ub += max(Fraction(0), e1, e2)
        return ub < 0

    if op == 0x18:
        if local_amp != 1 or target < T5_EXACT:
            return False
        copy4 = payload
        if not (0 <= copy4 <= 3):
            return False
        e3 = (copy4 & 2) != 0
        e4 = (copy4 & 1) != 0
        bounds9 = [
            (Fraction(187, 240), Fraction(197, 240)),
            (Fraction(187, 240), Fraction(197, 240)),
            (Fraction(139, 240), Fraction(149, 240)),
            (-Fraction(1, 2), -Fraction(1, 4)),
            (Fraction(1, 4), Fraction(1, 2)) if e3 else (-Fraction(1, 2), -Fraction(1, 4)),
            (-Fraction(1, 2), -Fraction(7, 16)),
            (Fraction(1, 4), Fraction(1, 2)) if e4 else (-Fraction(1, 2), -Fraction(1, 4)),
            (-Fraction(1, 2), -Fraction(7, 16)),
            (-Fraction(1, 2), -Fraction(7, 16)),
        ]
        for i in range(9):
            if not (bounds9[i][0] <= lo[i] and hi[i] <= bounds9[i][1]):
                return False
        return True

    if op == 0x19:
        assert is_13d
        if local_amp != 1 or target < T5_EXACT:
            return False
        box_id = payload
        if not (0 <= box_id <= 23):
            return False
        bi = box_id // 8
        e3 = (box_id & 4) != 0
        e4 = (box_id & 2) != 0
        s53 = (box_id & 1) != 0
        specs = [
            # bi=0: B13_WideD
            ((Fraction(91, 120), Fraction(101, 120)), (Fraction(67, 120), Fraction(77, 120)),
             Fraction(1, 4), Fraction(1, 16), Fraction(1, 8), Fraction(1, 8),
             (Fraction(-19, 48), Fraction(-13, 48))),
            # bi=1: B13_WideC
            ((Fraction(123, 160), Fraction(133, 160)), (Fraction(91, 160), Fraction(101, 160)),
             Fraction(1, 4), Fraction(1, 16), Fraction(1, 8), Fraction(1, 4),
             (Fraction(-19, 48), Fraction(-13, 48))),
            # bi=2: B13_Isotropic_1_20
            ((Fraction(3, 4), Fraction(17, 20)), (Fraction(11, 20), Fraction(13, 20)),
             Fraction(1, 20), Fraction(1, 20), Fraction(1, 20), Fraction(1, 20),
             (Fraction(-23, 60), Fraction(-17, 60))),
        ]
        d23, d4b, r1, r2, r43, r53, m54b = specs[bi]
        half = Fraction(1, 2)
        bounds13 = [
            d23, d23, d4b,
            (-half, -half + r1),
            (half - r1, half) if e3 else (-half, -half + r1),
            (-half, -half + r2),
            (half - r1, half) if e4 else (-half, -half + r1),
            (-half, -half + r2),
            (-half, -half + r43),
            (-half, half),
            (-half, half),
            (half - r53, half) if s53 else (-half, -half + r53),
            m54b,
        ]
        for i in range(13):
            if not (bounds13[i][0] <= lo[i] and hi[i] <= bounds13[i][1]):
                return False
        return True

    return False


# =============================================================================
# 6. BINARY CERTIFICATE PARSER & STRATIFIED EXACT FRACTION REPLAY
# =============================================================================

def root_orthant_box(s: int, q: int) -> tuple:
    assert 0 <= s <= 7
    h = q // 2
    s1 = (s & 4) != 0
    s2 = (s & 2) != 0
    s3 = (s & 1) != 0
    lo = [
        (3 * q) // 4,
        (2 * q) // 3,
        q // 2,
        -h,
        0 if s1 else -h,
        -h,
        0 if s2 else -h,
        0 if s3 else -h,
        -h,
    ]
    hi = [
        2 * q,
        2 * q,
        2 * q,
        0,
        h if s1 else 0,
        0,
        h if s2 else 0,
        h if s3 else 0,
        0,
    ]
    return lo, hi


def parse_manifest(manifest_path: Path) -> dict:
    lines = [ln.strip() for ln in manifest_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert lines[0] == "EXACT_D5_CERT_V1", f"Bad header: {lines[0]}"
    meta = {}
    shards = {}
    for ln in lines[1:]:
        parts = ln.split()
        if parts[0] == "SHARD":
            sid = int(parts[1])
            assert parts[2] == "ORTH" and parts[4] == "DEP"
            orth = int(parts[3])
            dep = int(parts[5])
            coords = [int(x) for x in parts[6:]]
            assert len(coords) == 18
            lo = [coords[2 * i] for i in range(9)]
            hi = [coords[2 * i + 1] for i in range(9)]
            shards[sid] = (orth, dep, lo, hi)
        else:
            meta[parts[0]] = parts[1]
    t_num, t_den = meta["TARGET"].split("/")
    return {
        "Q": int(meta["Q"]),
        "P_SHIFT": int(meta["P_SHIFT"]),
        "TARGET": Fraction(int(t_num), int(t_den)),
        "LOCAL_AMP": int(meta["LOCAL_AMP"]),
        "PRE_SPLIT_DEPTH": int(meta["PRE_SPLIT_DEPTH"]),
        "ROOT_TREE_BYTES": int(meta["ROOT_TREE_BYTES"]),
        "SHARDS": int(meta["SHARDS"]),
        "manifest_shards": shards,
    }


def walk_tree_stream(
    buf: bytes, is_root: bool, init_boxes: list, q: int,
    on_leaf=None, on_shard=None,
) -> dict:
    """
    Iterative exact preorder traversal of root_tree.bin or shard_*.bin.
    Enforces every structural, mode, coordinate, midpoint, and EOF invariant.
    """
    pos = 0
    n = len(buf)
    h = q // 2
    counts = {op: 0 for op in (0x01, 0x02, 0x03, 0x04, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19)}

    def read_u8():
        nonlocal pos
        if pos >= n:
            raise ValueError("Unexpected EOF reading u8")
        v = buf[pos]
        pos += 1
        return v

    def read_i8():
        v = read_u8()
        return v - 256 if v >= 128 else v

    def read_u32():
        nonlocal pos
        if pos + 4 > n:
            raise ValueError("Unexpected EOF reading u32")
        v = struct.unpack_from("<I", buf, pos)[0]
        pos += 4
        return v

    def read_vec5():
        k = read_u8()
        z = tuple(read_i8() for _ in range(5))
        return (k, z)

    for root_lo, root_hi in init_boxes:
        # Stack entries: (is_13d, lo_list, hi_list)
        stack = [(False, list(root_lo), list(root_hi))]
        while stack:
            is_13d, lo, hi = stack.pop()
            op = read_u8()
            if op not in counts:
                raise ValueError(f"Unknown opcode 0x{op:02x} at byte {pos - 1}")
            counts[op] += 1

            if is_root and op not in (0x01, 0x04, 0x10, 0x11, 0x18):
                raise ValueError(f"Disallowed opcode 0x{op:02x} in root_tree.bin")
            if (not is_root) and op == 0x04:
                raise ValueError("SHARD_REF (0x04) disallowed inside shard")

            if op == 0x01:
                if is_13d:
                    raise ValueError("SPLIT_9D in 13D mode")
                c = read_u8()
                if not (0 <= c <= 8):
                    raise ValueError(f"SPLIT_9D invalid coord {c}")
                if hi[c] - lo[c] < 2:
                    raise ValueError(f"SPLIT_9D width < 2 on coord {c}")
                m = lo[c] + (hi[c] - lo[c]) // 2
                lo_r, hi_r = lo[:], hi[:]
                lo_r[c] = m
                lo_l, hi_l = lo[:], hi[:]
                hi_l[c] = m
                # Preorder: Left first, then Right -> push Right then Left
                stack.append((False, lo_r, hi_r))
                stack.append((False, lo_l, hi_l))
            elif op == 0x02:
                if is_13d:
                    raise ValueError("LIFT_9D_TO_13D in 13D mode")
                lo13 = lo + [-h, -h, -h, -h]
                hi13 = hi + [h, h, h, 0]
                stack.append((True, lo13, hi13))
            elif op == 0x03:
                if not is_13d:
                    raise ValueError("SPLIT_13D in 9D mode")
                c = read_u8()
                if not (0 <= c <= 12):
                    raise ValueError(f"SPLIT_13D invalid coord {c}")
                if hi[c] - lo[c] < 2:
                    raise ValueError(f"SPLIT_13D width < 2 on coord {c}")
                m = lo[c] + (hi[c] - lo[c]) // 2
                lo_r, hi_r = lo[:], hi[:]
                lo_r[c] = m
                lo_l, hi_l = lo[:], hi[:]
                hi_l[c] = m
                stack.append((True, lo_r, hi_r))
                stack.append((True, lo_l, hi_l))
            elif op == 0x04:
                if is_13d:
                    raise ValueError("SHARD_REF in 13D mode")
                sid = read_u32()
                if on_shard is not None:
                    on_shard(sid, lo, hi)
            elif op == 0x10:
                payload = read_i8()
                if on_leaf is not None:
                    on_leaf(op, payload, is_13d, lo, hi)
            elif op in (0x11, 0x12):
                if op == 0x11 and is_13d:
                    raise ValueError("LEAF_PSI9PLUS in 13D mode")
                if op == 0x12 and not is_13d:
                    raise ValueError("LEAF_PSI13_FAST in 9D mode")
                if on_leaf is not None:
                    on_leaf(op, None, is_13d, lo, hi)
            elif op in (0x13, 0x14, 0x15):
                if not is_13d:
                    raise ValueError(f"13D opcode 0x{op:02x} in 9D mode")
                payload = read_vec5()
                if on_leaf is not None:
                    on_leaf(op, payload, is_13d, lo, hi)
            elif op == 0x16:
                if not is_13d:
                    raise ValueError("LEAF_OBJ_13D_PR in 9D mode")
                payload = (read_vec5(), read_vec5())
                if on_leaf is not None:
                    on_leaf(op, payload, is_13d, lo, hi)
            elif op in (0x17, 0x18, 0x19):
                if op in (0x17, 0x19) and not is_13d:
                    raise ValueError(f"13D opcode 0x{op:02x} in 9D mode")
                payload = read_u8()
                if on_leaf is not None:
                    on_leaf(op, payload, is_13d, lo, hi)

    if pos != n:
        raise ValueError(f"Trailing bytes: consumed {pos} of {n}")
    return counts


def replay_stratified_certificate(cert_dir: Path) -> dict:
    meta = parse_manifest(cert_dir / "manifest.txt")
    q = meta["Q"]
    target = meta["TARGET"]
    local_amp = meta["LOCAL_AMP"]
    num_shards = meta["SHARDS"]
    assert q == Q_GRID, f"Unexpected Q={q}"
    assert target == T5_EXACT, f"Unexpected TARGET={target}"
    assert local_amp == 1

    root_bytes = (cert_dir / "root_tree.bin").read_bytes()
    assert len(root_bytes) == meta["ROOT_TREE_BYTES"], "root_tree.bin size mismatch"

    shard_boxes = {}
    root_leaves = []

    def on_root_shard(sid, lo, hi):
        assert 0 <= sid < num_shards, f"Invalid shard_id {sid}"
        assert sid not in shard_boxes, f"Duplicate shard_id {sid}"
        shard_boxes[sid] = (lo[:], hi[:])

    def on_root_leaf(op, payload, is_13d, lo, hi):
        root_leaves.append((op, payload, is_13d, lo[:], hi[:]))

    init_orthants = [root_orthant_box(s, q) for s in range(8)]
    root_counts = walk_tree_stream(
        root_bytes, is_root=True, init_boxes=init_orthants, q=q,
        on_leaf=on_root_leaf, on_shard=on_root_shard,
    )
    assert len(shard_boxes) == num_shards, f"Expected {num_shards} shards, found {len(shard_boxes)}"
    for sid in range(num_shards):
        m_orth, m_dep, m_lo, m_hi = meta["manifest_shards"][sid]
        assert shard_boxes[sid] == (m_lo, m_hi), f"Shard {sid} box mismatch with manifest"

    # Verify 100% of root_tree.bin leaves in exact Fraction
    for op, payload, is_13d, lo, hi in root_leaves:
        assert verify_leaf_exact_fraction(op, payload, is_13d, lo, hi, q, target, local_amp), (
            f"Root leaf FAILED: op=0x{op:02x}, payload={payload}"
        )

    # Scan all shards structurally, collecting:
    # - 100% of all 0x18 (loc9) and 0x19 (loc13) leaves (and which box_ids are used)
    # - Deterministic stratified sample across all 152 shards and all active opcodes (>= 2,500 leaves)
    total_counts = dict(root_counts)
    loc9_by_copy = {i: 0 for i in range(4)}
    loc13_by_bi = {0: 0, 1: 0, 2: 0}
    loc13_by_id = {i: 0 for i in range(24)}
    sampled_by_op = {op: [] for op in range(0x10, 0x1A)}
    shard_sample_count = [0] * num_shards

    # Target per non-local opcode across all shards: ~400 leaves (with >= 4 leaves per shard)
    # First pass: count leaves per opcode in each shard and pick deterministic samples
    # Actually we can do exact reservoir-free deterministic strided sampling in 1 pass per shard
    # by first knowing total per shard? Even simpler: two-pass is ~1s in Python, or 1-pass with
    # deterministic hash selection + guaranteed first-K per shard & opcode!
    seen_per_op = {op: 0 for op in range(0x10, 0x1A)}

    for sid in range(num_shards):
        s_path = cert_dir / f"shard_{sid:05d}.bin"
        s_buf = s_path.read_bytes()
        s_lo, s_hi = shard_boxes[sid]
        shard_op_seen = {op: 0 for op in range(0x10, 0x1A)}

        def on_shard_leaf(op, payload, is_13d, lo, hi, _sid=sid):
            seen_per_op[op] += 1
            shard_op_seen[op] += 1
            take = False
            if op == 0x18:
                loc9_by_copy[payload] += 1
                take = True  # 100% of loc9
            elif op == 0x19:
                loc13_by_id[payload] += 1
                loc13_by_bi[payload // 8] += 1
                take = True  # 100% of loc13
            else:
                # Guarantee >= 3 leaves of EVERY present opcode in EVERY shard,
                # plus stride-sampled leaves throughout large shards (denser for 0x17)
                stride = 200 if op == 0x17 else 1009
                if shard_op_seen[op] <= 3:
                    take = True
                elif (seen_per_op[op] % stride) == 0:
                    take = True
            if take:
                sampled_by_op[op].append((_sid, op, payload, is_13d, lo[:], hi[:]))
                shard_sample_count[_sid] += 1

        sc = walk_tree_stream(
            s_buf, is_root=False, init_boxes=[(s_lo, s_hi)], q=q,
            on_leaf=on_shard_leaf,
        )
        for k, v in sc.items():
            total_counts[k] += v

    total_encoded_records = sum(total_counts.values())
    total_tree_nodes = total_encoded_records - total_counts[0x04]
    total_leaves = sum(total_counts[op] for op in range(0x10, 0x1A))
    # Exact binary-tree leaf-count invariant across 8 rooted trees:
    # Each SPLIT_9D (0x01) or SPLIT_13D (0x03) increases leaf count by +1;
    # LIFT_9D_TO_13D (0x02) and SHARD_REF (0x04) preserve leaf count.
    assert total_leaves == 8 + total_counts[0x01] + total_counts[0x03], (
        f"Tree leaf invariant broken: leaves={total_leaves} vs 8+splits={8 + total_counts[0x01] + total_counts[0x03]}"
    )
    assert all(c >= 1 for c in shard_sample_count), "Some shard had 0 sampled leaves!"

    # Compute SHA-256 digests of manifest, root_tree, and all 152 shards (combined)
    manifest_sha = hashlib.sha256((cert_dir / "manifest.txt").read_bytes()).hexdigest()
    root_sha = hashlib.sha256(root_bytes).hexdigest()
    shards_hasher = hashlib.sha256()
    total_shard_bytes = 0
    for sid in range(num_shards):
        sb = (cert_dir / f"shard_{sid:05d}.bin").read_bytes()
        total_shard_bytes += len(sb)
        shards_hasher.update(sb)
    shards_combined_sha = shards_hasher.hexdigest()

    # Replay every sampled leaf in exact pure-Fraction arithmetic
    verified_per_op = {}
    total_verified = len(root_leaves)
    for op in range(0x10, 0x1A):
        items = sampled_by_op[op]
        for sid, lop, payload, is_13d, lo, hi in items:
            ok = verify_leaf_exact_fraction(lop, payload, is_13d, lo, hi, q, target, local_amp)
            assert ok, (
                f"Stratified exact Fraction replay FAILED: shard={sid} op=0x{lop:02x} "
                f"payload={payload} is_13d={is_13d}"
            )
        verified_per_op[op] = len(items)
        total_verified += len(items)

    assert total_verified >= 2000, f"Sample too small: {total_verified}"
    print(
        f"[PASS] Cert structural audit: {total_encoded_records:,} encoded nodes "
        f"({total_tree_nodes:,} merged tree nodes + {total_counts[0x04]} SHARD_REF, "
        f"{total_leaves:,} leaves, {total_shard_bytes + len(root_bytes):,} binary bytes)"
    )
    print(f"       manifest.txt  SHA256: {manifest_sha}")
    print(f"       root_tree.bin SHA256: {root_sha}")
    print(f"       152 shards    SHA256: {shards_combined_sha}")
    print(
        f"[PASS] Pure-Fraction stratified replay: {total_verified:,} leaves verified "
        f"(root={len(root_leaves)}, 100% of loc9={verified_per_op[0x18]}, 100% of loc13={verified_per_op[0x19]})"
    )
    print(f"       loc9 by copy4: {loc9_by_copy}")
    print(f"       loc13 by bi (0=WideD, 1=WideC, 2=Iso1/20): {loc13_by_bi}")
    print(f"       sampled verified by opcode: " + ", ".join(f"0x{op:02x}:{verified_per_op[op]}/{total_counts[op]}" for op in range(0x10, 0x1A)))
    return {
        "total_counts": total_counts,
        "total_encoded_records": total_encoded_records,
        "total_tree_nodes": total_tree_nodes,
        "total_leaves": total_leaves,
        "verified_per_op": verified_per_op,
        "total_verified": total_verified,
        "loc9_by_copy": loc9_by_copy,
        "loc13_by_bi": loc13_by_bi,
        "shard_boxes": shard_boxes,
        "meta": meta,
        "sampled_by_op": sampled_by_op,
    }


# =============================================================================
# 7. NEGATIVE TAMPER TESTS (ALL MUST HARD-FAIL)
# =============================================================================

def run_negative_tamper_tests(cert_dir: Path, mults_4d: dict, mults_5d: dict, replay_info: dict) -> None:
    print("\n--- Running 6 Negative Tamper Tests (all must FAIL) ---")

    # Tamper 1: Perturbed target T5 - 1/1000000 rejected by loc9/loc13 gate AND 2D complement
    t_bad = T5_EXACT - Fraction(1, 1000000)
    loc9_sample = replay_info["sampled_by_op"][0x18][0]
    ok1 = verify_leaf_exact_fraction(
        0x18, loc9_sample[2], loc9_sample[3], loc9_sample[4], loc9_sample[5],
        Q_GRID, t_bad, 1,
    )
    assert not ok1, "TAMPER 1 FAILED TO REJECT perturbed target on loc9!"
    print("[TAMPER 1 REJECTED] Perturbed target 328125/32768 - 1/1000000 rejected by loc9 target gate")

    # Tamper 2: Perturbed local box (Isotropic 1/16 instead of 1/20) rejected by Gate B
    tamper2_caught = False
    try:
        r = Fraction(1, 16)
        verify_landing_box_gates(
            "TAMPER_Iso_1_16",
            (Fraction(4, 5) - r, Fraction(4, 5) + r),
            (Fraction(4, 5) - r, Fraction(4, 5) + r),
            (Fraction(3, 5) - r, Fraction(3, 5) + r),
            r, r, r, r, r, r, r,
            (-Fraction(1, 3) - r, -Fraction(1, 3) + r),
            (Fraction(8, 15) - Fraction(1, 12), Fraction(8, 15) + Fraction(1, 8)),
            mults_4d, mults_5d,
        )
    except AssertionError as exc:
        tamper2_caught = True
        print(f"[TAMPER 2 REJECTED] Expanded local box 1/16 rejected: {exc}")
    assert tamper2_caught, "TAMPER 2 FAILED TO REJECT expanded local box!"

    # Tamper 3: Broken 5D KKT multiplier lam0 (+1/1000) rejected by symbolic identity
    res_bad, _ = build_5d_system(-1, -1, -1, lam0_perturb=Fraction(1, 1000))
    assert not res_bad.is_zero(), "TAMPER 3 FAILED TO REJECT broken lam0!"
    print(f"[TAMPER 3 REJECTED] Perturbed lam0 (+1/1000) left {len(res_bad.terms)} nonzero polynomial terms")

    # Tamper 4: Broken opcode 0x17 KKT Lagrangian weight rejected by stationarity/sum check
    tamper4_caught = False
    try:
        verify_lag_8copy_stationarity(
            w_a=(Fraction(33, 903), Fraction(51, 903), Fraction(14, 43), Fraction(25, 43))
        )
    except AssertionError as exc:
        tamper4_caught = True
        print(f"[TAMPER 4 REJECTED] Perturbed 0x17 Lagrangian weights rejected: {exc}")
    assert tamper4_caught, "TAMPER 4 FAILED TO REJECT perturbed 0x17 weights!"

    # Tamper 5: Flipped byte in shard_00001.bin rejected by stream parser/verifier
    s1_bytes = bytearray((cert_dir / "shard_00001.bin").read_bytes())
    s1_bytes[len(s1_bytes) // 2] ^= 0xFF
    tamper5_caught = False
    try:
        s1_lo, s1_hi = replay_info["shard_boxes"][1]
        def chk_leaf(op, payload, is_13d, lo, hi):
            assert verify_leaf_exact_fraction(op, payload, is_13d, lo, hi, Q_GRID, T5_EXACT, 1), "Bad leaf"
        walk_tree_stream(bytes(s1_bytes), is_root=False, init_boxes=[(s1_lo, s1_hi)], q=Q_GRID, on_leaf=chk_leaf)
    except (ValueError, AssertionError) as exc:
        tamper5_caught = True
        print(f"[TAMPER 5 REJECTED] Flipped byte in shard_00001.bin rejected: {exc}")
    assert tamper5_caught, "TAMPER 5 FAILED TO REJECT flipped shard byte!"

    # Tamper 6: Invalid leaf (corrupt vec5 on a real 0x13 leaf: z5=0 or wrong vector)
    mono_sample = replay_info["sampled_by_op"][0x13][0]
    ok6_a = verify_leaf_exact_fraction(
        0x13, (1, (0, 0, 0, 0, 0)), True, mono_sample[4], mono_sample[5], Q_GRID, T5_EXACT, 1
    )
    ok6_b = verify_leaf_exact_fraction(
        0x13, (4, (0, 0, 0, 2, 1)), True, mono_sample[4], mono_sample[5], Q_GRID, T5_EXACT, 1
    )
    assert (not ok6_a) and (not ok6_b), "TAMPER 6 FAILED TO REJECT invalid 0x13 leaf!"
    print("[TAMPER 6 REJECTED] Invalid 0x13 leaves (z5=0 and bogus vector) both rejected")


def main() -> None:
    t0 = time.perf_counter_ns()
    this_file = Path(__file__).resolve()
    campaign_dir = this_file.parent.parent

    # 0. AST zero-float self-audit
    ast_zero_float_self_audit(this_file)
    print(f"[PASS] AST zero-float self-audit on {this_file.name}")

    # 1. Witness + 8 unimodular copies
    verify_witness_and_8_copies(campaign_dir / "theory" / "witness_d5_exact.json")

    # 2. Analytic tails
    verify_analytic_tails(T5_EXACT)

    # 3. Symbolic identities, 32 sign corners, all certified local boxes
    mults_4d, mults_5d = verify_symbolic_identities_and_32_corners()
    verify_all_certified_boxes(campaign_dir / "exact_d5_theory" / "certified_boxes.json", mults_4d, mults_5d)

    # 4. Algebraic rule identities + Opcode 0x17 exact 8-copy KKT stationarity
    verify_rule_algebraic_identities()
    verify_lag_8copy_stationarity()

    # 5. Full structural audit + pure-Fraction stratified leaf replay
    cert_dir = campaign_dir / "exact_d5_cpp" / "cert_d5_exact"
    replay_info = replay_stratified_certificate(cert_dir)

    # 6. Negative tamper suite
    run_negative_tamper_tests(cert_dir, mults_4d, mults_5d, replay_info)

    elapsed_ms = (time.perf_counter_ns() - t0) // 1000000
    print(f"\n=== ALL PURE-PYTHON EXACT FRACTION CHECKS PASSED ({elapsed_ms} ms) ===")


if __name__ == "__main__":
    main()
