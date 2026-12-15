#!/usr/bin/env python3
"""
Exact pure-rational proof of the 5D analogue of Li's Lemma 4.4:
local strict maximality of the exact 5D HKZ witness p* attaining
Delta(p*) = 328125/32768 on the explicit l_inf box N(p*, eps_0) in R^14
with eps_0 = 1/2048, verified simultaneously across ALL 8 unimodular copies.

Soundness guarantees:
  - Python standard library ONLY (fractions.Fraction; ZERO sympy, ZERO floats).
  - Built-in AST source audit confirming zero float literals, zero float() calls,
    and zero floating-point math imports anywhere in this file.
  - Relative path resolution via Path(__file__).resolve().parent.
  - Explicit hard assertions on det(J_14), J_14 * J_14^{-1} = I_14, exact KKT
    stationarity, lambda_min > 0, ||J_14^{-1}||_1, transfer condition c_1* = 0,
    and strict negative certified slope < 0 at eps_0 = 1/2048 for all 8 copies.
  - Built-in negative tamper self-test suite verifying that every proof gate
    rejects corrupted inputs.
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

# 14 local displacement variables y = p - p*_eta:
#   0..3  : dr2, dr3, dr4, dr5
#   4..13 : dmu_{2,1}, dmu_{3,1}, dmu_{3,2}, dmu_{4,1}, dmu_{4,2}, dmu_{4,3},
#           dmu_{5,1}, dmu_{5,2}, dmu_{5,3}, dmu_{5,4}
VAR_NAMES = (
    "dr2", "dr3", "dr4", "dr5",
    "dm21", "dm31", "dm32", "dm41", "dm42", "dm43",
    "dm51", "dm52", "dm53", "dm54",
)
MU_IDX = {
    (1, 0): 4,
    (2, 0): 5,
    (2, 1): 6,
    (3, 0): 7,
    (3, 1): 8,
    (3, 2): 9,
    (4, 0): 10,
    (4, 1): 11,
    (4, 2): 12,
    (4, 3): 13,
}
BOX_COORD = {
    "box_lower_m21": (1, 0),
    "box_lower_m31": (2, 0),
    "box_lower_m32": (2, 1),
    "box_lower_m41": (3, 0),
    "box_lower_m42": (3, 1),
    "box_lower_m43": (3, 2),
    "box_lower_m51": (4, 0),
    "box_lower_m52": (4, 1),
    "box_lower_m53": (4, 2),
}
ZERO_MONOM = (0,) * 14


def verify_zero_floats_in_source() -> None:
    """AST self-audit confirming zero float literals, float() calls, or float imports."""
    src_path = Path(__file__).resolve()
    tree = ast.parse(src_path.read_text(encoding="utf-8"), filename=str(src_path))
    forbidden_modules = {"sympy", "numpy", "scipy", "math", "cmath"}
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
    """Exact fixed-point decimal formatting using pure integer arithmetic."""
    sign = "-" if val < Q0 else ""
    v = -val if val < Q0 else val
    scale = 10 ** digits
    scaled = (v.numerator * scale) // v.denominator
    whole, frac = divmod(scaled, scale)
    return f"{sign}{whole}.{frac:0{digits}d}"


def fmt_sci(val: Fraction, digits: int = 6, signed: bool = False) -> str:
    """Exact scientific notation formatting using pure integer arithmetic."""
    if val == Q0:
        prefix = "+" if signed else ""
        return f"{prefix}0.{'0' * digits}e+00"
    sign = "-" if val < Q0 else ("+" if signed else "")
    v = -val if val < Q0 else val
    exp = 0
    ten = Q(10)
    while v >= ten:
        v /= ten
        exp += 1
    while v < Q1:
        v *= ten
        exp -= 1
    scale = 10 ** digits
    # Round half-up in pure integer arithmetic
    scaled = (2 * v.numerator * scale + v.denominator) // (2 * v.denominator)
    if scaled >= 10 * scale:
        scaled //= 10
        exp += 1
    whole, frac = divmod(scaled, scale)
    exp_sign = "+" if exp >= 0 else "-"
    return f"{sign}{whole}.{frac:0{digits}d}e{exp_sign}{abs(exp):02d}"


def fmt_ns_sec(ns: int) -> str:
    """Format elapsed integer nanoseconds as seconds with 3 decimals."""
    ms = ns // 1_000_000
    s, rem = divmod(ms, 1000)
    return f"{s}.{rem:03d}s"


# ---------------------------------------------------------------------------
# Pure-Fraction 14-variable polynomial arithmetic
# ---------------------------------------------------------------------------
def poly_const(c: Fraction) -> dict[tuple[int, ...], Fraction]:
    return {} if c == Q0 else {ZERO_MONOM: c}


def poly_var(idx: int, coeff: Fraction = Q1) -> dict[tuple[int, ...], Fraction]:
    if coeff == Q0:
        return {}
    exps = [0] * 14
    exps[idx] = 1
    return {tuple(exps): coeff}


def poly_add(
    p: dict[tuple[int, ...], Fraction],
    q: dict[tuple[int, ...], Fraction],
    scale_q: Fraction = Q1,
) -> dict[tuple[int, ...], Fraction]:
    out = dict(p)
    for m, c in q.items():
        val = out.get(m, Q0) + scale_q * c
        if val == Q0:
            out.pop(m, None)
        else:
            out[m] = val
    return out


def poly_mul(
    p: dict[tuple[int, ...], Fraction],
    q: dict[tuple[int, ...], Fraction],
) -> dict[tuple[int, ...], Fraction]:
    out: dict[tuple[int, ...], Fraction] = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            val = out.get(m, Q0) + c1 * c2
            if val == Q0:
                out.pop(m, None)
            else:
                out[m] = val
    return out


# ---------------------------------------------------------------------------
# Pure-Fraction exact linear algebra (14x14 Gauss-Jordan determinant & inverse)
# ---------------------------------------------------------------------------
def mat_det_and_inv(mat: list[list[Fraction]]) -> tuple[Fraction, list[list[Fraction]]]:
    """Exact Gauss-Jordan elimination returning (det, inverse). Asserts invertibility."""
    n = len(mat)
    aug = [list(mat[i]) + [Q1 if i == j else Q0 for j in range(n)] for i in range(n)]
    det = Q1
    for col in range(n):
        piv = None
        for row in range(col, n):
            if aug[row][col] != Q0:
                piv = row
                break
        if piv is None:
            raise ValueError("Matrix is singular (det = 0)")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
            det = -det
        pv = aug[col][col]
        det *= pv
        inv_pv = Q1 / pv
        aug[col] = [x * inv_pv for x in aug[col]]
        for row in range(n):
            if row != col and aug[row][col] != Q0:
                fac = aug[row][col]
                aug[row] = [aug[row][k] - fac * aug[col][k] for k in range(2 * n)]
    inv = [row[n:] for row in aug]
    # Explicit exact verification J * J^{-1} = I and J^{-1} * J = I
    for i in range(n):
        for j in range(n):
            s1 = sum(mat[i][k] * inv[k][j] for k in range(n))
            s2 = sum(inv[i][k] * mat[k][j] for k in range(n))
            target = Q1 if i == j else Q0
            assert s1 == target and s2 == target, f"Matrix inverse check failed at ({i},{j})"
    return det, inv


def parse_svp_constraint(cname: str) -> tuple[int, tuple[int, ...]]:
    """Parse constraint label like 'L1_(1, 1, 0, 0, 1)' without eval()."""
    assert cname.startswith("L") and cname[2] == "_", f"Invalid SVP constraint label: {cname}"
    lvl = int(cname[1]) - 1
    body = cname[3:].strip()
    assert body.startswith("(") and body.endswith(")"), f"Invalid tuple in {cname}"
    tup = tuple(int(part.strip()) for part in body[1:-1].split(","))
    assert len(tup) == 5 - lvl, f"Wrong tuple length for {cname}"
    return lvl, tup


def build_sheared_point(
    eta: tuple[int, int, int],
    mu54_override: Fraction | None = None,
) -> tuple[list[Fraction], list[list[Fraction]]]:
    """
    Construct the unimodular copy p*_eta for eta = (eta_3, eta_4, eta_5) in {-1, +1}^3:
      b'_i = b_i + s_i * b_1,  s_i = (eta_i + 1) / 2 in {0, 1} for i in {3, 4, 5}.
    """
    r_star = [Q1, Q(4, 5), Q(4, 5), Q(3, 5), Q(8, 15)]
    e3, e4, e5 = eta
    m54 = Q_NEG_THIRD if mu54_override is None else mu54_override
    mu_star = [
        [Q1, Q0, Q0, Q0, Q0],
        [Q_NEG_HALF, Q1, Q0, Q0, Q0],
        [Q(e3, 2), Q_NEG_HALF, Q1, Q0, Q0],
        [Q(e4, 2), Q_NEG_HALF, Q_NEG_HALF, Q1, Q0],
        [Q(e5, 2), Q_NEG_HALF, Q_NEG_HALF, m54, Q1],
    ]
    return r_star, mu_star


def exact_delta(r: list[Fraction], mu: list[list[Fraction]]) -> Fraction:
    """Exact squared orthogonality defect Delta(B) = prod_{i=1}^4 (r_i + sum_{j<i} mu_{ij}^2 r_j) / r_i."""
    prod = Q1
    for i in range(1, 5):
        ni = r[i] + sum((mu[i][j] ** 2) * r[j] for j in range(i))
        prod *= ni / r[i]
    return prod


def exact_grad_and_hess_at_origin(
    r: list[Fraction], mu: list[list[Fraction]]
) -> tuple[list[Fraction], list[list[Fraction]]]:
    """Exact gradient and Hessian of f(p) = log(Delta(p)) at (r, mu) in pure Fraction."""
    grad = [Q0] * 14
    hess = [[Q0] * 14 for _ in range(14)]
    for i in range(1, 5):
        # f_i = log(N_i) - log(r_i), where N_i = r_i + sum_{j<i} mu_{ij}^2 * r_j
        ni = r[i] + sum((mu[i][j] ** 2) * r[j] for j in range(i))
        grad[i - 1] -= Q1 / r[i]
        hess[i - 1][i - 1] += Q1 / (r[i] ** 2)

        g_n = [Q0] * 14
        g_n[i - 1] = Q1
        for j in range(i):
            if j >= 1:
                g_n[j - 1] = mu[i][j] ** 2
            g_n[MU_IDX[(i, j)]] = Q2 * mu[i][j] * r[j]

        h_n = [[Q0] * 14 for _ in range(14)]
        for j in range(i):
            mi = MU_IDX[(i, j)]
            h_n[mi][mi] = Q2 * r[j]
            if j >= 1:
                h_n[mi][j - 1] = Q2 * mu[i][j]
                h_n[j - 1][mi] = Q2 * mu[i][j]

        for a in range(14):
            if g_n[a] != Q0:
                grad[a] += g_n[a] / ni
            for b in range(14):
                term = Q0
                if h_n[a][b] != Q0:
                    term += h_n[a][b] / ni
                if g_n[a] != Q0 and g_n[b] != Q0:
                    term -= (g_n[a] * g_n[b]) / (ni ** 2)
                hess[a][b] += term
    return grad, hess


def exact_hessian_inf_bound(
    r_star: list[Fraction],
    mu_star: list[list[Fraction]],
    eps0: Fraction,
) -> Fraction:
    """
    Rigorous pure-Fraction interval upper bound on ||H_{log Delta}(p)||_inf
    over the convex feasible neighborhood N(p*, eps0) intersect {|mu_{ij}| <= 1/2}.
    """
    r_lo = [Q1] + [r_star[i] - eps0 for i in range(1, 5)]
    r_hi = [Q1] + [r_star[i] + eps0 for i in range(1, 5)]
    assert all(val > Q0 for val in r_lo), "eps0 too large: r_lo <= 0"

    m_abs_lo = [[Q0] * 5 for _ in range(5)]
    m_abs_hi = [[Q0] * 5 for _ in range(5)]
    for i in range(1, 5):
        for j in range(i):
            m0 = mu_star[i][j]
            if m0 == Q_NEG_HALF:
                # Feasible interval: [-1/2, -1/2 + eps0] -> |mu| in [1/2 - eps0, 1/2]
                lo_a, hi_a = Q_HALF - eps0, Q_HALF
            elif m0 == Q_HALF:
                # Feasible interval: [1/2 - eps0, 1/2] -> |mu| in [1/2 - eps0, 1/2]
                lo_a, hi_a = Q_HALF - eps0, Q_HALF
            else:
                # Interior coordinate: [m0 - eps0, m0 + eps0]
                a0 = -m0 if m0 < Q0 else m0
                lo_a, hi_a = a0 - eps0, a0 + eps0
            assert lo_a >= Q0, "eps0 too large: m_abs_lo < 0"
            m_abs_lo[i][j] = lo_a
            m_abs_hi[i][j] = hi_a

    M = [[Q0] * 14 for _ in range(14)]
    for i in range(1, 5):
        M[i - 1][i - 1] += Q1 / (r_lo[i] ** 2)
        n_lo = r_lo[i] + sum((m_abs_lo[i][j] ** 2) * r_lo[j] for j in range(i))
        assert n_lo > Q0

        g_hi = [Q0] * 14
        g_hi[i - 1] = Q1
        for j in range(i):
            if j >= 1:
                g_hi[j - 1] = m_abs_hi[i][j] ** 2
            g_hi[MU_IDX[(i, j)]] = Q2 * m_abs_hi[i][j] * r_hi[j]

        h_n_hi = [[Q0] * 14 for _ in range(14)]
        for j in range(i):
            mi = MU_IDX[(i, j)]
            h_n_hi[mi][mi] = Q2 * r_hi[j]
            if j >= 1:
                h_n_hi[mi][j - 1] = Q2 * m_abs_hi[i][j]
                h_n_hi[j - 1][mi] = Q2 * m_abs_hi[i][j]

        for a in range(14):
            for b in range(14):
                if h_n_hi[a][b] > Q0:
                    M[a][b] += h_n_hi[a][b] / n_lo
                if g_hi[a] > Q0 and g_hi[b] > Q0:
                    M[a][b] += (g_hi[a] * g_hi[b]) / (n_lo ** 2)

    return max(sum(M[a][b] for b in range(14)) for a in range(14))


def build_svp_poly(
    r_star: list[Fraction],
    mu_star: list[list[Fraction]],
    lvl: int,
    tup: tuple[int, ...],
) -> dict[tuple[int, ...], Fraction]:
    """
    Exact multivariate polynomial g(y) = Q_{lvl+1}(tup; p* + y) - r_{lvl+1}(p* + y)
    in the 14 displacement coordinates y, computed in pure Fraction.
    """
    r_polys = [poly_const(Q1)] + [
        poly_add(poly_const(r_star[i]), poly_var(i - 1)) for i in range(1, 5)
    ]
    mu_polys = [[poly_const(Q0) for _ in range(5)] for _ in range(5)]
    for i in range(5):
        mu_polys[i][i] = poly_const(Q1)
        for j in range(i):
            mu_polys[i][j] = poly_add(poly_const(mu_star[i][j]), poly_var(MU_IDX[(i, j)]))

    total: dict[tuple[int, ...], Fraction] = {}
    for m in range(lvl, 5):
        c_poly = poly_const(Q(tup[m - lvl]))
        for i in range(m + 1, 5):
            zi = tup[i - lvl]
            if zi != 0:
                c_poly = poly_add(c_poly, mu_polys[i][m], Q(zi))
        c_sq = poly_mul(c_poly, c_poly)
        term = poly_mul(r_polys[m], c_sq)
        total = poly_add(total, term)

    return poly_add(total, r_polys[lvl], -Q1)


def verify_copy(
    eta: tuple[int, int, int],
    basis_spec: list[dict],
    eps_powers: tuple[int, ...] = (10, 11, 12, 13, 14, 15, 16),
    *,
    mu54_override: Fraction | None = None,
    force_wrong_box_sign: bool = False,
    force_unsheared_svp: bool = False,
) -> dict:
    """
    Independently construct and verify the 14D Lemma 4.4 certificate for copy p*_eta.
    Returns structured exact rational results or raises ValueError/AssertionError on failure.
    """
    e3, e4, e5 = eta
    s = {2: (e3 + 1) // 2, 3: (e4 + 1) // 2, 4: (e5 + 1) // 2}  # 0-indexed rows 2, 3, 4
    r_star, mu_star = build_sheared_point(eta, mu54_override=mu54_override)
    delta_val = exact_delta(r_star, mu_star)

    grad_f, hess_0 = exact_grad_and_hess_at_origin(r_star, mu_star)
    h0_inf = max(sum(abs(hess_0[a][b]) for b in range(14)) for a in range(14))

    rows_J: list[list[Fraction]] = []
    constraint_names: list[str] = []
    expected_lams: list[Fraction] = []
    svp_polys: list[dict[tuple[int, ...], Fraction]] = []
    svp_indices: list[int] = []
    l1_c1_stars: list[tuple[str, tuple[int, ...], Fraction]] = []

    for idx_c, item in enumerate(basis_spec):
        cname = item["constraint"]
        lam_ref = Q(item["lambda"])
        expected_lams.append(lam_ref)

        if cname in BOX_COORD:
            i_row, j_col = BOX_COORD[cname]
            v_idx = MU_IDX[(i_row, j_col)]
            m0 = mu_star[i_row][j_col]
            if j_col == 0 and i_row in s and m0 == Q_HALF and not force_wrong_box_sign:
                # Active upper face: 1/2 - mu_{i,1} = -dm_{i,1} >= 0
                row = [Q0] * 14
                row[v_idx] = -Q1
                rows_J.append(row)
                constraint_names.append(cname.replace("box_lower_", "box_upper_"))
            else:
                # Active lower face: mu_{i,j} + 1/2 = +dm_{i,j} >= 0
                if m0 != Q_NEG_HALF and not force_wrong_box_sign:
                    raise ValueError(f"Box constraint {cname} not active at m0={m0}")
                row = [Q0] * 14
                row[v_idx] = Q1
                rows_J.append(row)
                constraint_names.append(cname)
        else:
            lvl, tup = parse_svp_constraint(cname)
            if lvl == 0 and not force_unsheared_svp:
                # Under b'_i = b_i + s_i b_1 (i in {3,4,5}), z'_1 = z_1 - sum s_i z_i
                z1_new = tup[0] - (s[2] * tup[2] + s[3] * tup[3] + s[4] * tup[4])
                tup_sheared = (z1_new, tup[1], tup[2], tup[3], tup[4])
            else:
                tup_sheared = tup

            if lvl == 0:
                c1_star = Q(tup_sheared[0]) + sum(
                    mu_star[i][0] * Q(tup_sheared[i]) for i in range(1, 5)
                )
                l1_c1_stars.append((f"L1_{tup_sheared}", tup_sheared, c1_star))

            poly = build_svp_poly(r_star, mu_star, lvl, tup_sheared)
            c0 = poly.get(ZERO_MONOM, Q0)
            if c0 != Q0:
                raise ValueError(
                    f"SVP constraint L{lvl+1}_{tup_sheared} not active at origin: g(0) = {c0}"
                )

            row = [Q0] * 14
            for k in range(14):
                e = [0] * 14
                e[k] = 1
                row[k] = poly.get(tuple(e), Q0)
            rows_J.append(row)
            constraint_names.append(f"L{lvl+1}_{tup_sheared}")
            svp_polys.append(poly)
            svp_indices.append(idx_c)

    det_J, J_inv = mat_det_and_inv(rows_J)

    # Independently solve for KKT multipliers: J^T * lam = -grad_f  =>  lam = -(J^{-1})^T * grad_f
    solved_lams = [
        -sum(J_inv[i][a] * grad_f[i] for i in range(14)) for a in range(14)
    ]

    # Verify exact KKT residual J^T * lam + grad_f == 0
    for i in range(14):
        res_i = grad_f[i] + sum(rows_J[a][i] * solved_lams[a] for a in range(14))
        assert res_i == Q0, f"KKT stationarity residual nonzero at coord {i}: {res_i}"

    lam_min = min(solved_lams)
    if lam_min <= Q0:
        raise ValueError(f"Non-positive KKT multiplier detected: lam_min = {lam_min}")

    lam_max_svp = max(solved_lams[idx_c] for idx_c in svp_indices)
    col_l1s = [sum(abs(J_inv[i][j]) for i in range(14)) for j in range(14)]
    jinv_l1 = max(col_l1s)
    c_lin = lam_min / jinv_l1

    # Exact weighted-monomial bound on sum_{a in SVP} |E_a(y)| <= C_E(eps) * ||y||_1
    # For every monomial c * prod_k y_k^{a_k} of degree d = sum a_k >= 2:
    #   |c| * prod |y_k|^{a_k} <= |c| * eps^{d-1} * sum_k (a_k / d) * |y_k|.
    # Accumulate exact rational coefficients on eps^{d-1} per coordinate k.
    # Degree of each SVP constraint is <= 3, so d in {2, 3}.
    ce_deg2 = [Q0] * 14
    ce_deg3 = [Q0] * 14
    for poly in svp_polys:
        for monom, coeff in poly.items():
            d = sum(monom)
            if d >= 2:
                assert d in (2, 3), f"Unexpected polynomial degree {d}"
                ac = abs(coeff)
                for k in range(14):
                    if monom[k] > 0:
                        contrib = Q(monom[k], d) * ac
                        if d == 2:
                            ce_deg2[k] += contrib
                        else:
                            ce_deg3[k] += contrib

    slopes: dict[int, dict] = {}
    for p in eps_powers:
        eps0 = Q(1, 1 << p)
        ce_val = max(ce_deg2[k] * eps0 + ce_deg3[k] * (eps0 ** 2) for k in range(14))
        h_inf = exact_hessian_inf_bound(r_star, mu_star, eps0)
        assert h_inf >= h0_inf, "Interval Hessian bound fell below exact Hessian at origin!"
        total_slope = -c_lin + (lam_min + lam_max_svp) * ce_val + Q_HALF * h_inf * eps0
        slopes[p] = {
            "eps0": eps0,
            "ce_val": ce_val,
            "h_inf": h_inf,
            "total_slope": total_slope,
        }

    # Compute inward-coordinate determinant (flip sign of columns where eta_i = +1)
    n_flips = s[2] + s[3] + s[4]
    det_J_inward = -det_J if (n_flips % 2 == 1) else det_J

    return {
        "eta": eta,
        "s": (s[2], s[3], s[4]),
        "delta": delta_val,
        "det_J": det_J,
        "det_J_inward": det_J_inward,
        "jinv_l1": jinv_l1,
        "lam_min": lam_min,
        "lam_max_svp": lam_max_svp,
        "c_lin": c_lin,
        "h0_inf": h0_inf,
        "constraint_names": constraint_names,
        "solved_lams": solved_lams,
        "expected_lams": expected_lams,
        "l1_c1_stars": l1_c1_stars,
        "rows_J": rows_J,
        "svp_indices": svp_indices,
        "slopes": slopes,
    }


def run_negative_tamper_tests(basis_spec: list[dict]) -> None:
    """Negative tamper suite confirming every proof gate can fail on corrupted inputs."""
    print("\n=== NEGATIVE TAMPER SELF-TEST SUITE (4/4 MUST REJECT) ===", flush=True)

    # Tamper 1: Perturbed interior mu_{5,4} = -1/3 + 1/1000 (breaks SVP tightness)
    rejected_1 = False
    try:
        verify_copy((-1, -1, -1), basis_spec, (11,), mu54_override=Q_NEG_THIRD + Q(1, 1000))
    except ValueError as exc:
        rejected_1 = True
        print(f"  [PASS] Tamper 1 (mu_54 = -1/3 + 1/1000) REJECTED: {exc}", flush=True)
    assert rejected_1, "Tamper 1 failed to reject perturbed mu_54!"

    # Tamper 2: Too-wide radius eps_0 = 1/1024 must NOT satisfy slope < 0
    res_wide = verify_copy((-1, -1, -1), basis_spec, (10,))
    slope_1024 = res_wide["slopes"][10]["total_slope"]
    assert slope_1024 > Q0, f"Expected positive slope at eps_0=1/1024, got {slope_1024}"
    print(
        f"  [PASS] Tamper 2 (radius eps_0 = 1/1024 too wide) REJECTED: "
        f"slope = {fmt_sci(slope_1024, 6, signed=True)} > 0",
        flush=True,
    )

    # Tamper 3: Wrong box sign face on sheared copy (+1, -1, -1) -> negative multiplier
    rejected_3 = False
    try:
        verify_copy((1, -1, -1), basis_spec, (11,), force_wrong_box_sign=True)
    except ValueError as exc:
        rejected_3 = True
        print(f"  [PASS] Tamper 3 (wrong sign face on eta=(+,-,-)) REJECTED: {exc}", flush=True)
    assert rejected_3, "Tamper 3 failed to reject wrong box sign face!"

    # Tamper 4: Unsheared L1 vector on sheared copy (+1, -1, -1) -> g(0) != 0
    rejected_4 = False
    try:
        verify_copy((1, -1, -1), basis_spec, (11,), force_unsheared_svp=True)
    except ValueError as exc:
        rejected_4 = True
        print(f"  [PASS] Tamper 4 (unsheared L1 vector on eta=(+,-,-)) REJECTED: {exc}", flush=True)
    assert rejected_4, "Tamper 4 failed to reject unsheared L1 vector!"

    print("=== ALL NEGATIVE TAMPER CHECKS PASSED (4/4) ===", flush=True)


def prove_5d_lemma44() -> None:
    t0 = time.monotonic_ns()
    verify_zero_floats_in_source()

    script_path = Path(__file__).resolve()
    witness_path = script_path.parent / "witness_d5_exact.json"
    script_sha = hashlib.sha256(script_path.read_bytes()).hexdigest()
    witness_sha = hashlib.sha256(witness_path.read_bytes()).hexdigest()

    print("=" * 76)
    print("5D ANALOGUE OF LI LEMMA 4.4: PURE-FRACTION LOCAL STRICT-MAX PROOF (8 COPIES)")
    print("=" * 76)
    print(f"  Script:   {script_path.name} (sha256: {script_sha})")
    print(f"  Witness:  {witness_path.name} (sha256: {witness_sha})")
    print(f"  Python:   {sys.version.split()[0]} ({platform.machine()}, {platform.system()})")
    print("  AST Audit: PASS (stdlib fractions.Fraction ONLY; 0 sympy, 0 floats)")

    w = json.loads(witness_path.read_text(encoding="utf-8"))
    basis_spec = w["kkt_certificate"]["exact_basis"]
    assert len(basis_spec) == 14, f"Expected 14 basis constraints, got {len(basis_spec)}"

    # Verify all 8 unimodular copies eta = (eta_3, eta_4, eta_5) in {-1, +1}^3
    copies = list(product((-1, 1), repeat=3))
    assert len(copies) == 8

    canonical_res = None
    print("\n=== VERIFYING ALL 8 UNIMODULAR COPIES p*_eta (eta in {-1, +1}^3) ===", flush=True)
    for idx, eta in enumerate(copies, start=1):
        res = verify_copy(eta, basis_spec, (10, 11, 12, 13, 14, 15, 16))

        # Hard assertions on every single copy
        assert res["delta"] == Q(328125, 32768), f"Wrong Delta on {eta}: {res['delta']}"
        assert abs(res["det_J"]) == Q(6, 5), f"Wrong |det J_14| on {eta}: {res['det_J']}"
        assert res["det_J_inward"] == Q(-6, 5), f"Wrong inward det J_14 on {eta}: {res['det_J_inward']}"
        assert res["jinv_l1"] == Q(563, 75), f"Wrong ||J^-1||_1 on {eta}: {res['jinv_l1']}"
        assert res["solved_lams"] == res["expected_lams"], f"Multiplier mismatch on {eta}"
        assert res["lam_min"] == Q(4, 105) and res["lam_min"] > Q0
        assert res["lam_max_svp"] == Q(4, 5)
        assert res["c_lin"] == Q(20, 3941) and res["c_lin"] > Q0
        assert res["h0_inf"] == Q(74689, 14400)

        # Explicitly assert transfer condition: every active L1 basis vector has c_1* == 0
        # and zero partial derivatives wrt mu_{2,1}, mu_{3,1}, mu_{4,1}, mu_{5,1}!
        assert len(res["l1_c1_stars"]) == 2
        for lbl, _, c1_val in res["l1_c1_stars"]:
            assert c1_val == Q0, f"Transfer condition c_1* == 0 failed for {lbl} on {eta}: {c1_val}"
        for svp_idx in res["svp_indices"]:
            row = res["rows_J"][svp_idx]
            for mu_col in (MU_IDX[(1, 0)], MU_IDX[(2, 0)], MU_IDX[(3, 0)], MU_IDX[(4, 0)]):
                assert row[mu_col] == Q0, f"Nonzero dQ/dmu_i1 on {eta} at SVP row {svp_idx}"

        # Hard assertion: strict negative slope on eps_0 = 1/2048 (and finer radii 2^-12..2^-16)
        assert res["slopes"][10]["total_slope"] > Q0
        for p in (11, 12, 13, 14, 15, 16):
            assert res["slopes"][p]["total_slope"] < Q0, f"Slope not < 0 at 2^-{p} on {eta}"

        if eta == (-1, -1, -1):
            canonical_res = res

        eta_str = "".join("+" if e > 0 else "-" for e in eta)
        s11 = res["slopes"][11]["total_slope"]
        l1_vecs = ", ".join(lbl for lbl, _, _ in res["l1_c1_stars"])
        print(
            f"  Copy {idx}/8 ({eta_str}): Delta={res['delta']} | det(J)={str(res['det_J']):>4s} "
            f"(inward {res['det_J_inward']}) | ||J^-1||_1={res['jinv_l1']} | "
            f"lam_min={res['lam_min']} | slope(1/2048)={fmt_sci(s11, 6, signed=True)} < 0 | "
            f"c1*=0 [{l1_vecs}] -> PASS",
            flush=True,
        )

    assert canonical_res is not None
    print("\n=== CANONICAL COPY (-,-,-) EXACT KKT MULTIPLIERS & RADIUS LADDER ===")
    print(f"  det(J_14)       = {canonical_res['det_J']}")
    print(f"  ||J_14^-1||_1   = {canonical_res['jinv_l1']} ({fmt_dec(canonical_res['jinv_l1'], 8)})")
    print(f"  lambda_min      = {canonical_res['lam_min']} ({fmt_dec(canonical_res['lam_min'], 8)})")
    print(f"  lambda_max_SVP  = {canonical_res['lam_max_svp']} ({fmt_dec(canonical_res['lam_max_svp'], 8)})")
    print(f"  c_lin           = {canonical_res['c_lin']} ({fmt_dec(canonical_res['c_lin'], 8)})")
    print(f"  ||H_f(0)||_inf  = {canonical_res['h0_inf']} ({fmt_dec(canonical_res['h0_inf'], 8)})")
    print("  Exact 14-constraint dual certificate (all strictly positive):")
    for nm, lm in zip(canonical_res["constraint_names"], canonical_res["solved_lams"]):
        print(f"    {nm:26s}: lambda = {str(lm):10s} ({fmt_dec(lm, 8)})")

    print("\n  Exact radius ladder (identical across all 8 unimodular copies):")
    for p in (10, 11, 12, 13, 14, 15, 16):
        st = canonical_res["slopes"][p]
        status = "PROVED STRICT MAX (< 0)" if st["total_slope"] < Q0 else "too wide (> 0)"
        print(
            f"    eps0 = 2^-{p:2d} (1/{1<<p:5d}): "
            f"C_E*eps = {fmt_sci(st['ce_val'], 6)}, "
            f"H_inf = {fmt_dec(st['h_inf'], 6)}, "
            f"slope = {fmt_sci(st['total_slope'], 6, signed=True)} -> {status}"
        )

    run_negative_tamper_tests(basis_spec)

    elapsed = time.monotonic_ns() - t0
    print("\n" + "=" * 76)
    print(
        f"VERDICT: ALL 8/8 UNIMODULAR COPIES PROVED STRICT LOCAL MAX ON eps_0 = 1/2048 "
        f"& 4/4 NEGATIVE TAMPERS REJECTED (elapsed: {fmt_ns_sec(elapsed)})"
    )
    print("=" * 76)


if __name__ == "__main__":
    prove_5d_lemma44()
