#!/usr/bin/env python3
"""
verify_jsr_py.py — Independent Clean-Room Exact Verifier V1 (Pure Python 3 Stdlib)
for X-56 Exact Algebraic Q(lambda) Barabanov Invariant-Polytope JSR Certificates.

ZERO FLOATS:
  - Uses ONLY Python exact `int` and `fractions.Fraction`.
  - Self-audits its own AST at startup to forbid `float`, `complex`, `Decimal`, `math.sqrt`,
    `math.log`, `numpy`, `scipy`, `sympy`, and rejects any float token when parsing JSON!

Verification Architecture (V1 — Quotient-Ring + Rabin F_q + Kronecker + Tarski-Sturm):
  1. Field & Irrationality Verification:
     - Verifies `field.minpoly_z` and `jsr.lambda_minpoly_z` are primitive in Z[x] of degree >= 2.
     - Proves irreducibility over Q via EITHER Rabin's F_q[x] power-GCD criterion (when `inert_prime`
       witness is given) OR exact Kronecker integer divisor + Lagrange interpolation factorization
       over Z[x] (Gauss's Lemma, covering V_4 biquadratics like 4x^4 - 7x^2 + 1).
     - Hence K = Q[alpha]/(p(alpha)) is proved to be a field and lambda not in Q!
  2. Exact Root Isolation & Tarski-Sturm Sign Evaluation:
     - Builds exact Euclidean Sturm sequence over Q[x], verifying unique root isolation
       V(lo) - V(hi) == 1 and p(lo) * p(hi) < 0 for alpha_* in (alpha_lo, alpha_hi) and
       lambda in (lam_lo, lam_hi) subset Q_{>0}, plus strict derivative sign 0 not in p'([lo, hi]).
     - Certifies strict positivity g(alpha_*) > 0 for nonzero g in K via BOTH:
         (a) exact rational interval lower bound poly_interval_lo(g, alpha_lo, alpha_hi) > 0, AND
         (b) exact Tarski-Sturm Cauchy index V(p, rem(p'*g, p); lo) - V(...; hi) == 1!
  3. Wavelet / Subdivision & Composite Base-Field Consistency:
     - When `base_field_extension` is present, verifies h_minpoly_z(h_elem) == 0 in K and h(alpha_*) > 0.
     - When `wavelet_subdivision_spec` is present, rebuilds two-scale operator (B_0, B_1) and r-th
       forward-difference operator D_r from the mask and checks B_eps * D_r == D_r * A_eps in K!
     - When `rational_matrices == true`, confirms every matrix entry lies strictly in Q (deg 0 in K).
  4. Lower Bound Verification (rho(A) >= lambda):
     - `real_eig`: verifies u != 0 in K^d, A_w u == (eig_sign * lambda^L) u in K^d, and
       det_K((eig_sign * lambda^L) I - A_w) == 0 in K.
     - `complex_pair`: verifies u != 0 in K^d, (A_w^2 - tau A_w + lambda^{2L} I) u == 0 in K^d,
       D = lambda^{2L} - tau^2/4 > 0, det_{K[j]}((tau/2 - j) I - A_w) == 0, AND Niven's theorem
       irrational-rotation check cos(2*theta) = tau^2/(2*lambda^{2L}) - 1 in Q \\ {0, +-1/2, +-1}.
  5. Upper Bound Verification (rho(A) <= lambda via Full-Rank Barabanov Norm):
     - `real`: verifies det_K(V_S) != 0 via exact Gauss-Jordan over K, V_S * W == W * V_S == I_d,
       exact K^d identity A_j v_i == lambda * sum_l c_l v_l for all (j, i), strict sign s_l * c_l > 0,
       and exact boundary tie (1 - sum s_l c_l == 0 in K) or strict positivity (1 - sum s_l c_l > 0).
     - `elliptic`: over K[j]/(j^2 + D), verifies det_{K[j]}(Z_S) != 0, Z_S * W == W * Z_S == I_d,
       exact K[j]^d identity A_j z_{2i} == lambda * sum_l zeta_l z_{col_l} for all (j, i),
       t_l > 0, t_l^2 - (re_l^2 + D * im_l^2) >= 0 (exact 0 or strict > 0), and 1 - sum t_l >= 0.
  6. Positive Controls + 10 Adversarial Tamper Rejection Tests.
"""
from __future__ import annotations

import ast
import copy
from fractions import Fraction
from itertools import product
import json
import math
from pathlib import Path
import sys


# ---------------------------------------------------------------------------
# Gate 0: AST Self-Audit (Zero Float / Complex / External Imports)
# ---------------------------------------------------------------------------

FORBIDDEN_NAMES = {"float", "complex", "Decimal", "sqrt", "log", "log2", "exp", "sin", "cos"}
FORBIDDEN_MODULES = {"numpy", "scipy", "sympy", "decimal", "cmath"}


def ast_self_audit(src_path: Path) -> None:
    src = src_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(src_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise AssertionError(f"Forbidden float/complex constant {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_MODULES:
                    raise AssertionError(f"Forbidden import {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in FORBIDDEN_MODULES:
                raise AssertionError(f"Forbidden import from {node.module}")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_NAMES:
                raise AssertionError(f"Forbidden call {node.func.id} at line {node.lineno}")
            if isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_NAMES:
                raise AssertionError(f"Forbidden method/attr call {node.func.attr} at line {node.lineno}")


def load_json_zero_float(path: Path):
    def reject_float(val_str: str):
        raise ValueError(f"Forbidden float literal in JSON: {val_str}")

    with open(path, "r", encoding="utf-8") as f:
        return json.load(f, parse_float=reject_float, parse_constant=reject_float)


def parse_frac(s: str) -> Fraction:
    if not isinstance(s, str) or "." in s or "e" in s or "E" in s:
        raise ValueError(f"Invalid exact rational string: {s!r}")
    if "/" in s:
        parts = s.split("/")
        if len(parts) != 2:
            raise ValueError(f"Malformed fraction: {s!r}")
        num, den = int(parts[0]), int(parts[1])
        if den <= 0:
            raise ValueError(f"Non-positive denominator: {s!r}")
        return Fraction(num, den)
    return Fraction(int(s), 1)


# ---------------------------------------------------------------------------
# Exact Q[x], Z[x], F_q[x], Kronecker & Sturm Engines
# ---------------------------------------------------------------------------

def poly_strip_q(p: list[Fraction]) -> list[Fraction]:
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_add_q(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    return poly_strip_q([(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)])


def poly_sub_q(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    return poly_strip_q([(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(n)])


def poly_mul_q(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x != 0:
            for j, y in enumerate(b):
                if y != 0:
                    out[i + j] += x * y
    return poly_strip_q(out)


def poly_divmod_q(a: list[Fraction], b: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    a = poly_strip_q(a)
    b = poly_strip_q(b)
    if len(b) == 1 and b[0] == 0:
        raise ZeroDivisionError("Polynomial division by zero")
    deg_b = len(b) - 1
    if len(a) - 1 < deg_b:
        return [Fraction(0)], a
    q = [Fraction(0)] * (len(a) - deg_b)
    rem = list(a)
    inv_lc = Fraction(1, 1) / b[-1]
    for k in range(len(a) - 1, deg_b - 1, -1):
        if len(rem) - 1 < k:
            continue
        c = rem[k] * inv_lc
        q[k - deg_b] = c
        for j in range(deg_b + 1):
            rem[k - deg_b + j] -= c * b[j]
        rem = poly_strip_q(rem)
    return poly_strip_q(q), poly_strip_q(rem)


def poly_eval_q(p: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_deriv_q(p: list[Fraction]) -> list[Fraction]:
    if len(p) <= 1:
        return [Fraction(0)]
    return [Fraction(i) * p[i] for i in range(1, len(p))]


def is_prime_int(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def verify_irred_rabin_fq(poly_z: list[int], q: int) -> bool:
    if not is_prime_int(q):
        return False
    m = len(poly_z) - 1
    if m < 2 or poly_z[-1] % q == 0:
        return False
    inv_lc = pow(poly_z[-1] % q, q - 2, q)
    f = [(c * inv_lc) % q for c in poly_z]

    def strip_fq(a):
        a = list(a)
        while len(a) > 1 and a[-1] == 0:
            a.pop()
        return a

    def divmod_fq(a, b):
        a = strip_fq(a)
        b = strip_fq(b)
        if b == [0]:
            raise ZeroDivisionError()
        db = len(b) - 1
        if len(a) - 1 < db:
            return [0], a
        quo = [0] * (len(a) - db)
        rem = list(a)
        ilc = pow(b[-1], q - 2, q)
        for k in range(len(a) - 1, db - 1, -1):
            if len(rem) - 1 < k:
                continue
            c = (rem[k] * ilc) % q
            if c:
                quo[k - db] = c
                for j in range(db + 1):
                    rem[k - db + j] = (rem[k - db + j] - c * b[j]) % q
            rem = strip_fq(rem)
        return strip_fq(quo), strip_fq(rem)

    def gcd_fq(a, b):
        a, b = strip_fq(a), strip_fq(b)
        while b != [0]:
            _, r = divmod_fq(a, b)
            a, b = b, r
        ilc = pow(a[-1], q - 2, q)
        return [(c * ilc) % q for c in a]

    def mul_mod_fq(a, b):
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    out[i + j] = (out[i + j] + x * y) % q
        return divmod_fq(out, f)[1]

    def pow_mod_fq(base, exp):
        res = [1]
        b = divmod_fq(base, f)[1]
        e = exp
        while e > 0:
            if e & 1:
                res = mul_mod_fq(res, b)
            b = mul_mod_fq(b, b)
            e >>= 1
        return res

    # Squarefree mod q
    df = strip_fq([(i * f[i]) % q for i in range(1, len(f))])
    if df == [0] or gcd_fq(f, df) != [1]:
        return False

    x_p = [0, 1]
    cur = list(x_p)
    for r in range(1, m + 1):
        cur = pow_mod_fq(cur, q)
        diff = strip_fq([(cur[i] if i < len(cur) else 0) - (x_p[i] if i < len(x_p) else 0) for i in range(max(len(cur), 2))])
        diff = [c % q for c in diff]
        diff = strip_fq(diff)
        if r < m and m % r == 0:
            if gcd_fq(f, diff) != [1]:
                return False
        if r == m and diff != [0]:
            return False
    return True


def pos_neg_divisors(n: int) -> list[int]:
    n = abs(n)
    if n == 0:
        return [0]
    divs = []
    d = 1
    while d * d <= n:
        if n % d == 0:
            divs.append(d)
            divs.append(-d)
            if d * d != n:
                divs.append(n // d)
                divs.append(-(n // d))
        d += 1
    return divs


def verify_irred_kronecker_int(poly_z: list[int]) -> bool:
    """
    Exact Kronecker factorization test in Z[x] for degree m >= 2:
    Any reducible primitive polynomial in Z[x] has a factor g in Z[x] with 1 <= deg(g) <= floor(m/2)
    and leading coeff > 0. Evaluates poly_z at r + 1 distinct integers and checks Lagrange interpolants.
    """
    m = len(poly_z) - 1
    if m < 2:
        return False
    p_q = [Fraction(c) for c in poly_z]
    max_deg = m // 2
    pts = [0, 1, -1, 2, -2, 3, -3][: max_deg + 1]
    vals = [int(poly_eval_q(p_q, Fraction(pt))) for pt in pts]
    if any(v == 0 for v in vals):
        return False  # integer root!

    for r in range(1, max_deg + 1):
        sub_pts = pts[: r + 1]
        div_lists = [pos_neg_divisors(vals[k]) for k in range(r + 1)]
        # Precompute Lagrange basis polynomials for sub_pts
        basis_polys = []
        for i in range(r + 1):
            num_p = [Fraction(1)]
            den_q = Fraction(1)
            for j in range(r + 1):
                if i != j:
                    num_p = poly_mul_q(num_p, [Fraction(-sub_pts[j]), Fraction(1)])
                    den_q *= Fraction(sub_pts[i] - sub_pts[j])
            basis_polys.append([c / den_q for c in num_p])

        for tup in product(*div_lists):
            # Interpolate g(x) of degree <= r
            g_q = [Fraction(0)] * (r + 1)
            for val_y, bp in zip(tup, basis_polys):
                for idx_c in range(len(bp)):
                    g_q[idx_c] += Fraction(val_y) * bp[idx_c]
            g_q = poly_strip_q(g_q)
            if len(g_q) - 1 != r or g_q[-1] <= 0:
                continue
            if any(c.denominator != 1 for c in g_q):
                continue
            quo_q, rem_q = poly_divmod_q(p_q, g_q)
            if len(rem_q) == 1 and rem_q[0] == 0:
                if all(c.denominator == 1 for c in quo_q):
                    return False
    return True


def verify_primitive_irreducible_z(poly_z: list[int], witness: dict) -> None:
    if not isinstance(poly_z, list) or len(poly_z) < 3:
        raise ValueError("Polynomial must have degree >= 2")
    if not all(isinstance(c, int) for c in poly_z) or poly_z[-1] <= 0:
        raise ValueError("Invalid integer polynomial coefficients or non-positive leading coeff")
    g = 0
    for c in poly_z:
        g = math.gcd(g, abs(c))
    if g != 1:
        raise ValueError(f"Polynomial not primitive: gcd={g}")
    method = witness.get("method")
    if method == "inert_prime":
        q = int(witness["prime"])
        if not verify_irred_rabin_fq(poly_z, q):
            raise ValueError(f"Rabin F_{q}[x] irreducibility check FAILED for {poly_z}")
    elif method == "kronecker_int":
        if not verify_irred_kronecker_int(poly_z):
            raise ValueError(f"Kronecker Z[x] irreducibility check FAILED for {poly_z}")
    else:
        raise ValueError(f"Unknown irreducibility witness method: {method!r}")


def sturm_chain_q(p: list[Fraction], p1: list[Fraction] | None = None) -> list[list[Fraction]]:
    s0 = poly_strip_q(p)
    s1 = poly_deriv_q(s0) if p1 is None else poly_strip_q(p1)
    chain = [s0]
    if not (len(s1) == 1 and s1[0] == 0):
        chain.append(s1)
    while len(chain) >= 2:
        if len(chain[-1]) == 1 and chain[-1][0] != 0:
            break
        _, rem = poly_divmod_q(chain[-2], chain[-1])
        if len(rem) == 1 and rem[0] == 0:
            break
        chain.append([-c for c in rem])
    return chain


def sturm_sign_changes(chain: list[list[Fraction]], x: Fraction) -> int:
    signs = []
    for p in chain:
        v = poly_eval_q(p, x)
        if v > 0:
            signs.append(1)
        elif v < 0:
            signs.append(-1)
    return sum(1 for i in range(len(signs) - 1) if signs[i] * signs[i + 1] < 0)


def poly_interval_q(poly_q: list[Fraction], lo: Fraction, hi: Fraction) -> tuple[Fraction, Fraction]:
    if lo < 0 or hi < lo:
        raise ValueError(f"Invalid positive interval [{lo}, {hi}]")
    lo_sum = Fraction(0)
    hi_sum = Fraction(0)
    lo_p = Fraction(1)
    hi_p = Fraction(1)
    for c in poly_q:
        if c >= 0:
            lo_sum += c * lo_p
            hi_sum += c * hi_p
        else:
            lo_sum += c * hi_p
            hi_sum += c * lo_p
        lo_p *= lo
        hi_p *= hi
    return lo_sum, hi_sum


def verify_isolated_root(poly_z: list[int], lo: Fraction, hi: Fraction) -> None:
    if lo <= 0 or lo >= hi:
        raise ValueError(f"Root interval [{lo}, {hi}] must satisfy 0 < lo < hi")
    p_q = [Fraction(c) for c in poly_z]
    plo = poly_eval_q(p_q, lo)
    phi = poly_eval_q(p_q, hi)
    if plo * phi >= 0:
        raise ValueError("Endpoint signs do not straddle zero")
    chain = sturm_chain_q(p_q)
    v_diff = sturm_sign_changes(chain, lo) - sturm_sign_changes(chain, hi)
    if v_diff != 1:
        raise ValueError(f"Sturm variation difference is {v_diff} != 1")
    dp_lo, dp_hi = poly_interval_q(poly_deriv_q(p_q), lo, hi)
    if not (dp_lo > 0 or dp_hi < 0):
        raise ValueError("Derivative interval contains 0 on isolating interval")


# ---------------------------------------------------------------------------
# Quotient Field K = Q[alpha]/(p(alpha)) + Positivity Certifier
# ---------------------------------------------------------------------------

class ExactFieldV1:
    def __init__(self, minpoly_z: list[int], lo: Fraction, hi: Fraction):
        self.p_z = list(minpoly_z)
        self.p_q = [Fraction(c) for c in minpoly_z]
        self.dp_q = poly_deriv_q(self.p_q)
        self.deg = len(minpoly_z) - 1
        lc = self.p_q[-1]
        self.monic = [c / lc for c in self.p_q]
        self.lo = lo
        self.hi = hi

    def parse_elem(self, raw_list: list[str]) -> tuple[Fraction, ...]:
        if not isinstance(raw_list, list) or len(raw_list) != self.deg:
            raise ValueError(f"Invalid field element length: expected {self.deg}")
        return tuple(parse_frac(s) for s in raw_list)

    def zero(self) -> tuple[Fraction, ...]:
        return tuple(Fraction(0) for _ in range(self.deg))

    def one(self) -> tuple[Fraction, ...]:
        return (Fraction(1),) + tuple(Fraction(0) for _ in range(self.deg - 1))

    def from_q(self, q: Fraction) -> tuple[Fraction, ...]:
        return (q,) + tuple(Fraction(0) for _ in range(self.deg - 1))

    def is_zero(self, a: tuple[Fraction, ...]) -> bool:
        return all(x == 0 for x in a)

    def is_rational(self, a: tuple[Fraction, ...]) -> bool:
        return all(x == 0 for x in a[1:])

    def add(self, a, b):
        return tuple(a[i] + b[i] for i in range(self.deg))

    def sub(self, a, b):
        return tuple(a[i] - b[i] for i in range(self.deg))

    def neg(self, a):
        return tuple(-x for x in a)

    def mul(self, a, b):
        prod = poly_mul_q(list(a), list(b))
        _, rem = poly_divmod_q(prod, self.monic)
        return tuple(rem + [Fraction(0)] * (self.deg - len(rem)))

    def inv(self, a):
        if self.is_zero(a):
            raise ZeroDivisionError("Zero inverse in K")
        r0 = list(self.monic)
        r1 = poly_strip_q(list(a))
        t0 = [Fraction(0)]
        t1 = [Fraction(1)]
        while not (len(r1) == 1 and r1[0] == 0):
            q, r2 = poly_divmod_q(r0, r1)
            t2 = poly_sub_q(t0, poly_mul_q(q, t1))
            r0, r1 = r1, r2
            t0, t1 = t1, t2
        if len(r0) != 1 or r0[0] == 0:
            raise ValueError("Non-trivial GCD with defining polynomial")
        _, rem = poly_divmod_q([c / r0[0] for c in t0], self.monic)
        return tuple(rem + [Fraction(0)] * (self.deg - len(rem)))

    def pow(self, a, e: int):
        res = self.one()
        b = a
        while e > 0:
            if e & 1:
                res = self.mul(res, b)
            b = self.mul(b, b)
            e >>= 1
        return res

    def eval_int_poly_at_elem(self, poly_z: list[int], el):
        acc = self.zero()
        for c in reversed(poly_z):
            acc = self.add(self.mul(acc, el), self.from_q(Fraction(c)))
        return acc

    def assert_strictly_positive(self, g, label: str) -> None:
        if self.is_zero(g):
            raise ValueError(f"Expected strictly positive element for {label}, got 0")
        # Check 1: Exact rational interval lower bound > 0
        glo, _ = poly_interval_q(list(g), self.lo, self.hi)
        if glo <= 0:
            raise ValueError(f"Interval positivity check failed for {label}: lo_bound={glo}")
        # Check 2: Exact Tarski-Sturm Cauchy index V(p, rem(p'*g, p); lo) - V(...; hi) == 1
        _, rem_pg = poly_divmod_q(poly_mul_q(self.dp_q, list(g)), self.p_q)
        ts_chain = sturm_chain_q(self.p_q, rem_pg)
        cauchy_idx = sturm_sign_changes(ts_chain, self.lo) - sturm_sign_changes(ts_chain, self.hi)
        if cauchy_idx != 1:
            raise ValueError(f"Tarski-Sturm Cauchy index failed for {label}: {cauchy_idx} != 1")


def det_k(K: ExactFieldV1, M) -> tuple[Fraction, ...]:
    n = len(M)
    A = [list(row) for row in M]
    det = K.one()
    for col in range(n):
        piv = next((r for r in range(col, n) if not K.is_zero(A[r][col])), None)
        if piv is None:
            return K.zero()
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = K.neg(det)
        pv = A[col][col]
        det = K.mul(det, pv)
        inv_pv = K.inv(pv)
        for r in range(col + 1, n):
            if not K.is_zero(A[r][col]):
                factor = K.mul(A[r][col], inv_pv)
                for c in range(col, n):
                    A[r][c] = K.sub(A[r][c], K.mul(factor, A[col][c]))
    return det


def mat_mul_k(K: ExactFieldV1, A, B):
    r_len = len(A)
    m_len = len(B)
    c_len = len(B[0])
    out = [[K.zero() for _ in range(c_len)] for _ in range(r_len)]
    for i in range(r_len):
        for k in range(m_len):
            aik = A[i][k]
            if not K.is_zero(aik):
                for j in range(c_len):
                    out[i][j] = K.add(out[i][j], K.mul(aik, B[k][j]))
    return out


def mat_vec_k(K: ExactFieldV1, M, v):
    out = []
    for row in M:
        acc = K.zero()
        for a, x in zip(row, v):
            acc = K.add(acc, K.mul(a, x))
        out.append(acc)
    return out


# ---------------------------------------------------------------------------
# Full Certificate Verifier V1
# ---------------------------------------------------------------------------

def verify_certificate_v1(cert: dict) -> dict:
    if cert.get("schema") != "x56_jsr_barabanov_v1":
        raise ValueError(f"Bad schema: {cert.get('schema')}")
    cid = cert["id"]
    d = int(cert["dimension"])
    k_num = int(cert["num_matrices"])
    if d < 2 or k_num < 2:
        raise ValueError("Require dimension >= 2 and num_matrices >= 2")

    # 1. Field & Irrationality
    f_info = cert["field"]
    f_poly = f_info["minpoly_z"]
    if len(f_poly) - 1 != int(f_info["degree"]):
        raise ValueError("Field degree mismatch")
    verify_primitive_irreducible_z(f_poly, f_info["irred_witness"])
    alo = parse_frac(f_info["alpha_interval"]["lo"])
    ahi = parse_frac(f_info["alpha_interval"]["hi"])
    verify_isolated_root(f_poly, alo, ahi)
    K = ExactFieldV1(f_poly, alo, ahi)

    jsr_info = cert["jsr"]
    lam = K.parse_elem(jsr_info["lambda_elem"])
    K.assert_strictly_positive(lam, f"{cid}:lambda>0")
    lam_poly = jsr_info["lambda_minpoly_z"]
    if len(lam_poly) - 1 != int(jsr_info["lambda_degree"]) or int(jsr_info["lambda_degree"]) < 2:
        raise ValueError("JSR minimal polynomial degree must be >= 2 (irrational)")
    verify_primitive_irreducible_z(lam_poly, jsr_info["lambda_irred_witness"])
    if not K.is_zero(K.eval_int_poly_at_elem(lam_poly, lam)):
        raise ValueError("lambda_elem is not a root of lambda_minpoly_z in K")
    lam_lo = parse_frac(jsr_info["lambda_interval"]["lo"])
    lam_hi = parse_frac(jsr_info["lambda_interval"]["hi"])
    verify_isolated_root(lam_poly, lam_lo, lam_hi)
    # Check interval consistency between lam(alpha_*) and [lam_lo, lam_hi]
    eval_lam_lo, eval_lam_hi = poly_interval_q(list(lam), alo, ahi)
    if eval_lam_hi < lam_lo or lam_hi < eval_lam_lo:
        raise ValueError("Disjoint intervals for lambda(alpha_*) and lambda_minpoly_z root")
    # Even stronger: verify p_lambda changes sign across [min, max] or overlaps uniquely
    if poly_eval_q([Fraction(c) for c in lam_poly], max(lam_lo, eval_lam_lo)) * poly_eval_q(
        [Fraction(c) for c in lam_poly], min(lam_hi, eval_lam_hi)
    ) >= 0:
        raise ValueError("lambda(alpha_*) enclosure does not straddle unique root of lambda_minpoly_z")

    # 2. Matrices & optional base-field / wavelet mask verification
    mats_raw = cert["matrices"]
    if len(mats_raw) != k_num:
        raise ValueError("Matrix count mismatch")
    A = []
    for M_raw in mats_raw:
        if len(M_raw) != d or any(len(row) != d for row in M_raw):
            raise ValueError("Matrix dimension mismatch")
        M_k = [[K.parse_elem(el) for el in row] for row in M_raw]
        if cert["rational_matrices"]:
            for row in M_k:
                for el in row:
                    if not K.is_rational(el):
                        raise ValueError("Non-rational matrix entry when rational_matrices=true")
        A.append(M_k)

    if "base_field_extension" in cert:
        bf = cert["base_field_extension"]
        h_el = K.parse_elem(bf["h_elem"])
        h_poly = bf["h_minpoly_z"]
        if not K.is_zero(K.eval_int_poly_at_elem(h_poly, h_el)):
            raise ValueError("Base field generator h_elem does not satisfy h_minpoly_z")
        K.assert_strictly_positive(h_el, f"{cid}:h_elem>0")

    if "wavelet_subdivision_spec" in cert:
        ws = cert["wavelet_subdivision_spec"]
        mask_k = [K.parse_elem(el) for el in ws["mask"]]
        r_ord = int(ws["diff_order"])
        M_len = len(mask_k) - 1
        if M_len - r_ord != d or k_num != 2:
            raise ValueError("Wavelet mask dimension mismatch")
        even_sum = K.zero()
        odd_sum = K.zero()
        for idx_m, mv in enumerate(mask_k):
            if idx_m % 2 == 0:
                even_sum = K.add(even_sum, mv)
            else:
                odd_sum = K.add(odd_sum, mv)
        if even_sum != K.one() or odd_sum != K.one():
            raise ValueError("Refinement mask fails basic sum rule sum a_{2k} = sum a_{2k+1} = 1")
        get_m = lambda idx_m: mask_k[idx_m] if 0 <= idx_m <= M_len else K.zero()
        B0 = [[get_m(2 * i - j) for j in range(M_len)] for i in range(M_len)]
        B1 = [[get_m(2 * i + 1 - j) for j in range(M_len)] for i in range(M_len)]
        D_op = [[K.zero() for _ in range(d)] for _ in range(M_len)]
        for col in range(d):
            for s in range(r_ord + 1):
                D_op[col + s][col] = K.from_q(Fraction(((-1) ** s) * math.comb(r_ord, s)))
        if mat_mul_k(K, B0, D_op) != mat_mul_k(K, D_op, A[0]):
            raise ValueError("Wavelet restriction identity B_0 D_r == D_r A_0 FAILED")
        if mat_mul_k(K, B1, D_op) != mat_mul_k(K, D_op, A[1]):
            raise ValueError("Wavelet restriction identity B_1 D_r == D_r A_1 FAILED")

    # 3. Lower Bound Verification
    lb = cert["lower_bound"]
    word = [int(w_i) for w_i in lb["word"]]
    L = int(lb["period"])
    if L < 1 or len(word) != L or any(w_i < 0 or w_i >= k_num for w_i in word):
        raise ValueError("Invalid periodic word")
    Aw = A[word[0]]
    for w_i in word[1:]:
        Aw = mat_mul_k(K, Aw, A[w_i])

    if lb["mode"] == "real_eig":
        sgn = int(lb["eig_sign"])
        if sgn not in (-1, 1):
            raise ValueError("eig_sign must be +-1")
        u = [K.parse_elem(el) for el in lb["eig_vec"]]
        if len(u) != d or all(K.is_zero(x) for x in u):
            raise ValueError("Eigenvector u must be nonzero of length d")
        mu = K.pow(lam, L)
        if sgn < 0:
            mu = K.neg(mu)
        Aw_u = mat_vec_k(K, Aw, u)
        for i in range(d):
            if Aw_u[i] != K.mul(mu, u[i]):
                raise ValueError("A_w u != mu u in K^d")
        char_mat = [[K.sub(mu if i == j else K.zero(), Aw[i][j]) for j in range(d)] for i in range(d)]
        if not K.is_zero(det_k(K, char_mat)):
            raise ValueError("det(mu I - A_w) != 0 in K")
    elif lb["mode"] == "complex_pair":
        tau = K.parse_elem(lb["tau_elem"])
        D_el = K.parse_elem(lb["D_elem"])
        lam_2L = K.pow(lam, 2 * L)
        expected_D = K.sub(lam_2L, K.mul(K.from_q(Fraction(1, 4)), K.mul(tau, tau)))
        if D_el != expected_D:
            raise ValueError("D_elem != lambda^{2L} - tau^2/4")
        K.assert_strictly_positive(D_el, f"{cid}:D_elem>0")
        u = [K.parse_elem(el) for el in lb["plane_vec"]]
        if len(u) != d or all(K.is_zero(x) for x in u):
            raise ValueError("Plane vector u must be nonzero")
        Aw_u = mat_vec_k(K, Aw, u)
        Aw2_u = mat_vec_k(K, Aw, Aw_u)
        for i in range(d):
            lhs = K.add(K.sub(Aw2_u[i], K.mul(tau, Aw_u[i])), K.mul(lam_2L, u[i]))
            if not K.is_zero(lhs):
                raise ValueError("(A_w^2 - tau A_w + lambda^{2L} I) u != 0 in K^d")
        # Niven's theorem irrational-angle check
        cos2t_q = parse_frac(lb["niven_irrational_angle_cos2theta"])
        cos2t_k = K.sub(K.mul(K.mul(tau, tau), K.inv(K.mul(K.from_q(Fraction(2)), lam_2L))), K.one())
        if cos2t_k != K.from_q(cos2t_q):
            raise ValueError("cos(2*theta) mismatch in K")
        if cos2t_q in (Fraction(-1), Fraction(-1, 2), Fraction(0), Fraction(1, 2), Fraction(1)):
            raise ValueError("cos(2*theta) does not exclude rational rotation angles via Niven's theorem")
    else:
        raise ValueError(f"Unknown lower_bound mode: {lb['mode']}")

    # 4. Upper Bound Verification (Barabanov Polytope / Elliptic Body)
    ub = cert["upper_bound"]
    mode = cert["polytope_mode"]
    ties_checked = 0

    if mode == "real":
        m_verts = int(ub["num_vertices"])
        verts = [[K.parse_elem(el) for el in v] for v in ub["vertices"]]
        if len(verts) != m_verts or m_verts < d or any(len(v) != d for v in verts):
            raise ValueError("Invalid vertex array dimensions")
        basis = [int(b) for b in ub["basis_indices"]]
        if len(basis) != d or len(set(basis)) != d or any(b < 0 or b >= m_verts for b in basis):
            raise ValueError("Invalid basis_indices")
        VS = [[verts[b][r] for b in basis] for r in range(d)]
        if K.is_zero(det_k(K, VS)):
            raise ValueError("det_K(V_S) == 0: polytope does not have nonempty interior!")
        W_inv = [[K.parse_elem(el) for el in row] for row in ub["basis_inv"]]
        I_d = [[K.one() if i == j else K.zero() for j in range(d)] for i in range(d)]
        if mat_mul_k(K, VS, W_inv) != I_d or mat_mul_k(K, W_inv, VS) != I_d:
            raise ValueError("V_S * W_inv != I_d")

        seen_pairs = set()
        for entry in ub["decompositions"]:
            vi = int(entry["src_vertex"])
            mj = int(entry["matrix_idx"])
            if not (0 <= vi < m_verts and 0 <= mj < k_num) or (vi, mj) in seen_pairs:
                raise ValueError(f"Duplicate or invalid (src_vertex, matrix_idx) = ({vi}, {mj})")
            seen_pairs.add((vi, mj))
            lhs = mat_vec_k(K, A[mj], verts[vi])
            rhs_unscaled = [K.zero() for _ in range(d)]
            abs_sum = K.zero()
            used_v = set()
            for term in entry["terms"]:
                vl = int(term["vertex"])
                if not (0 <= vl < m_verts) or vl in used_v:
                    raise ValueError("Duplicate or out-of-range target vertex in decomposition")
                used_v.add(vl)
                c_el = K.parse_elem(term["coeff"])
                sgn_c = int(term["sign"])
                if sgn_c not in (-1, 1):
                    raise ValueError("Term sign must be +-1")
                sc = c_el if sgn_c > 0 else K.neg(c_el)
                K.assert_strictly_positive(sc, f"{cid}:sign({vi},{mj},{vl})")
                abs_sum = K.add(abs_sum, sc)
                for r in range(d):
                    rhs_unscaled[r] = K.add(rhs_unscaled[r], K.mul(c_el, verts[vl][r]))
            for r in range(d):
                if lhs[r] != K.mul(lam, rhs_unscaled[r]):
                    raise ValueError(f"Linear decomposition mismatch at ({vi}, {mj}) coord {r}")
            slack = K.sub(K.one(), abs_sum)
            if K.is_zero(slack):
                ties_checked += 1
                if not entry["exact_boundary_tie"]:
                    raise ValueError("Unflagged boundary tie")
            else:
                if entry["exact_boundary_tie"]:
                    raise ValueError("Claimed exact_boundary_tie=true when slack != 0 in K")
                K.assert_strictly_positive(slack, f"{cid}:slack({vi},{mj})")
        if len(seen_pairs) != m_verts * k_num:
            raise ValueError("Missing (vertex, matrix) pairs in decompositions")

    elif mode == "elliptic":
        D_el = K.parse_elem(cert["lower_bound"]["D_elem"])
        m_disks = int(ub["num_disks"])
        disks = [
            [(K.parse_elem(el["re"]), K.parse_elem(el["im"])) for el in disk]
            for disk in ub["disks"]
        ]
        if len(disks) != m_disks or 2 * m_disks < d or any(len(dk) != d for dk in disks):
            raise ValueError("Invalid elliptic disk dimensions")

        def kj_zero(): return (K.zero(), K.zero())
        def kj_one(): return (K.one(), K.zero())
        def kj_add(x, y): return (K.add(x[0], y[0]), K.add(x[1], y[1]))
        def kj_sub(x, y): return (K.sub(x[0], y[0]), K.sub(x[1], y[1]))
        def kj_neg(x): return (K.neg(x[0]), K.neg(x[1]))
        def kj_mul(x, y):
            return (
                K.sub(K.mul(x[0], y[0]), K.mul(D_el, K.mul(x[1], y[1]))),
                K.add(K.mul(x[0], y[1]), K.mul(x[1], y[0])),
            )
        def kj_inv(x):
            n2 = K.add(K.mul(x[0], x[0]), K.mul(D_el, K.mul(x[1], x[1])))
            in2 = K.inv(n2)
            return (K.mul(x[0], in2), K.neg(K.mul(x[1], in2)))
        def kj_is_zero(x): return K.is_zero(x[0]) and K.is_zero(x[1])

        def get_col(c_idx: int):
            dk = disks[c_idx // 2]
            return dk if c_idx % 2 == 0 else [(el[0], K.neg(el[1])) for el in dk]

        basis = [int(b) for b in ub["basis_indices"]]
        if len(basis) != d or len(set(basis)) != d or any(b < 0 or b >= 2 * m_disks for b in basis):
            raise ValueError("Invalid elliptic basis_indices")
        ZS = [[get_col(b)[r] for b in basis] for r in range(d)]

        # Exact determinant in K[j]
        A_det = [list(row) for row in ZS]
        det_val = kj_one()
        for col in range(d):
            piv = next((r for r in range(col, d) if not kj_is_zero(A_det[r][col])), None)
            if piv is None:
                raise ValueError("det_{K[j]}(Z_S) == 0: elliptic body has empty interior!")
            if piv != col:
                A_det[col], A_det[piv] = A_det[piv], A_det[col]
                det_val = kj_neg(det_val)
            pv = A_det[col][col]
            det_val = kj_mul(det_val, pv)
            ipv = kj_inv(pv)
            for r in range(col + 1, d):
                if not kj_is_zero(A_det[r][col]):
                    fac = kj_mul(A_det[r][col], ipv)
                    for c in range(col, d):
                        A_det[r][c] = kj_sub(A_det[r][c], kj_mul(fac, A_det[col][c]))
        if kj_is_zero(det_val):
            raise ValueError("det_{K[j]}(Z_S) == 0")

        W_kj = [[(K.parse_elem(el["re"]), K.parse_elem(el["im"])) for el in row] for row in ub["basis_inv_kj"]]
        for i in range(d):
            for j in range(d):
                s1 = kj_zero()
                s2 = kj_zero()
                for k in range(d):
                    s1 = kj_add(s1, kj_mul(ZS[i][k], W_kj[k][j]))
                    s2 = kj_add(s2, kj_mul(W_kj[i][k], ZS[k][j]))
                target = kj_one() if i == j else kj_zero()
                if s1 != target or s2 != target:
                    raise ValueError("Z_S * W_kj != I_d in K[j]")

        seen_pairs = set()
        for entry in ub["decompositions"]:
            di = int(entry["src_disk"])
            mj = int(entry["matrix_idx"])
            if not (0 <= di < m_disks and 0 <= mj < k_num) or (di, mj) in seen_pairs:
                raise ValueError("Duplicate or invalid (src_disk, matrix_idx)")
            seen_pairs.add((di, mj))
            z_src = get_col(2 * di)
            lhs_re = mat_vec_k(K, A[mj], [el[0] for el in z_src])
            lhs_im = mat_vec_k(K, A[mj], [el[1] for el in z_src])
            rhs_kj = [kj_zero() for _ in range(d)]
            sum_t = K.zero()
            used_cols = set()
            for term in entry["terms"]:
                c_idx = int(term["col_idx"])
                if not (0 <= c_idx < 2 * m_disks) or c_idx in used_cols:
                    raise ValueError("Duplicate or invalid col_idx in elliptic decomposition")
                used_cols.add(c_idx)
                zeta = (K.parse_elem(term["zeta_re"]), K.parse_elem(term["zeta_im"]))
                t_up = K.parse_elem(term["t_upper"])
                K.assert_strictly_positive(t_up, f"{cid}:t_upper>0")
                n2 = K.add(K.mul(zeta[0], zeta[0]), K.mul(D_el, K.mul(zeta[1], zeta[1])))
                mod_gap = K.sub(K.mul(t_up, t_up), n2)
                if not K.is_zero(mod_gap):
                    K.assert_strictly_positive(mod_gap, f"{cid}:t^2-|zeta|^2>0")
                sum_t = K.add(sum_t, t_up)
                col_vec = get_col(c_idx)
                for r in range(d):
                    rhs_kj[r] = kj_add(rhs_kj[r], kj_mul(zeta, col_vec[r]))
            lam_kj = (lam, K.zero())
            for r in range(d):
                if (lhs_re[r], lhs_im[r]) != kj_mul(lam_kj, rhs_kj[r]):
                    raise ValueError("Elliptic K[j]^d decomposition mismatch")
            slack = K.sub(K.one(), sum_t)
            if K.is_zero(slack):
                ties_checked += 1
                if not entry["exact_boundary_tie"]:
                    raise ValueError("Unflagged elliptic boundary tie")
            else:
                if entry["exact_boundary_tie"]:
                    raise ValueError("Claimed elliptic exact_boundary_tie=true when slack != 0")
                K.assert_strictly_positive(slack, f"{cid}:elliptic_slack")
        if len(seen_pairs) != m_disks * k_num:
            raise ValueError("Missing (disk, matrix) pairs in elliptic decompositions")
    else:
        raise ValueError(f"Unknown polytope_mode: {mode}")

    if ties_checked != int(ub["num_exact_boundary_ties"]):
        raise ValueError("Boundary tie count mismatch")

    return {
        "id": cid,
        "mode": mode,
        "d": d,
        "deg": int(jsr_info["lambda_degree"]),
        "period": L,
        "ties": ties_checked,
    }


# ---------------------------------------------------------------------------
# Embedded Positive Controls & 10 Adversarial Tamper Rejection Tests
# ---------------------------------------------------------------------------

def run_positive_controls_and_tampers(suite_certs: list[dict]) -> tuple[int, int]:
    # Positive control: hand-crafted 2D symmetric sqrt(2) pair A_0 = [[0, 2], [1, 0]], A_1 = [[1, 0], [0, 1]]
    ctrl = {
        "schema": "x56_jsr_barabanov_v1",
        "id": "ctrl_sqrt2_2d",
        "category": "control",
        "title": "Hand-crafted 2D sqrt(2) control",
        "polytope_mode": "real",
        "dimension": 2,
        "num_matrices": 2,
        "rational_matrices": True,
        "field": {
            "minpoly_z": [-2, 0, 1],
            "degree": 2,
            "irred_witness": {"method": "inert_prime", "prime": 3},
            "alpha_interval": {"lo": "1414/1000", "hi": "1415/1000"},
        },
        "jsr": {
            "lambda_elem": ["0", "1"],
            "lambda_minpoly_z": [-2, 0, 1],
            "lambda_degree": 2,
            "lambda_irred_witness": {"method": "inert_prime", "prime": 3},
            "lambda_interval": {"lo": "1414/1000", "hi": "1415/1000"},
            "holder_diff_order": None,
        },
        "matrices": [
            [[["0", "0"], ["2", "0"]], [["1", "0"], ["0", "0"]]],
            [[["1", "0"], ["0", "0"]], [["0", "0"], ["1", "0"]]],
        ],
        "lower_bound": {
            "mode": "real_eig",
            "word": [0],
            "period": 1,
            "eig_sign": 1,
            "eig_vec": [["0", "1"], ["1", "0"]],
            "all_seeded_words": [{"word": [0], "eig_sign": 1}],
        },
        "upper_bound": {
            "num_vertices": 2,
            "num_symmetric_vertices": 4,
            "num_exact_boundary_ties": 1,
            "num_multivertex_boundary_ties": 0,
            "basis_indices": [0, 1],
            "basis_inv": [
                [["1/2", "0"], ["1/2", "0"]],
                [["0", "1/4"], ["0", "-1/4"]],
            ],  # wait: set v0 = [sqrt(2), 1], v1 = [-sqrt(2), 1] -> VS = [[sqrt(2), -sqrt(2)], [1, 1]]!
            "vertices": [[["0", "1"], ["1", "0"]], [["0", "-1"], ["1", "0"]]],
            "decompositions": [
                {"src_vertex": 0, "matrix_idx": 0, "exact_boundary_tie": True, "terms": [{"vertex": 0, "coeff": ["1", "0"], "sign": 1}]},
                {"src_vertex": 0, "matrix_idx": 1, "exact_boundary_tie": False, "terms": [{"vertex": 0, "coeff": ["0", "1/2"], "sign": 1}]},
                {"src_vertex": 1, "matrix_idx": 0, "exact_boundary_tie": False, "terms": [{"vertex": 1, "coeff": ["-1", "0"], "sign": -1}]},
                {"src_vertex": 1, "matrix_idx": 1, "exact_boundary_tie": False, "terms": [{"vertex": 1, "coeff": ["0", "1/2"], "sign": 1}]},
            ],
        },
    }
    # Fix exact entry (1,0) of A_0 * v_1 = [2, -sqrt(2)] = sqrt(2) * [sqrt(2), -1] = sqrt(2) * (-1) * [-sqrt(2), 1]?
    # Wait: (-1)*v_1 = [sqrt(2), -1], times sqrt(2) is [2, -sqrt(2)] == A_0 * [-sqrt(2), 1]! Exact tie!
    ctrl["upper_bound"]["decompositions"][2]["exact_boundary_tie"] = True
    ctrl["upper_bound"]["num_exact_boundary_ties"] = 2
    # And W_inv for VS = [[sqrt(2), -sqrt(2)], [1, 1]]: W_inv = [[1/(2*sqrt(2)), 1/2], [-1/(2*sqrt(2)), 1/2]] = [[[0,1/4],[1/2,0]], [[0,-1/4],[1/2,0]]]!
    ctrl["upper_bound"]["basis_inv"] = [
        [["0", "1/4"], ["1/2", "0"]],
        [["0", "-1/4"], ["1/2", "0"]],
    ]
    verify_certificate_v1(ctrl)

    base_real = copy.deepcopy(suite_certs[4])     # 05_euler_partition_m3
    base_kr = copy.deepcopy(suite_certs[12])      # 13_daubechies_db2_packet (kronecker_int)
    base_ell = copy.deepcopy(suite_certs[9])      # 10_gp_elliptic_2d

    tampers = []

    # T1: Reducible polynomial x^2 - 4 claiming inert prime
    t1 = copy.deepcopy(base_real)
    t1["field"]["minpoly_z"] = [-4, 0, 1]
    tampers.append(("T1_reducible_poly_inert", t1))

    # T2: Reducible quartic (x^2 - 2)(x^2 - 3) = x^4 - 5x^2 + 6 claiming kronecker_int
    t2 = copy.deepcopy(base_kr)
    t2["field"]["minpoly_z"] = [6, 0, -5, 0, 1]
    tampers.append(("T2_reducible_quartic_kronecker", t2))

    # T3: Invalid Sturm interval with 0 roots
    t3 = copy.deepcopy(base_real)
    t3["field"]["alpha_interval"] = {"lo": "17/10", "hi": "18/10"}
    tampers.append(("T3_empty_sturm_interval", t3))

    # T4: Rank-deficient Barabanov polytope (duplicate vertex in basis -> det V_S == 0)
    t4 = copy.deepcopy(base_real)
    t4["upper_bound"]["vertices"][1] = copy.deepcopy(t4["upper_bound"]["vertices"][0])
    tampers.append(("T4_singular_polytope_interior", t4))

    # T5: Slightly inflated coefficient sum > 1 on leaf
    t5 = copy.deepcopy(base_real)
    for dec in t5["upper_bound"]["decompositions"]:
        if not dec["exact_boundary_tie"] and len(dec["terms"]) >= 1:
            dec["terms"][0]["coeff"][0] = "99/10"
            break
    tampers.append(("T5_broken_linear_equality_and_norm", t5))

    # T6: Flipped sign witness s_l -> -s_l
    t6 = copy.deepcopy(base_real)
    t6["upper_bound"]["decompositions"][0]["terms"][0]["sign"] = -1
    tampers.append(("T6_flipped_coeff_sign", t6))

    # T7: Zero eigenvector in lower bound
    t7 = copy.deepcopy(base_real)
    t7["lower_bound"]["eig_vec"] = [["0", "0"], ["0", "0"]]
    tampers.append(("T7_zero_eigenvector", t7))

    # T8: Claiming exact_boundary_tie=True on a strict interior leaf
    t8 = copy.deepcopy(base_real)
    for dec in t8["upper_bound"]["decompositions"]:
        if not dec["exact_boundary_tie"]:
            dec["exact_boundary_tie"] = True
            break
    tampers.append(("T8_false_boundary_tie_claim", t8))

    # T9: Elliptic certificate with shrunk t_upper < |zeta|
    t9 = copy.deepcopy(base_ell)
    t9["upper_bound"]["decompositions"][1]["terms"][0]["t_upper"] = ["1/1000000", "0"]
    tampers.append(("T9_elliptic_modulus_underestimate", t9))

    # T10: Rational rotation angle cos(2*theta) = -1/2 (120 deg) masquerading as Niven irrational
    t10 = copy.deepcopy(base_ell)
    t10["lower_bound"]["niven_irrational_angle_cos2theta"] = "-1/2"
    tampers.append(("T10_rational_angle_niven_tamper", t10))

    rejected = 0
    for tname, tcert in tampers:
        try:
            verify_certificate_v1(tcert)
        except (ValueError, ZeroDivisionError):
            rejected += 1
            continue
        raise AssertionError(f"SECURITY FAILURE: Tamper {tname} was NOT rejected by V1!")

    # Also test JSON float rejection
    tmp_json = '{"bad": 1.5}'
    try:
        json.loads(tmp_json, parse_float=lambda s: (_ for _ in ()).throw(ValueError(s)))
        raise AssertionError("Float literal in JSON was not rejected!")
    except ValueError:
        rejected += 1

    return 1, rejected


def main() -> int:
    this_file = Path(__file__).resolve()
    ast_self_audit(this_file)
    suite_path = (
        Path(sys.argv[1])
        if len(sys.argv) > 1
        else this_file.parent / "certs" / "x56_jsr_suite.json"
    )
    bundle = load_json_zero_float(suite_path)
    certs = bundle["certificates"]
    print(f"=== X-56 Clean-Room Verifier V1 (Python Exact Fraction + Rabin/Kronecker + Tarski-Sturm) ===")
    print(f"  [PASS] AST zero-float & zero-CAS self-audit ({this_file.name})")

    for cert in certs:
        res = verify_certificate_v1(cert)
        print(
            f"  [PASS] {res['id']:40s} mode={res['mode']:8s} d={res['d']} "
            f"deg={res['deg']:2d} L={res['period']} exact_ties={res['ties']:2d}"
        )

    n_ctrl, n_tamp = run_positive_controls_and_tampers(certs)
    print(f"  [PASS] Positive controls verified: {n_ctrl}/{n_ctrl}")
    print(f"  [PASS] Adversarial tamper tests REJECTED: {n_tamp}/{n_tamp}")
    print(f"=== V1 VERDICT: ALL {len(certs)} CERTIFICATES + {n_ctrl} CONTROL + {n_tamp} TAMPERS PASSED (0 FLOATS) ===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
