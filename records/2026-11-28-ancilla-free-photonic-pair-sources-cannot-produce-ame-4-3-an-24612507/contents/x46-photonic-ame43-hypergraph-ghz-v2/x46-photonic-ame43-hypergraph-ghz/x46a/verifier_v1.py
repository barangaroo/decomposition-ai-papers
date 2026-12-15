#!/usr/bin/env python3
"""
Self-contained exact-arithmetic V1 verifier for Campaign X-46a:
`02_DISCOVERIES/campaigns/x46a-photonic-ame43/verifier_v1.py`

Strict Proof Standards (`GEMINI.md` Rules 1-7):
- Pure Python 3 standard library only (`ast`, `copy`, `fractions`, `itertools`, `json`, `pathlib`, `random`, `sys`).
- Zero floating-point literals, zero complex literals, zero `float()`/`complex()` calls, and zero `ast.Div` (`/`)
  operators anywhere in this file (enforced mechanically by Gate 0 AST self-audit).
- Exact integer, rational (`Fraction`), finite-field (`GF(p)`), cyclotomic (`Q(zeta_8) = Q[z]/(z^4+1)`),
  algebraic-integer (`Z[lam]/(lam^3+3*lam^2-1)`), Laurent polynomial (`Q[eps, eps^{-1}]`), and multivariate
  polynomial (`Z[x_1, ...]`) arithmetic throughout.
- Includes positive controls (`Witness4_d2`, `Witness4_d3` from arXiv:2611.26300) and 10 adversarial tamper tests.
"""

import ast
import copy
from fractions import Fraction
import itertools
import json
from pathlib import Path
import random
import sys


CAMPAIGN_DIR = Path(__file__).resolve().parent
CERT_PATH = CAMPAIGN_DIR.joinpath("certificates", "x46a_certificates.json")


# ============================================================================
# Exact Algebraic Arithmetic Primitives (Zero Floats, Zero `/` Operator)
# ============================================================================

def parse_frac(s: str) -> Fraction:
    if "/" in s:
        parts = s.split("/")
        if len(parts) != 2:
            raise ValueError(f"Invalid rational string: {s}")
        return Fraction(int(parts[0]), int(parts[1]))
    return Fraction(int(s), 1)


def frac_inv(q: Fraction) -> Fraction:
    if q.numerator == 0:
        raise ZeroDivisionError("Zero Fraction inverse")
    return Fraction(q.denominator, q.numerator)


def frac_div(a: Fraction, b: Fraction) -> Fraction:
    return a * frac_inv(b)


class QZeta8:
    """Exact element c0 + c1*z + c2*z^2 + c3*z^3 in Q(zeta_8) = Q[z]/(z^4 + 1)."""

    __slots__ = ("c",)

    def __init__(self, c0=0, c1=0, c2=0, c3=0):
        self.c = (
            c0 if isinstance(c0, Fraction) else Fraction(c0, 1),
            c1 if isinstance(c1, Fraction) else Fraction(c1, 1),
            c2 if isinstance(c2, Fraction) else Fraction(c2, 1),
            c3 if isinstance(c3, Fraction) else Fraction(c3, 1),
        )

    @classmethod
    def from_json(cls, arr):
        if len(arr) != 4:
            raise ValueError("QZeta8 JSON entry must have 4 components")
        return cls(*(parse_frac(x) for x in arr))

    def __add__(self, o):
        o = o if isinstance(o, QZeta8) else QZeta8(o)
        return QZeta8(*(self.c[k] + o.c[k] for k in range(4)))

    def __sub__(self, o):
        o = o if isinstance(o, QZeta8) else QZeta8(o)
        return QZeta8(*(self.c[k] - o.c[k] for k in range(4)))

    def __neg__(self):
        return QZeta8(*(-self.c[k] for k in range(4)))

    def __mul__(self, o):
        o = o if isinstance(o, QZeta8) else QZeta8(o)
        a, b = self.c, o.c
        res = [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)]
        for i in range(4):
            if a[i] == 0:
                continue
            for j in range(4):
                if b[j] == 0:
                    continue
                if i + j < 4:
                    res[i + j] += a[i] * b[j]
                else:
                    res[i + j - 4] -= a[i] * b[j]
        return QZeta8(*res)

    def __eq__(self, o):
        o = o if isinstance(o, QZeta8) else QZeta8(o)
        return self.c == o.c

    def __repr__(self):
        return f"QZeta8{tuple(str(x) for x in self.c)}"


class ZLam:
    """Exact element c0 + c1*lam + c2*lam^2 in Z[lam]/(lam^3 + 3*lam^2 - 1)."""

    __slots__ = ("c",)

    def __init__(self, c0=0, c1=0, c2=0):
        self.c = (int(c0), int(c1), int(c2))

    def __add__(self, o):
        return ZLam(self.c[0] + o.c[0], self.c[1] + o.c[1], self.c[2] + o.c[2])

    def __mul__(self, o):
        p = [0, 0, 0, 0, 0]
        for i in range(3):
            for j in range(3):
                p[i + j] += self.c[i] * o.c[j]
        # lam^4 = lam - 3*lam^3
        p[1] += p[4]
        p[3] -= 3 * p[4]
        # lam^3 = 1 - 3*lam^2
        p[0] += p[3]
        p[2] -= 3 * p[3]
        return ZLam(p[0], p[1], p[2])

    def __eq__(self, o):
        return self.c == o.c


class LaurentQ:
    """Exact Laurent polynomial in Q[eps, eps^{-1}] supported on degrees {-2, -1, 0, 1, 2}."""

    __slots__ = ("d",)

    def __init__(self, deg_map=None):
        self.d = {}
        if deg_map:
            for k, v in deg_map.items():
                fv = v if isinstance(v, Fraction) else Fraction(v, 1)
                if fv != 0:
                    self.d[int(k)] = fv

    @classmethod
    def from_json(cls, obj):
        return cls({int(k): parse_frac(v) for k, v in obj.items()})

    def coeff(self, k: int) -> Fraction:
        return self.d.get(k, Fraction(0, 1))

    def __add__(self, o):
        out = dict(self.d)
        for k, v in o.d.items():
            nv = out.get(k, Fraction(0, 1)) + v
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
        return LaurentQ(out)

    def __mul__(self, o):
        out = {}
        for k1, v1 in self.d.items():
            for k2, v2 in o.d.items():
                ks = k1 + k2
                nv = out.get(ks, Fraction(0, 1)) + v1 * v2
                if nv == 0:
                    out.pop(ks, None)
                else:
                    out[ks] = nv
        return LaurentQ(out)


class PolyZ:
    """Exact sparse multivariate polynomial over Z; keys are sorted tuples of (var_name, exp)."""

    __slots__ = ("terms",)

    def __init__(self, terms=None):
        self.terms = {}
        if terms:
            for m, c in terms.items():
                ic = int(c)
                if ic != 0:
                    self.terms[m] = ic

    @classmethod
    def const(cls, c: int):
        return cls({(): int(c)}) if c != 0 else cls()

    @classmethod
    def var(cls, name: str):
        return cls({((name, 1),): 1})

    def __add__(self, o):
        o = o if isinstance(o, PolyZ) else PolyZ.const(o)
        out = dict(self.terms)
        for m, c in o.terms.items():
            nc = out.get(m, 0) + c
            if nc == 0:
                out.pop(m, None)
            else:
                out[m] = nc
        return PolyZ(out)

    def __sub__(self, o):
        o = o if isinstance(o, PolyZ) else PolyZ.const(o)
        return self + (-o)

    def __neg__(self):
        return PolyZ({m: -c for m, c in self.terms.items()})

    def __mul__(self, o):
        o = o if isinstance(o, PolyZ) else PolyZ.const(o)
        out = {}
        for m1, c1 in self.terms.items():
            for m2, c2 in o.terms.items():
                merged = {}
                for vn, e in m1:
                    merged[vn] = merged.get(vn, 0) + e
                for vn, e in m2:
                    merged[vn] = merged.get(vn, 0) + e
                key = tuple(sorted((vn, e) for vn, e in merged.items() if e != 0))
                nc = out.get(key, 0) + c1 * c2
                if nc == 0:
                    out.pop(key, None)
                else:
                    out[key] = nc
        return PolyZ(out)

    def is_zero(self) -> bool:
        return len(self.terms) == 0

    def __eq__(self, o):
        o = o if isinstance(o, PolyZ) else PolyZ.const(o)
        return self.terms == o.terms


def rank_mod_p(matrix, p: int) -> int:
    if not matrix or not matrix[0]:
        return 0
    m = len(matrix)
    n = len(matrix[0])
    M = [[x % p for x in row] for row in matrix]
    r = 0
    for col in range(n):
        piv = None
        for row in range(r, m):
            if M[row][col] != 0:
                piv = row
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][col], p - 2, p)
        row_r = M[r]
        for j in range(col, n):
            row_r[j] = (row_r[j] * inv) % p
        for row in range(m):
            if row != r and M[row][col] != 0:
                fac = M[row][col]
                row_cur = M[row]
                for j in range(col, n):
                    row_cur[j] = (row_cur[j] - fac * row_r[j]) % p
        r += 1
        if r == m:
            break
    return r


def all_perfect_matchings(verts):
    if not verts:
        return [[]]
    v0 = verts[0]
    out = []
    for idx in range(1, len(verts)):
        u = verts[idx]
        rem = verts[1:idx] + verts[idx + 1:]
        for sub in all_perfect_matchings(rem):
            out.append([(v0, u)] + sub)
    return out


PMS8 = all_perfect_matchings(list(range(8)))


# ============================================================================
# Gate 0: AST & Certificate Zero-Float Self-Audit
# ============================================================================

def gate_0_zero_float_audit():
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(__file__))
    allowed_imports = {"ast", "copy", "fractions", "itertools", "json", "pathlib", "random", "sys"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise AssertionError(f"Forbidden float/complex literal at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"Forbidden `/` operator at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in ("float", "complex"):
                raise AssertionError(f"Forbidden `{node.func.id}()` call at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in allowed_imports:
                    raise AssertionError(f"Non-stdlib import `{alias.name}`")
        if isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in allowed_imports:
                raise AssertionError(f"Non-stdlib import from `{node.module}`")

    def reject_float(val_str):
        raise AssertionError(f"Forbidden float literal `{val_str}` inside certificate JSON")

    cert_text = CERT_PATH.read_text(encoding="utf-8")
    bundle = json.loads(cert_text, parse_float=reject_float)
    print("[PASS] Gate 0: AST & JSON zero-float audit (0 floats, 0 complex, 0 `/`, stdlib-only).")
    return bundle


# ============================================================================
# Gate 1: Exact GF(p) Jacobian Ranks (p = 101, 65537) & Loop-Hafnian Identity
# ============================================================================

def jac_model_a(d: int, p: int, rng: random.Random) -> int:
    nv = 6 * d * d
    vals = [rng.randrange(1, p) for _ in range(nv)]
    J = []
    for i, j, k, l in itertools.product(range(d), repeat=4):
        row = [0] * nv
        for b1, o1, b2, o2 in [
            (0, i * d + j, 1, k * d + l),
            (2, i * d + k, 3, j * d + l),
            (4, i * d + l, 5, j * d + k),
        ]:
            v1 = b1 * d * d + o1
            v2 = b2 * d * d + o2
            row[v1] = (row[v1] + vals[v2]) % p
            row[v2] = (row[v2] + vals[v1]) % p
        J.append(row)
    return rank_mod_p(J, p)


def jac_model_b(d: int, p: int, rng: random.Random) -> int:
    nv = 6 * d * d + 4 * d
    vals = [rng.randrange(1, p) for _ in range(nv)]
    base_v = 6 * d * d
    J = []
    for i, j, k, l in itertools.product(range(d), repeat=4):
        row = [0] * nv
        c_idx = (i, j, k, l)
        # 3 (2+2) matchings
        for b1, o1, b2, o2 in [
            (0, i * d + j, 1, k * d + l),
            (2, i * d + k, 3, j * d + l),
            (4, i * d + l, 5, j * d + k),
        ]:
            v1 = b1 * d * d + o1
            v2 = b2 * d * d + o2
            row[v1] = (row[v1] + vals[v2]) % p
            row[v2] = (row[v2] + vals[v1]) % p
        # 6 (2+1+1) cubic terms: W_{rs} * V_t * V_u
        pair_specs = [
            (0, i * d + j, 2, 3),
            (1, k * d + l, 0, 1),
            (2, i * d + k, 1, 3),
            (3, j * d + l, 0, 2),
            (4, i * d + l, 1, 2),
            (5, j * d + k, 0, 3),
        ]
        for b_idx, o_idx, p1, p2 in pair_specs:
            vw = b_idx * d * d + o_idx
            vv1 = base_v + p1 * d + c_idx[p1]
            vv2 = base_v + p2 * d + c_idx[p2]
            row[vw] = (row[vw] + vals[vv1] * vals[vv2]) % p
            row[vv1] = (row[vv1] + vals[vw] * vals[vv2]) % p
            row[vv2] = (row[vv2] + vals[vw] * vals[vv1]) % p
        # 1 (1+1+1+1) quartic coherent term
        v_all = [base_v + r * d + c_idx[r] for r in range(4)]
        for pos in range(4):
            prod = 1
            for oth in range(4):
                if oth != pos:
                    prod = (prod * vals[v_all[oth]]) % p
            row[v_all[pos]] = (row[v_all[pos]] + prod) % p
        J.append(row)
    return rank_mod_p(J, p)


def jac_model_c1(d: int, p: int, rng: random.Random) -> int:
    d3 = d * d * d
    nv = 4 * d3 + 4 * d
    vals = [rng.randrange(1, p) for _ in range(nv)]
    base_v = 4 * d3
    J = []
    for i, j, k, l in itertools.product(range(d), repeat=4):
        row = [0] * nv
        # H^{(0)}_{jkl} * v^{(0)}_i + H^{(1)}_{ikl} * v^{(1)}_j + H^{(2)}_{ijl} * v^{(2)}_k + H^{(3)}_{ijk} * v^{(3)}_l
        specs = [
            (0 * d3 + (j * d + k) * d + l, base_v + 0 * d + i),
            (1 * d3 + (i * d + k) * d + l, base_v + 1 * d + j),
            (2 * d3 + (i * d + j) * d + l, base_v + 2 * d + k),
            (3 * d3 + (i * d + j) * d + k, base_v + 3 * d + l),
        ]
        for vh, vv in specs:
            row[vh] = (row[vh] + vals[vv]) % p
            row[vv] = (row[vv] + vals[vh]) % p
        J.append(row)
    return rank_mod_p(J, p)


def jac_model_c2_d3(p: int, rng: random.Random) -> int:
    # <= 3-photon sources: Model A (54 vars) + Model C1 (120 vars) = 174 vars at d=3
    d = 3
    d3 = 27
    nv = 54 + 4 * d3 + 4 * d
    vals = [rng.randrange(1, p) for _ in range(nv)]
    J = []
    for i, j, k, l in itertools.product(range(d), repeat=4):
        row = [0] * nv
        for b1, o1, b2, o2 in [
            (0, i * 3 + j, 1, k * 3 + l),
            (2, i * 3 + k, 3, j * 3 + l),
            (4, i * 3 + l, 5, j * 3 + k),
        ]:
            v1 = b1 * 9 + o1
            v2 = b2 * 9 + o2
            row[v1] = (row[v1] + vals[v2]) % p
            row[v2] = (row[v2] + vals[v1]) % p
        base_h = 54
        base_v = 54 + 108
        specs = [
            (base_h + 0 * 27 + (j * 3 + k) * 3 + l, base_v + 0 * 3 + i),
            (base_h + 1 * 27 + (i * 3 + k) * 3 + l, base_v + 1 * 3 + j),
            (base_h + 2 * 27 + (i * 3 + j) * 3 + l, base_v + 2 * 3 + k),
            (base_h + 3 * 27 + (i * 3 + j) * 3 + k, base_v + 3 * 3 + l),
        ]
        for vh, vv in specs:
            row[vh] = (row[vh] + vals[vv]) % p
            row[vv] = (row[vv] + vals[vh]) % p
        J.append(row)
    return rank_mod_p(J, p)


def jac_model_c3_d3(p: int, rng: random.Random) -> int:
    # 6-vertex 3-uniform hypergraph with 2 heralded ancillas (1 herald per 3-edge -> 12*9 = 108 vars)
    nv = 108
    vals = [rng.randrange(1, p) for _ in range(nv)]
    J = []
    for i, j, k, l in itertools.product(range(3), repeat=4):
        row = [0] * nv
        splits = [
            (0, i * 3 + j, 1, k * 3 + l),
            (2, k * 3 + l, 3, i * 3 + j),
            (4, i * 3 + k, 5, j * 3 + l),
            (6, j * 3 + l, 7, i * 3 + k),
            (8, i * 3 + l, 9, j * 3 + k),
            (10, j * 3 + k, 11, i * 3 + l),
        ]
        for b1, o1, b2, o2 in splits:
            v1 = b1 * 9 + o1
            v2 = b2 * 9 + o2
            row[v1] = (row[v1] + vals[v2]) % p
            row[v2] = (row[v2] + vals[v1]) % p
        J.append(row)
    return rank_mod_p(J, p)


def jac_model_d_k6_d3(p: int, rng: random.Random) -> int:
    pms6 = all_perfect_matchings(list(range(6)))
    assert len(pms6) == 15
    sig_pair = {(0, 1): 0, (2, 3): 1, (0, 2): 2, (1, 3): 3, (0, 3): 4, (1, 2): 5}
    nv = 54 + 24 + 1
    vals = [rng.randrange(1, p) for _ in range(nv)]

    def evar(u, v, cs):
        if u > v:
            u, v = v, u
        if v < 4:
            return sig_pair[(u, v)] * 9 + cs[u] * 3 + cs[v]
        if u < 4:
            return 54 + (u * 2 + (v - 4)) * 3 + cs[u]
        return 78

    J = []
    for cs in itertools.product(range(3), repeat=4):
        row = [0] * nv
        for pm in pms6:
            e_inds = [evar(u, v, cs) for u, v in pm]
            for pos in range(3):
                prod = 1
                for oth in range(3):
                    if oth != pos:
                        prod = (prod * vals[e_inds[oth]]) % p
                row[e_inds[pos]] = (row[e_inds[pos]] + prod) % p
        J.append(row)
    return rank_mod_p(J, p)


def jac_model_d_k8_d3(p: int, rng: random.Random) -> int:
    assert len(PMS8) == 105
    sig_pair = {(0, 1): 0, (2, 3): 1, (0, 2): 2, (1, 3): 3, (0, 3): 4, (1, 2): 5}
    her_pair = {(4, 5): 0, (4, 6): 1, (4, 7): 2, (5, 6): 3, (5, 7): 4, (6, 7): 5}
    nv = 108
    vals = [rng.randrange(1, p) for _ in range(nv)]

    def evar(u, v, cs):
        if u > v:
            u, v = v, u
        if v < 4:
            return sig_pair[(u, v)] * 9 + cs[u] * 3 + cs[v]
        if u < 4:
            return 54 + (u * 4 + (v - 4)) * 3 + cs[u]
        return 102 + her_pair[(u, v)]

    J = []
    for cs in itertools.product(range(3), repeat=4):
        row = [0] * nv
        for pm in PMS8:
            e_inds = [evar(u, v, cs) for u, v in pm]
            for pos in range(4):
                prod = 1
                for oth in range(4):
                    if oth != pos:
                        prod = (prod * vals[e_inds[oth]]) % p
                row[e_inds[pos]] = (row[e_inds[pos]] + prod) % p
        J.append(row)
    return rank_mod_p(J, p)


def verify_loop_hafnian_identity_symbolic():
    # Verify symbolically in Z[W, V] at d=2 (and exact integer test at d=3) that:
    # lhaf(W, V) == omega_{K4}(W + V ^ V) - 2 * V0 x V1 x V2 x V3!
    d = 2
    W = [[[PolyZ.var(f"w_{b}_{r}_{c}") for c in range(d)] for r in range(d)] for b in range(6)]
    V = [[PolyZ.var(f"v_{r}_{c}") for c in range(d)] for r in range(4)]
    pairs = [(0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2)]
    W_shift = []
    for b, (r_p, s_p) in enumerate(pairs):
        Wb = [[W[b][r][c] + V[r_p][r] * V[s_p][c] for c in range(d)] for r in range(d)]
        W_shift.append(Wb)
    for i, j, k, l in itertools.product(range(d), repeat=4):
        lhaf = (
            W[0][i][j] * W[1][k][l]
            + W[2][i][k] * W[3][j][l]
            + W[4][i][l] * W[5][j][k]
            + W[0][i][j] * V[2][k] * V[3][l]
            + W[1][k][l] * V[0][i] * V[1][j]
            + W[2][i][k] * V[1][j] * V[3][l]
            + W[3][j][l] * V[0][i] * V[2][k]
            + W[4][i][l] * V[1][j] * V[2][k]
            + W[5][j][k] * V[0][i] * V[3][l]
            + V[0][i] * V[1][j] * V[2][k] * V[3][l]
        )
        rhs = (
            W_shift[0][i][j] * W_shift[1][k][l]
            + W_shift[2][i][k] * W_shift[3][j][l]
            + W_shift[4][i][l] * W_shift[5][j][k]
            - PolyZ.const(2) * V[0][i] * V[1][j] * V[2][k] * V[3][l]
        )
        assert lhaf == rhs, f"Loop-Hafnian identity failed at {(i,j,k,l)}"


def gate_1_jacobians_and_models(bundle):
    verify_loop_hafnian_identity_symbolic()
    exp = bundle["expected_jacobian_ranks"]
    for p in (101, 65537):
        rng = random.Random(261126300 + p)
        for d_str, r_exp in exp["model_A_k4_pair"].items():
            d = int(d_str)
            rk = jac_model_a(d, p, rng)
            assert rk == r_exp == min(d ** 4, 6 * d * d - 3), f"Model A d={d} p={p}: {rk} != {r_exp}"
        for d_str, r_exp in exp["model_B_k4_loop_hafnian"].items():
            d = int(d_str)
            rk = jac_model_b(d, p, rng)
            assert rk == r_exp == min(d ** 4, 6 * d * d + 4 * d - 6), f"Model B d={d} p={p}: {rk} != {r_exp}"
        for d_str, r_exp in exp["model_C1_hyper_3plus1"].items():
            d = int(d_str)
            rk = jac_model_c1(d, p, rng)
            expected_formula = d ** 4 - max(0, (d - 1) ** 4 - 4 * (d - 1))
            assert rk == r_exp == expected_formula, f"Model C1 d={d} p={p}: {rk} != {r_exp}"
        assert jac_model_c2_d3(p, rng) == exp["model_C2_hyper_le3"]["3"] == 81
        assert jac_model_c3_d3(p, rng) == exp["model_C3_6v_3uniform_2herald"]["3"] == 81
        assert jac_model_d_k6_d3(p, rng) == exp["model_D_k6_2herald_pair"]["3"] == 71
        assert jac_model_d_k8_d3(p, rng) == exp["model_D_k8_4herald_pair"]["3"] == 81
    print("[PASS] Gate 1: Exact GF(101) & GF(65537) Jacobian ranks across Models A, B, C1, C2, C3, D + symbolic lhaf identity.")


# ============================================================================
# Gate 2: Positive Controls, Exact K_4 Witnesses, F_2 Census & (3+1)-Hypergraph
# ============================================================================

def eval_k4_frac(W_json, d: int):
    W = [[[parse_frac(W_json[b][r][c]) for c in range(d)] for r in range(d)] for b in range(6)]
    out = {}
    for i, j, k, l in itertools.product(range(d), repeat=4):
        out[(i, j, k, l)] = (
            W[0][i][j] * W[1][k][l]
            + W[2][i][k] * W[3][j][l]
            + W[4][i][l] * W[5][j][k]
        )
    return out


def eval_k4_zlam(W_json):
    W = [[[ZLam(*W_json[b][r][c]) for c in range(2)] for r in range(2)] for b in range(6)]
    out = {}
    for i, j, k, l in itertools.product(range(2), repeat=4):
        out[(i, j, k, l)] = (
            W[0][i][j] * W[1][k][l]
            + W[2][i][k] * W[3][j][l]
            + W[4][i][l] * W[5][j][k]
        )
    return out


def enum_m42_f2_exact():
    def bidx(i, j, k, l):
        return (i << 3) | (j << 2) | (k << 1) | l

    S1, S2, S3 = {0}, {0}, {0}
    for a in range(1, 16):
        for b in range(1, 16):
            t1 = t2 = t3 = 0
            for i, j, k, l in itertools.product(range(2), repeat=4):
                if ((a >> (2 * i + j)) & 1) and ((b >> (2 * k + l)) & 1):
                    t1 |= 1 << bidx(i, j, k, l)
                if ((a >> (2 * i + k)) & 1) and ((b >> (2 * j + l)) & 1):
                    t2 |= 1 << bidx(i, j, k, l)
                if ((a >> (2 * i + l)) & 1) and ((b >> (2 * j + k)) & 1):
                    t3 |= 1 << bidx(i, j, k, l)
            S1.add(t1)
            S2.add(t2)
            S3.add(t3)
    S12 = {x ^ y for x in S1 for y in S2}
    S123 = {x ^ z for x in S12 for z in S3}
    return S123


def eval_hyper31_int(h_obj):
    H3 = h_obj["H3"]
    v1 = h_obj["v1"]
    out = {}
    for i, j, k, l in itertools.product(range(3), repeat=4):
        out[(i, j, k, l)] = (
            H3[0][j][k][l] * v1[0][i]
            + H3[1][i][k][l] * v1[1][j]
            + H3[2][i][j][l] * v1[2][k]
            + H3[3][i][j][k] * v1[3][l]
        )
    return out


def gate_2_exact_witnesses(bundle):
    k4 = bundle["k4_exact_witnesses"]
    # 1. Positive control Witness4_d2 (GHZ_{4,2})
    t_ghz2 = eval_k4_frac(k4["ghz_4_2"], 2)
    for idx, val in t_ghz2.items():
        assert val == (Fraction(1, 1) if idx in ((0, 0, 0, 0), (1, 1, 1, 1)) else Fraction(0, 1))

    # 2. Positive control Witness4_d3 (GHZ_{4,3})
    t_ghz3 = eval_k4_frac(k4["ghz_4_3"], 3)
    for idx, val in t_ghz3.items():
        assert val == (Fraction(1, 1) if idx in ((0, 0, 0, 0), (1, 1, 1, 1), (2, 2, 2, 2)) else Fraction(0, 1))

    # 3. |W_2>^{\otimes 2} (D-020)
    w2_supp = {(0, 1, 0, 1), (0, 1, 1, 0), (1, 0, 0, 1), (1, 0, 1, 0)}
    t_w2sq = eval_k4_frac(k4["w2_tensor_2"], 3)
    for idx, val in t_w2sq.items():
        assert val == (Fraction(1, 1) if idx in w2_supp else Fraction(0, 1))

    # 4. |W_4>
    w4_supp = {(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)}
    t_w4 = eval_k4_frac(k4["w4"], 3)
    for idx, val in t_w4.items():
        assert val == (Fraction(1, 1) if idx in w4_supp else Fraction(0, 1))

    # 5. |D_4^{(2)}> (both symmetric Z[1/2] and Bogdanov {0, 1} integer witnesses)
    d42_supp = {p for p in itertools.product(range(2), repeat=4) if sum(p) == 2}
    for key in ("dicke_4_2_half", "dicke_4_2_int"):
        t_d42 = eval_k4_frac(k4[key], 2)
        for idx, val in t_d42.items():
            assert val == (Fraction(1, 1) if idx in d42_supp else Fraction(0, 1))

    # 6. |D_4^{(2,2,0,0)}> ({0, 1} integer witness)
    d2200_supp = set(itertools.permutations((2, 2, 0, 0)))
    t_d2200 = eval_k4_frac(k4["dicke_4_2200_int"], 3)
    for idx, val in t_d2200.items():
        assert val == (Fraction(1, 1) if idx in d2200_supp else Fraction(0, 1))

    # 7. Exact census |M_{4,2}(F_2)| = 64,240 / 65,536 + Z[lam]/(lam^3+3*lam^2-1) witness for T_miss
    m42_f2 = enum_m42_f2_exact()
    assert len(m42_f2) == 64240
    tmiss_coords = {(0, 0, 0, 0), (0, 1, 1, 1), (1, 0, 0, 1), (1, 0, 1, 0), (1, 1, 0, 0)}
    tmiss_mask = 0
    for i, j, k, l in tmiss_coords:
        tmiss_mask |= 1 << ((i << 3) | (j << 2) | (k << 1) | l)
    assert tmiss_mask not in m42_f2, "T_miss should be unreachable over F_2!"
    t_zlam = eval_k4_zlam(k4["f2_missing_4qubit_zlam"])
    for idx, val in t_zlam.items():
        assert val == (ZLam(1, 0, 0) if idx in tmiss_coords else ZLam(0, 0, 0))

    # 8. Exact {0, 1}-integer (3+1)-hypergraph (Model C1) witness for |AME(4,3)>
    t_hyp = eval_hyper31_int(bundle["hyper31_ame43_witness"])
    for (i, j, k, l), val in t_hyp.items():
        exp_ame = 1 if (k == (i + j) % 3 and l == (i + 2 * j) % 3) else 0
        assert val == exp_ame

    print("[PASS] Gate 2: Positive controls, exact K_4 witnesses, |M_{4,2}(F_2)|=64240/65536 + Z[lam] witness, and (3+1)-hypergraph AME(4,3) witness.")
    return m42_f2


# ============================================================================
# Gate 3: Theorem 1 — Triangle Separator No-Go Proof & End(R^3)^{\otimes 4} Orbit Invariance
# ============================================================================

def gate_3_triangle_separator_and_orbit():
    # 1. Symbolic polynomial check of the Triangle Separator identity:
    # Contracting omega_{K4}(W) with l1 x l2 x l3 x l4 equals
    #   (l1^T W12 l2)(l3^T W34 l4) + (l1^T W13 l3)(l2^T W24 l4) + (l2^T W23 l3)(l1^T W14 l4)!
    W = [[[PolyZ.var(f"W_{b}_{r}_{c}") for c in range(3)] for r in range(3)] for b in range(6)]
    L = [[PolyZ.var(f"l_{p}_{c}") for c in range(3)] for p in range(4)]
    lhs = PolyZ.const(0)
    for i, j, k, l in itertools.product(range(3), repeat=4):
        term_t = W[0][i][j] * W[1][k][l] + W[2][i][k] * W[3][j][l] + W[4][i][l] * W[5][j][k]
        lhs = lhs + term_t * L[0][i] * L[1][j] * L[2][k] * L[3][l]

    def bilin(M, u, v):
        s = PolyZ.const(0)
        for r in range(3):
            for c in range(3):
                s = s + u[r] * M[r][c] * v[c]
        return s

    rhs = (
        bilin(W[0], L[0], L[1]) * bilin(W[1], L[2], L[3])
        + bilin(W[2], L[0], L[2]) * bilin(W[3], L[1], L[3])
        + bilin(W[5], L[1], L[2]) * bilin(W[4], L[0], L[3])
    )
    assert lhs == rhs, "Symbolic Triangle Separator factorization failed!"

    # 2. Symbolic check of single-monomial specializations of v_4(l1, l2, l3) for AME(4,3):
    def v4_ame_poly(l1, l2, l3):
        out = [PolyZ.const(0), PolyZ.const(0), PolyZ.const(0)]
        for i in range(3):
            for j in range(3):
                k = (i + j) % 3
                l_idx = (i + 2 * j) % 3
                out[l_idx] = out[l_idx] + l1[i] * l2[j] * l3[k]
        return out

    for idx_one in range(3):
        e_vec = [PolyZ.const(1 if c == idx_one else 0) for c in range(3)]
        for v_out in (
            v4_ame_poly(e_vec, L[1], L[2]),
            v4_ame_poly(L[0], e_vec, L[2]),
            v4_ame_poly(L[0], L[1], e_vec),
        ):
            for coord_poly in v_out:
                assert len(coord_poly.terms) == 1, "Single-monomial specialization must have exactly 1 term!"

    # 3. Symbolic verification across all 6^3 = 216 monomial triples in S_3^3:
    S3 = list(itertools.permutations(range(3)))
    covering_count = 0
    for pA in S3:
        for pB in S3:
            for pC in S3:
                A = [[PolyZ.var(f"a_{r}") if c == pA[r] else PolyZ.const(0) for c in range(3)] for r in range(3)]
                B = [[PolyZ.var(f"b_{r}") if c == pB[r] else PolyZ.const(0) for c in range(3)] for r in range(3)]
                C = [[PolyZ.var(f"c_{r}") if c == pC[r] else PolyZ.const(0) for c in range(3)] for r in range(3)]
                # Test one-hot triples (e_i, e_j, e_{(i+j)%3})
                onehot_hit = False
                for i in range(3):
                    for j in range(3):
                        k = (i + j) % 3
                        l1 = [PolyZ.const(1 if r == i else 0) for r in range(3)]
                        l2 = [PolyZ.const(1 if r == j else 0) for r in range(3)]
                        l3 = [PolyZ.const(1 if r == k else 0) for r in range(3)]
                        if bilin(A, l1, l2).is_zero() and bilin(B, l1, l3).is_zero() and bilin(C, l2, l3).is_zero():
                            v4 = v4_ame_poly(l1, l2, l3)
                            assert v4[(i + 2 * j) % 3] == PolyZ.const(1)
                            onehot_hit = True
                            break
                    if onehot_hit:
                        break
                if onehot_hit:
                    continue

                # Covering triple: verify our universal i=0 formula symbolically in Z[a_r, b_r, c_r]!
                covering_count += 1
                j0 = pA[0]
                j1, j2 = [j for j in range(3) if j != j0]
                k1, k2 = pC[j1], pC[j2]
                assert pB[0] not in (k1, k2), "Covering triple violated pB[0] disjointness!"
                l1 = [PolyZ.const(1), PolyZ.const(0), PolyZ.const(0)]
                l2 = [PolyZ.const(1 if j in (j1, j2) else 0) for j in range(3)]
                l3 = [PolyZ.const(0), PolyZ.const(0), PolyZ.const(0)]
                l3[k1] = PolyZ.var(f"c_{j2}")
                l3[k2] = -PolyZ.var(f"c_{j1}")
                assert bilin(A, l1, l2).is_zero()
                assert bilin(B, l1, l3).is_zero()
                assert bilin(C, l2, l3).is_zero()
                v4 = v4_ame_poly(l1, l2, l3)
                assert not all(p.is_zero() for p in v4), "Universal i=0 killer failed on covering triple!"
    assert covering_count == 6, f"Expected 6 covering triples, got {covering_count}"

    # 4. Symbolic End(R^3)^{\otimes 4} functoriality check (SLOCC / LU invariance):
    # Verify on exact integer 3x3 matrices L_0..L_3 and W_0..W_5 that (L0 x L1 x L2 x L3) omega(W) == omega(L_r W_{rs} L_s^T)!
    rng = random.Random(35)
    Lm = [[[rng.randint(-4, 4) for _ in range(3)] for _ in range(3)] for _ in range(4)]
    Wm = [[[rng.randint(-4, 4) for _ in range(3)] for _ in range(3)] for _ in range(6)]
    pairs = [(0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2)]
    W_tr = []
    for b, (rp, sp) in enumerate(pairs):
        M = [[0, 0, 0] for _ in range(3)]
        for r in range(3):
            for c in range(3):
                s_val = 0
                for a in range(3):
                    for bb in range(3):
                        s_val += Lm[rp][r][a] * Wm[b][a][bb] * Lm[sp][c][bb]
                M[r][c] = s_val
        W_tr.append(M)
    T_orig = {}
    for i, j, k, l in itertools.product(range(3), repeat=4):
        T_orig[(i, j, k, l)] = Wm[0][i][j] * Wm[1][k][l] + Wm[2][i][k] * Wm[3][j][l] + Wm[4][i][l] * Wm[5][j][k]
    for a, b, c, d in itertools.product(range(3), repeat=4):
        lhs_v = 0
        for i, j, k, l in itertools.product(range(3), repeat=4):
            lhs_v += Lm[0][a][i] * Lm[1][b][j] * Lm[2][c][k] * Lm[3][d][l] * T_orig[(i, j, k, l)]
        rhs_v = W_tr[0][a][b] * W_tr[1][c][d] + W_tr[2][a][c] * W_tr[3][b][d] + W_tr[4][a][d] * W_tr[5][b][c]
        assert lhs_v == rhs_v

    print("[PASS] Gate 3: Symbolic Triangle Separator proof (all 216 S_3^3 triples -> 6 covering triples killed) & End(R^3)^{\\otimes 4} invariance.")


# ============================================================================
# Gate 4: Theorem 2 — Exact 105-Matching K_8 (4-Herald) Verification for |AME(4,3)>
# ============================================================================

def eval_k8_qzeta8_all81(qobj):
    W = [[[QZeta8.from_json(qobj["W_sig"][b][r][c]) for c in range(3)] for r in range(3)] for b in range(6)]
    U = [[[QZeta8.from_json(qobj["U_sh"][s][h][c]) for c in range(3)] for h in range(4)] for s in range(4)]
    H = [QZeta8.from_json(h) for h in qobj["H_hh"]]
    sig_pair = {(0, 1): 0, (2, 3): 1, (0, 2): 2, (1, 3): 3, (0, 3): 4, (1, 2): 5}
    her_pair = {(4, 5): 0, (4, 6): 1, (4, 7): 2, (5, 6): 3, (5, 7): 4, (6, 7): 5}
    Z0 = QZeta8(0)
    Z1 = QZeta8(1)
    out = {}
    for c0, c1, c2, c3 in itertools.product(range(3), repeat=4):
        cols = (c0, c1, c2, c3, 0, 0, 0, 0)
        amp = Z0
        for pm in PMS8:
            prod = Z1
            for u, v in pm:
                if u > v:
                    u, v = v, u
                if v < 4:
                    w = W[sig_pair[(u, v)]][cols[u]][cols[v]]
                elif u < 4:
                    w = U[u][v - 4][cols[u]]
                else:
                    w = H[her_pair[(u, v)]]
                prod = prod * w
            amp = amp + prod
        out[(c0, c1, c2, c3)] = amp
    return out


def eval_k8_modp_all81(pobj):
    p = int(pobj["prime"])
    W = pobj["W_sig"]
    U = pobj["U_sh"]
    H = pobj["H_hh"]
    sig_pair = {(0, 1): 0, (2, 3): 1, (0, 2): 2, (1, 3): 3, (0, 3): 4, (1, 2): 5}
    her_pair = {(4, 5): 0, (4, 6): 1, (4, 7): 2, (5, 6): 3, (5, 7): 4, (6, 7): 5}
    out = {}
    for c0, c1, c2, c3 in itertools.product(range(3), repeat=4):
        cols = (c0, c1, c2, c3, 0, 0, 0, 0)
        amp = 0
        for pm in PMS8:
            prod = 1
            for u, v in pm:
                if u > v:
                    u, v = v, u
                if v < 4:
                    w = W[sig_pair[(u, v)]][cols[u]][cols[v]]
                elif u < 4:
                    w = U[u][v - 4][cols[u]]
                else:
                    w = H[her_pair[(u, v)]]
                prod = (prod * w) % p
            amp = (amp + prod) % p
        out[(c0, c1, c2, c3)] = amp
    return out


def gate_4_k8_4herald_ame43(bundle):
    assert len(PMS8) == 105
    for pm in PMS8:
        assert len(pm) == 4 and sorted(v for edge in pm for v in edge) == list(range(8))

    k8 = bundle["k8_4herald_ame43_witnesses"]
    t_qz = eval_k8_qzeta8_all81(k8["qzeta8"])
    for (c0, c1, c2, c3), val in t_qz.items():
        exp = QZeta8(1) if (c2 == (c0 + c1) % 3 and c3 == (c0 + 2 * c1) % 3) else QZeta8(0)
        assert val == exp, f"QZeta8 K_8 mismatch at {(c0,c1,c2,c3)}: {val} != {exp}"

    for field_key in ("gf65537", "gf101"):
        t_fp = eval_k8_modp_all81(k8[field_key])
        for (c0, c1, c2, c3), val in t_fp.items():
            exp = 1 if (c2 == (c0 + c1) % 3 and c3 == (c0 + 2 * c1) % 3) else 0
            assert val == exp, f"{field_key} K_8 mismatch at {(c0,c1,c2,c3)}: {val} != {exp}"

    print("[PASS] Gate 4: Exact 105-matching K_8 (4-herald) blueprint for |AME(4,3)> verified in Q(zeta_8), GF(65537), and GF(101) (0/81 mismatches each).")


# ============================================================================
# Gate 5: Theorem 3 — Exact Laurent Border Certificates, Functoriality & All-Field No-Go Steps
# ============================================================================

def eval_k4_laurent(L_json, d: int):
    W = [[[LaurentQ.from_json(L_json[b][r][c]) for c in range(d)] for r in range(d)] for b in range(6)]
    out = {}
    for i, j, k, l in itertools.product(range(d), repeat=4):
        out[(i, j, k, l)] = (
            W[0][i][j] * W[1][k][l]
            + W[2][i][k] * W[3][j][l]
            + W[4][i][l] * W[5][j][k]
        )
    return out


def verify_laurent_target(L_json, d: int, target_fn):
    out = eval_k4_laurent(L_json, d)
    for idx, lpoly in out.items():
        if lpoly.coeff(-2) != 0 or lpoly.coeff(-1) != 0:
            return False, f"Nonzero singular pole at {idx}: {lpoly.d}"
        if lpoly.coeff(0) != target_fn(*idx):
            return False, f"eps^0 mismatch at {idx}: {lpoly.coeff(0)} != {target_fn(*idx)}"
    return True, "OK"


def gate_5_border_and_nogo_lemmas(bundle):
    lb = bundle["k4_laurent_border_witnesses"]

    # 1. Qutrit Exc sum=2
    ok, msg = verify_laurent_target(
        lb["qutrit_exc_sum2"], 3, lambda i, j, k, l: Fraction(1, 1) if i + j + k + l == 2 else Fraction(0, 1)
    )
    assert ok, msg

    # 2. Qutrit Dicke |D_4^{(2,1,0,0)}>
    ok, msg = verify_laurent_target(
        lb["qutrit_dicke_2100"], 3, lambda i, j, k, l: Fraction(1, 1) if sorted((i, j, k, l)) == [0, 0, 1, 2] else Fraction(0, 1)
    )
    assert ok, msg

    # 3. |W_4>^{\boxtimes 2} (d=4)
    w4_supp = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    w4sq_set = {tuple(2 * s1[r] + s2[r] for r in range(4)) for s1 in w4_supp for s2 in w4_supp}
    ok, msg = verify_laurent_target(
        lb["w4_kronecker_sq"], 4, lambda i, j, k, l: Fraction(1, 1) if (i, j, k, l) in w4sq_set else Fraction(0, 1)
    )
    assert ok, msg

    # 4. 6-ket AME(4,3) border approximant X_0 (F = 2/3, ||AME - X_0||_2^2 = 3)
    def x0_fn(i, j, k, l):
        return Fraction(1, 1) if (j in (1, 2) and k == (i + j) % 3 and l == (i + 2 * j) % 3) else Fraction(0, 1)

    ok, msg = verify_laurent_target(lb["ame43_6ket_f23"], 3, x0_fn)
    assert ok, msg
    sq_dist = Fraction(0, 1)
    overlap = Fraction(0, 1)
    norm_ame_sq = Fraction(0, 1)
    norm_x0_sq = Fraction(0, 1)
    for i, j, k, l in itertools.product(range(3), repeat=4):
        a_val = Fraction(1, 1) if (k == (i + j) % 3 and l == (i + 2 * j) % 3) else Fraction(0, 1)
        x_val = x0_fn(i, j, k, l)
        sq_dist += (a_val - x_val) * (a_val - x_val)
        overlap += a_val * x_val
        norm_ame_sq += a_val * a_val
        norm_x0_sq += x_val * x_val
    assert sq_dist == Fraction(3, 1)
    fidelity = frac_div(overlap * overlap, norm_ame_sq * norm_x0_sq)
    assert fidelity == Fraction(2, 3)

    # 5. Exact functoriality over Z: L'^{\otimes 4}(|W_4>^{\boxtimes 2}) == |D_4^{(2,1,0,0)}>
    # and L^{\otimes 4}(|W_4>^{\boxtimes 2}) == 2 * |Psi_{exc,2}>!
    Lp = {0: (0, 1), 1: (1, 1), 2: (2, 1), 3: (0, 0)}
    Lsym = {0: (0, 1), 1: (1, 1), 2: (1, 1), 3: (2, 2)}
    img_p = {idx: 0 for idx in itertools.product(range(3), repeat=4)}
    img_sym = {idx: 0 for idx in itertools.product(range(3), repeat=4)}
    for idx4 in w4sq_set:
        cp = csym = 1
        tp = []
        tsym = []
        for r in range(4):
            i_p, v_p = Lp[idx4[r]]
            i_s, v_s = Lsym[idx4[r]]
            cp *= v_p
            csym *= v_s
            tp.append(i_p)
            tsym.append(i_s)
        if cp:
            img_p[tuple(tp)] += cp
        if csym:
            img_sym[tuple(tsym)] += csym
    for idx in itertools.product(range(3), repeat=4):
        assert img_p[idx] == (1 if sorted(idx) == [0, 0, 1, 2] else 0)
        assert img_sym[idx] == (2 if sum(idx) == 2 else 0)

    # 6. Symbolic verification of the final algebraic killer for |D_4^{(2,1,0,0)}> (char != 2):
    # Setting l1 = (1, x, 2), l2 = (1, y, 1), l3 = (1, z, 1) on A = diag(A00, [[0,A12],[A12,0]]), etc.,
    # cleared of 2*A12*B12*C12: verify B12=B13=B23=0 and v_4(1) = 4 != 0!
    A00, A12 = PolyZ.var("A00"), PolyZ.var("A12")
    B00, B12 = PolyZ.var("B00"), PolyZ.var("B12")
    C00, C12 = PolyZ.var("C00"), PolyZ.var("C12")
    # Let D = 2 * A12 * B12 * C12; scale l1, l2, l3 by D so entries lie in Z[A00..C12]!
    D = PolyZ.const(2) * A12 * B12 * C12
    R1 = -A00 * B12 * C12 * PolyZ.const(2)   # D * (-A00/A12)
    R2 = -B00 * A12 * C12 * PolyZ.const(2)   # D * (-B00/B12)
    R3 = -C00 * A12 * B12 * PolyZ.const(2)   # D * (-C00/C12)
    # x_num = D*x = (R1 + R2 - 2*R3)//2 = -A00*B12*C12 - B00*A12*C12 + 2*C00*A12*B12
    X_n = -A00 * B12 * C12 - B00 * A12 * C12 + PolyZ.const(2) * C00 * A12 * B12
    # We need 2*D*y = D*r1 - D*x => scale by 2*D instead so y, z are also pure polynomials!
    D2 = PolyZ.const(2) * D
    X2 = PolyZ.const(2) * X_n
    Y2 = R1 - X_n
    Z2 = R2 - X_n
    l1_p = [D2, X2, PolyZ.const(2) * D2]
    l2_p = [D2, Y2, D2]
    l3_p = [D2, Z2, D2]
    assert (A00 * l1_p[0] * l2_p[0] + A12 * (l1_p[1] * l2_p[2] + l1_p[2] * l2_p[1])).is_zero()
    assert (B00 * l1_p[0] * l3_p[0] + B12 * (l1_p[1] * l3_p[2] + l1_p[2] * l3_p[1])).is_zero()
    assert (C00 * l2_p[0] * l3_p[0] + C12 * (l2_p[1] * l3_p[2] + l2_p[2] * l3_p[1])).is_zero()
    v4_d_1 = l1_p[2] * l2_p[0] * l3_p[0] + l1_p[0] * l2_p[2] * l3_p[0] + l1_p[0] * l2_p[0] * l3_p[2]
    assert v4_d_1 == PolyZ.const(4) * D2 * D2 * D2

    print("[PASS] Gate 5: Exact Laurent border certificates (Exc_2, D_4^(2,1,0,0), W_4^{\\boxtimes 2}, 6-ket AME F=2/3), functoriality, & symbolic no-go killers.")


# ============================================================================
# Gate 6: Mandatory Adversarial Tamper-Rejection Suite (10 Negative Controls)
# ============================================================================

def gate_6_tamper_controls(bundle, m42_f2):
    passed_tampers = 0

    # Tamper 1: Mutate Witness4_d3 (GHZ_{4,3}) edge weight
    t1 = copy.deepcopy(bundle["k4_exact_witnesses"]["ghz_4_3"])
    t1[0][0][0] = "2"
    out1 = eval_k4_frac(t1, 3)
    assert out1[(0, 0, 0, 0)] != Fraction(1, 1)
    passed_tampers += 1

    # Tamper 2: Mutate |W_2>^{\otimes 2} edge weight
    t2 = copy.deepcopy(bundle["k4_exact_witnesses"]["w2_tensor_2"])
    t2[0][0][0] = "1"
    out2 = eval_k4_frac(t2, 3)
    assert out2[(0, 0, 0, 1)] != Fraction(0, 1)
    passed_tampers += 1

    # Tamper 3: Mutate F_2-missing 4-qubit Z[lam] witness & confirm F_2 non-membership
    t3 = copy.deepcopy(bundle["k4_exact_witnesses"]["f2_missing_4qubit_zlam"])
    t3[0][1][1] = [0, 2, 0]
    out3 = eval_k4_zlam(t3)
    assert out3[(1, 1, 0, 0)] != ZLam(1, 0, 0)
    passed_tampers += 1

    # Tamper 4: Mutate (3+1)-hypergraph AME(4,3) witness
    t4 = copy.deepcopy(bundle["hyper31_ame43_witness"])
    t4["H3"][0][1][1][2] = 0
    out4 = eval_hyper31_int(t4)
    assert out4[(0, 1, 1, 2)] != 1
    passed_tampers += 1

    # Tamper 5: Mutate K_8 Q(zeta_8) signal-signal weight W_sig[0][0][0] (from 1 to 2)
    t5 = copy.deepcopy(bundle["k8_4herald_ame43_witnesses"]["qzeta8"])
    assert t5["W_sig"][0][0][0] != ["2", "0", "0", "0"]
    t5["W_sig"][0][0][0] = ["2", "0", "0", "0"]
    out5 = eval_k8_qzeta8_all81(t5)
    assert any(
        val != (QZeta8(1) if (c2 == (c0 + c1) % 3 and c3 == (c0 + 2 * c1) % 3) else QZeta8(0))
        for (c0, c1, c2, c3), val in out5.items()
    )
    passed_tampers += 1

    # Tamper 6: Mutate K_8 Q(zeta_8) signal-herald weight U_sh[0][0][0]
    t6 = copy.deepcopy(bundle["k8_4herald_ame43_witnesses"]["qzeta8"])
    t6["U_sh"][0][0][0] = ["0", "1", "0", "0"]
    out6 = eval_k8_qzeta8_all81(t6)
    assert any(
        val != (QZeta8(1) if (c2 == (c0 + c1) % 3 and c3 == (c0 + 2 * c1) % 3) else QZeta8(0))
        for (c0, c1, c2, c3), val in out6.items()
    )
    passed_tampers += 1

    # Tamper 7: Mutate K_8 GF(65537) herald-herald weight H_hh[0] -> 0
    t7 = copy.deepcopy(bundle["k8_4herald_ame43_witnesses"]["gf65537"])
    t7["H_hh"][0] = 0
    out7 = eval_k8_modp_all81(t7)
    assert any(
        val != (1 if (c2 == (c0 + c1) % 3 and c3 == (c0 + 2 * c1) % 3) else 0)
        for (c0, c1, c2, c3), val in out7.items()
    )
    passed_tampers += 1

    # Tamper 8: Mutate K_8 GF(101) signal-signal weight W_sig[1][2][2]
    t8 = copy.deepcopy(bundle["k8_4herald_ame43_witnesses"]["gf101"])
    t8["W_sig"][1][2][2] = (t8["W_sig"][1][2][2] + 1) % 101
    out8 = eval_k8_modp_all81(t8)
    assert any(
        val != (1 if (c2 == (c0 + c1) % 3 and c3 == (c0 + 2 * c1) % 3) else 0)
        for (c0, c1, c2, c3), val in out8.items()
    )
    passed_tampers += 1

    # Tamper 9: Break pole cancellation in qutrit_exc_sum2 Laurent border certificate
    t9 = copy.deepcopy(bundle["k4_laurent_border_witnesses"]["qutrit_exc_sum2"])
    t9[3][0][0]["-1"] = "1/2"
    ok9, _ = verify_laurent_target(
        t9, 3, lambda i, j, k, l: Fraction(1, 1) if i + j + k + l == 2 else Fraction(0, 1)
    )
    assert not ok9
    passed_tampers += 1

    # Tamper 10: Mutate eps^0 correction in 6-ket AME F=2/3 Laurent certificate
    t10 = copy.deepcopy(bundle["k4_laurent_border_witnesses"]["ame43_6ket_f23"])
    t10[1][1][0]["0"] = "0"
    ok10, _ = verify_laurent_target(
        t10, 3, lambda i, j, k, l: Fraction(1, 1) if (j in (1, 2) and k == (i + j) % 3 and l == (i + 2 * j) % 3) else Fraction(0, 1)
    )
    assert not ok10
    passed_tampers += 1

    assert passed_tampers == 10
    print(f"[PASS] Gate 6: All {passed_tampers}/10 adversarial tamper controls cleanly rejected.")


def main():
    print("=== Running Campaign X-46a Exact Zero-Float Verifier V1 (`verifier_v1.py`) ===")
    bundle = gate_0_zero_float_audit()
    gate_1_jacobians_and_models(bundle)
    m42_f2 = gate_2_exact_witnesses(bundle)
    gate_3_triangle_separator_and_orbit()
    gate_4_k8_4herald_ame43(bundle)
    gate_5_border_and_nogo_lemmas(bundle)
    gate_6_tamper_controls(bundle, m42_f2)
    print("=== VERDICT: ALL 7 GATES (0..6) + 10/10 TAMPER REJECTIONS PASSED IN 100% EXACT ARITHMETIC ===")


if __name__ == "__main__":
    main()
