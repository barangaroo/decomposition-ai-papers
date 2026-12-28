#!/usr/bin/env python3
"""
Independent clean-room verifier (program 3) for the density theorem
(Green's Problem 12 on Mobius-ladder counts at density >= 4/39, ceiling C* = 39/4).

Written separately from the prose equations of the paper (Section 2), with no
code shared with density_check.py, density_check.cpp or generator/generate_cert.py.

Checks performed:
  1. Refuses python3 -O (requires __debug__ / assertions enabled).
  2. Strict integer-pair JSON parser (forbids floating-point / NaN / Inf literals).
  3. Exact polynomial/rational verification of all algebraic identities in Lemmas 5, 7, 8, 9.
  4. Direct combinatorial & spectral tests of Theorem 1, Corollary 1, and Lemmas 1-9 on
     non-symmetric subsets A != -A and non-symmetric weighted functions f : G -> [0, 39/4]
     with complex non-real Fourier profiles on Z_5, Z_7, Z_9, and Z_2^3, plus extreme-V
     and adversarial complex-Fourier/block-matrix stress tests.
  5. Full exact-integer/Fraction verification of cert_green12_4of39.json:
       - Step 1: sec2_xmax (unconditional x < 27/125 via 1D Bernstein + Taylor at h_split)
       - Step 2: small_x on (0, 11/100] (exact power bounds + degree-4 1D Bernstein)
       - Step 3: seamless 14-interval cover of [11/100, 27/125], sec2_V0, sec2_coupled
         (both anchors x_L, x_R), c_*(x) >= 0, exact grid-cell 2D tiling of Region A
         (460 boxes) and Region B (14 boxes), Mode C clamp checks, and exact 3D integer
         tensor-product Bernstein positivity of cond1 and H_poly on every box.
  6. SHA-256 of the certificate file.
  7. 11 surgical lethal mutations (every single mutation MUST be rejected).
"""

if not __debug__:
    raise RuntimeError("Clean-room verifier requires assertions enabled. Do NOT run with python3 -O.")

import cmath
import copy
import hashlib
import itertools
import json
import math
import os
import random
import sys
import time
from fractions import Fraction
from pathlib import Path


CERT_PATH = Path(__file__).resolve().parent / "cert_green12_4of39.json"


# =============================================================================
# 1. Strict JSON parsing (zero floats allowed)
# =============================================================================

def _forbid_float(s: str):
    raise ValueError(f"Floating-point literal forbidden in exact certificate: {s!r}")


def _forbid_constant(s: str):
    raise ValueError(f"Non-finite JSON constant forbidden: {s!r}")


def load_strict_json(raw_text: str):
    return json.loads(raw_text, parse_float=_forbid_float, parse_constant=_forbid_constant)


def parse_frac(pair) -> Fraction:
    if not (isinstance(pair, list) and len(pair) == 2):
        raise ValueError(f"Expected rational [num, den], got {pair!r}")
    num, den = pair
    if isinstance(num, bool) or isinstance(den, bool) or not isinstance(num, int) or not isinstance(den, int):
        raise ValueError(f"Rational pair must contain strict ints, got {pair!r}")
    if den <= 0:
        raise ValueError(f"Denominator must be positive, got {pair!r}")
    return Fraction(num, den)


# =============================================================================
# 2. Exact 1D and 3D Polynomials & Pure-Integer Bernstein Conversion
# =============================================================================

def poly1_add(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    n = max(len(p), len(q))
    out = [Fraction(0)] * n
    for i in range(len(p)):
        out[i] += p[i]
    for i in range(len(q)):
        out[i] += q[i]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly1_mul(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            if b != 0:
                out[i + j] += a * b
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly1_eval(p: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly1_taylor_at(p: list[Fraction], h0: Fraction) -> list[Fraction]:
    """Compute exact coefficients of P(h0 + u) = sum_k t_k u^k."""
    d = len(p) - 1
    out = [Fraction(0)] * (d + 1)
    for k in range(d + 1):
        c = p[k]
        if c == 0:
            continue
        # c * (h0 + u)^k = c * sum_{j=0}^k comb(k, j) h0^(k-j) u^j
        for j in range(k + 1):
            out[j] += c * math.comb(k, j) * (h0 ** (k - j))
    return out


def poly1_bernstein_exact(p: list[Fraction], a: Fraction, b: Fraction) -> list[Fraction]:
    """Exact rational Bernstein coefficients of P on [a, b] with a < b."""
    assert a < b, f"Degenerate 1D interval [{a}, {b}]"
    d = len(p) - 1
    # Q(s) = P(a + (b-a)*s) = sum_k q_k s^k
    delta = b - a
    q = [Fraction(0)] * (d + 1)
    for k in range(d + 1):
        c = p[k]
        if c == 0:
            continue
        for j in range(k + 1):
            q[j] += c * math.comb(k, j) * (a ** (k - j)) * (delta ** j)
    # b_i = sum_{k=0}^i q_k * comb(i, k) / comb(d, k)
    bern = []
    for i in range(d + 1):
        val = Fraction(0)
        for k in range(i + 1):
            val += q[k] * Fraction(math.comb(i, k), math.comb(d, k))
        bern.append(val)
    return bern


def build_scaled_bernstein_matrix_int(a: Fraction, b: Fraction, d: int) -> list[list[int]]:
    """
    Build (d+1) x (d+1) integer matrix W such that for any integer monomial coeffs c_0..c_d,
      (W @ c)_i = L^d * comb(d, i) * b_i
    where L = lcm(a.denominator, b.denominator) > 0, and b_i are the Bernstein coefficients
    of sum_k c_k t^k on [a, b].
    Derivation: L^d * t^k = L^(d-k) * (A*(1-s) + B*s)^k * ((1-s) + s)^(d-k), where a=A/L, b=B/L.
    """
    assert a < b, f"Degenerate box axis [{a}, {b}]"
    L = math.lcm(a.denominator, b.denominator)
    A = a.numerator * (L // a.denominator)
    B = b.numerator * (L // b.denominator)
    # Precompute powers of L, A, B
    L_pows = [1] * (d + 1)
    A_pows = [1] * (d + 1)
    B_pows = [1] * (d + 1)
    for k in range(1, d + 1):
        L_pows[k] = L_pows[k - 1] * L
        A_pows[k] = A_pows[k - 1] * A
        B_pows[k] = B_pows[k - 1] * B
    W = [[0] * (d + 1) for _ in range(d + 1)]
    for k in range(d + 1):
        scale = L_pows[d - k]
        for i in range(d + 1):
            r_lo = max(0, i - (d - k))
            r_hi = min(i, k)
            acc = 0
            for r in range(r_lo, r_hi + 1):
                acc += math.comb(k, r) * math.comb(d - k, i - r) * A_pows[k - r] * B_pows[r]
            W[i][k] = scale * acc
    return W


class Poly3D:
    """Exact polynomial in Q[x, z, v] stored as sparse dict {(ix, iz, iv): Fraction}."""

    __slots__ = ("terms",)

    def __init__(self, terms: dict[tuple[int, int, int], Fraction] | None = None):
        if terms is None:
            self.terms = {}
        else:
            self.terms = {k: v for k, v in terms.items() if v != 0}

    @staticmethod
    def const(c: Fraction | int) -> "Poly3D":
        fc = c if isinstance(c, Fraction) else Fraction(c)
        return Poly3D({(0, 0, 0): fc}) if fc != 0 else Poly3D()

    @staticmethod
    def var(axis: int) -> "Poly3D":
        e = [0, 0, 0]
        e[axis] = 1
        return Poly3D({tuple(e): Fraction(1)})

    def __add__(self, other: "Poly3D | Fraction | int") -> "Poly3D":
        if not isinstance(other, Poly3D):
            other = Poly3D.const(other)
        out = dict(self.terms)
        for k, v in other.terms.items():
            nv = out.get(k, Fraction(0)) + v
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
        return Poly3D(out)

    def __radd__(self, other):
        return self.__add__(other)

    def __neg__(self) -> "Poly3D":
        return Poly3D({k: -v for k, v in self.terms.items()})

    def __sub__(self, other: "Poly3D | Fraction | int") -> "Poly3D":
        if not isinstance(other, Poly3D):
            other = Poly3D.const(other)
        return self + (-other)

    def __rsub__(self, other):
        return Poly3D.const(other) - self

    def __mul__(self, other: "Poly3D | Fraction | int") -> "Poly3D":
        if not isinstance(other, Poly3D):
            fc = other if isinstance(other, Fraction) else Fraction(other)
            if fc == 0:
                return Poly3D()
            return Poly3D({k: v * fc for k, v in self.terms.items()})
        out: dict[tuple[int, int, int], Fraction] = {}
        for (i1, j1, k1), v1 in self.terms.items():
            for (i2, j2, k2), v2 in other.terms.items():
                key = (i1 + i2, j1 + j2, k1 + k2)
                out[key] = out.get(key, Fraction(0)) + v1 * v2
        return Poly3D(out)

    def __rmul__(self, other):
        return self.__mul__(other)

    def __pow__(self, n: int) -> "Poly3D":
        assert isinstance(n, int) and n >= 0
        res = Poly3D.const(1)
        base = self
        e = n
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def eval_at(self, x: Fraction, z: Fraction, v: Fraction) -> Fraction:
        acc = Fraction(0)
        for (ix, iz, iv), c in self.terms.items():
            acc += c * (x ** ix) * (z ** iz) * (v ** iv)
        return acc

    def check_bernstein_nonneg_3d(
        self,
        xb: tuple[Fraction, Fraction],
        zb: tuple[Fraction, Fraction],
        vb: tuple[Fraction, Fraction],
        label: str,
    ) -> int:
        """
        Verify EVERY 3D tensor-product Bernstein coefficient on xb x zb x vb is >= 0
        in exact arbitrary-precision integer arithmetic. Returns the minimum scaled
        integer Bernstein coefficient (guaranteed >= 0).
        """
        if not self.terms:
            return 0
        dx = max(k[0] for k in self.terms)
        dz = max(k[1] for k in self.terms)
        dv = max(k[2] for k in self.terms)

        # Scale polynomial to pure integers by common denominator D_poly > 0
        D_poly = 1
        for c in self.terms.values():
            D_poly = math.lcm(D_poly, c.denominator)

        # Build integer tensor C[ix][iz][iv]
        C = [[[0] * (dv + 1) for _ in range(dz + 1)] for _ in range(dx + 1)]
        for (ix, iz, iv), c in self.terms.items():
            C[ix][iz][iv] = c.numerator * (D_poly // c.denominator)

        Wx = build_scaled_bernstein_matrix_int(xb[0], xb[1], dx)
        Wz = build_scaled_bernstein_matrix_int(zb[0], zb[1], dz)
        Wv = build_scaled_bernstein_matrix_int(vb[0], vb[1], dv)

        # Mode-3 contraction (v axis): T1[ix][iz][r] = sum_k Wv[r][k] * C[ix][iz][k]
        T1 = [[[0] * (dv + 1) for _ in range(dz + 1)] for _ in range(dx + 1)]
        for ix in range(dx + 1):
            for iz in range(dz + 1):
                row = C[ix][iz]
                if not any(row):
                    continue
                for r in range(dv + 1):
                    w = Wv[r]
                    s = 0
                    for k in range(dv + 1):
                        if row[k]:
                            s += w[k] * row[k]
                    T1[ix][iz][r] = s

        # Mode-2 contraction (z axis): T2[ix][q][r] = sum_j Wz[q][j] * T1[ix][j][r]
        T2 = [[[0] * (dv + 1) for _ in range(dz + 1)] for _ in range(dx + 1)]
        for ix in range(dx + 1):
            for r in range(dv + 1):
                col = [T1[ix][j][r] for j in range(dz + 1)]
                if not any(col):
                    continue
                for q in range(dz + 1):
                    w = Wz[q]
                    s = 0
                    for j in range(dz + 1):
                        if col[j]:
                            s += w[j] * col[j]
                    T2[ix][q][r] = s

        # Mode-1 contraction (x axis): B[p][q][r] = sum_i Wx[p][i] * T2[i][q][r]
        min_coeff = None
        for p in range(dx + 1):
            wx = Wx[p]
            for q in range(dz + 1):
                for r in range(dv + 1):
                    s = 0
                    for i in range(dx + 1):
                        val = T2[i][q][r]
                        if val:
                            s += wx[i] * val
                    if s < 0:
                        raise AssertionError(
                            f"{label}: negative 3D Bernstein coeff at ({p},{q},{r}) on "
                            f"x={xb}, z={zb}, v={vb}: scaled={s}"
                        )
                    if min_coeff is None or s < min_coeff:
                        min_coeff = s
        assert min_coeff is not None and min_coeff >= 0
        return min_coeff


X3 = Poly3D.var(0)
Z3 = Poly3D.var(1)
V3 = Poly3D.var(2)


# =============================================================================
# 3. Direct Algebraic Identity Verification (Lemmas 5, 7, 8, 9)
# =============================================================================

def verify_algebraic_identities():
    """Verify every closed-form polynomial identity cited in the paper."""
    # (a) Self-check 3D Bernstein matrix against exact Fraction evaluation on a nontrivial poly
    # Note: (x - 1/5)^2 has b_1 = (0-1/5)(1/2-1/5) = -3/50 on [0,1/2], so + 1/10 shifts b_1 to +1/25 > 0.
    test_p = (X3 - Fraction(1, 5)) ** 2 + Fraction(1, 10) + (Z3 * V3) * (Poly3D.const(1) - V3)
    test_p.check_bernstein_nonneg_3d(
        (Fraction(0), Fraction(1, 2)),
        (Fraction(0), Fraction(1)),
        (Fraction(0), Fraction(1)),
        "self_check_nonneg",
    )
    # Must FAIL on a poly that dips negative
    try:
        (X3 - Fraction(1, 4)).check_bernstein_nonneg_3d(
            (Fraction(0), Fraction(1, 2)),
            (Fraction(0), Fraction(1)),
            (Fraction(0), Fraction(1)),
            "self_check_neg",
        )
        raise RuntimeError("3D Bernstein checker failed to reject negative polynomial!")
    except AssertionError:
        pass

    # (b) Lemma 8(2)-(3): (v, D(v)) rational parametrization & E_h <= (3/20)(x - u_h^4)
    D = Poly3D.const(1) + 2 * V3 - V3 ** 2
    one_m_v = Poly3D.const(1) - V3
    # 2 v^2 + 4 v (1-v) + (1-v)^2 == D(v)
    lhs_id1 = 2 * (V3 ** 2) + 4 * V3 * one_m_v + one_m_v ** 2
    assert (lhs_id1 - D).terms == {}, "Lemma 8(2) identity 1 failed"
    # (D(v) + (1-v)^2) * (1-v)^2 / 2 == (1-v)^2 * ((1-v)^2 + 2v(1-v) + v^2) == (1-v)^2
    # Wait: check ((L + P)*P/2) * D^2 == ((1-v)*L)^2 -> (D + (1-v)^2)*(1-v)^2 == 2*(1-v)^2 ... wait!
    # Check: (D + (1-v)^2)*(1-v)^2 / 2: D + (1-v)^2 = (1+2v-v^2)+(1-2v+v^2) = 2!
    # So (D + (1-v)^2)*(1-v)^2 / 2 == (1-v)^2 == (1-v)^2!
    lhs_mr = (D + one_m_v ** 2) * (one_m_v ** 2)
    rhs_mr = 2 * (one_m_v ** 2)
    assert (lhs_mr - rhs_mr).terms == {}, "Lemma 8(2) M_R identity failed"
    # D(v) - (1-v)^2 == 4v - 2v^2
    assert ((D - one_m_v ** 2) - (4 * V3 - 2 * (V3 ** 2))).terms == {}, "Region-A (x - P_h) identity failed"
    # 3 D(v) - 20 v(1-v) == 17(v - 7/17)^2 + 2/17
    lhs_320 = 3 * D - 20 * V3 * one_m_v
    rhs_320 = 17 * ((V3 - Fraction(7, 17)) ** 2) + Fraction(2, 17)
    assert (lhs_320 - rhs_320).terms == {}, "Lemma 8(3) 3/20 identity failed"
    # Check boundary cases v=0, v=1, L_h=0, P_h=0 directly
    for v_test in [Fraction(0), Fraction(1), Fraction(7, 17), Fraction(1, 2)]:
        Dv = 1 + 2 * v_test - v_test ** 2
        assert 1 <= Dv <= 2
        for Lh in [Fraction(0), Fraction(1, 10), Fraction(1, 5)]:
            Ph = (1 - v_test) ** 2 * Lh / Dv
            Emax = v_test * (1 - v_test) * Lh / Dv
            MR = (1 - v_test) * Lh / Dv
            assert 2 * Emax ** 2 + 4 * Emax * Ph == (Lh - Ph) * Ph
            assert MR ** 2 == (Lh + Ph) * Ph / 2
            assert MR == Ph + Emax
            assert Emax <= Fraction(3, 20) * Lh

    # (c) Lemma 7(3): three quintic AM-GM factorizations
    U = X3
    assert ((3 * (U ** 5) + 2 - 5 * (U ** 3)) - ((U - 1) ** 2) * (3 * (U ** 3) + 6 * (U ** 2) + 4 * U + 2)).terms == {}
    assert ((2 * (U ** 5) + 3 - 5 * (U ** 2)) - ((U - 1) ** 2) * (2 * (U ** 3) + 4 * (U ** 2) + 6 * U + 3)).terms == {}
    assert (((U ** 5) + 4 - 5 * U) - ((U - 1) ** 2) * ((U ** 3) + 2 * (U ** 2) + 3 * U + 4)).terms == {}

    # (d) Lemma 5(3): Unconditional monotonicity in V for ALL V >= V_0 >= 0, m1 > 0, tau in R
    # Check exact rational identity on dense grid including huge V = 10^18 and negative/large tau
    for m1 in [Fraction(1, 10), Fraction(1), Fraction(116, 100), Fraction(122, 100), Fraction(50)]:
        for tau in [Fraction(-3), Fraction(0), Fraction(2, 5), Fraction(13, 20), Fraction(1) / m1, Fraction(10)]:
            for V0 in [Fraction(0), Fraction(13, 10000), Fraction(809, 10000), Fraction(100)]:
                for V in [V0, V0 + Fraction(1, 100), V0 + Fraction(1000), Fraction(10**18)]:
                    fV = ((2 * tau - tau ** 2 * m1) + Fraction(4, 3) * tau ** 2 * V / m1) / (1 + tau ** 2 * V)
                    fV0 = ((2 * tau - tau ** 2 * m1) + Fraction(4, 3) * tau ** 2 * V0 / m1) / (1 + tau ** 2 * V0)
                    diff = fV - fV0
                    expected = (
                        tau ** 2 * (V - V0) * (Fraction(1, 3) / m1 + m1 * (tau - Fraction(1) / m1) ** 2)
                        / ((1 + tau ** 2 * V) * (1 + tau ** 2 * V0))
                    )
                    assert diff == expected and diff >= 0, "Lemma 5(3) monotonicity identity failed!"

    # (e) Lemma 9(3): scalar bilateral shift identity (l-k)(k q^2 - l p^2) == k*l*(q-p)^2 - (l*p - k*q)^2
    # Plus direct check of eq. (2.11) on adversarial (p, q, v, w) with BOTH positive and negative v, w!
    for (d_b, eta_b) in [(Fraction(3, 4), Fraction(1, 2)), (Fraction(13, 20), Fraction(4, 5))]:
        c_b = d_b + 4 * eta_b
        gam_b = d_b + 2 * eta_b
        Lb = max(c_b / (c_b - 1), d_b / (1 - d_b), (1 + d_b) * (1 + c_b) / (c_b - d_b))
        for k, l in [(Fraction(1), c_b), (d_b, Fraction(1)), (1 + d_b, 1 + c_b)]:
            lhs = (l - k) * (k * (X3 ** 2) - l * (Z3 ** 2))
            rhs = k * l * ((X3 - Z3) ** 2) - (l * Z3 - k * X3) ** 2
            assert (lhs - rhs).terms == {}
            assert k * l / (l - k) <= Lb
        S = Fraction(7, 3)
        for p in [Fraction(0), Fraction(1, 5), Fraction(1), Fraction(3)]:
            for q in [Fraction(0), Fraction(1, 5), Fraction(1), Fraction(3), Fraction(10)]:
                for v in [-S, -S / 2, Fraction(0), S / 2, S]:
                    for w in [-S, -S / 2, Fraction(0), S / 2, S]:
                        lhs57 = (q ** 2 - gam_b * p ** 2) * v + (p ** 2 - gam_b * q ** 2) * w
                        rhs57 = 2 * eta_b * (p ** 2 * abs(v) + q ** 2 * abs(w)) + Lb * S * (q - p) ** 2
                        assert lhs57 <= rhs57, f"Eq (2.11) violated at p={p},q={q},v={v},w={w}"


# =============================================================================
# 4. Direct Combinatorial, Spectral & Complex-Fourier Tests of Lemmas 1-9
# =============================================================================

def _mat_mul_int(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n = len(A)
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for k in range(n):
            aik = Ai[k]
            if aik == 0:
                continue
            Bk = B[k]
            for j in range(n):
                if Bk[j]:
                    Ci[j] += aik * Bk[j]
    return C


def _mat_mul_complex(A: list[list[complex]], B: list[list[complex]]) -> list[list[complex]]:
    n = len(A)
    m = len(B[0])
    p = len(B)
    C = [[0j] * m for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for k in range(p):
            aik = Ai[k]
            if aik == 0:
                continue
            Bk = B[k]
            for j in range(m):
                Ci[j] += aik * Bk[j]
    return C


def _mat_pow_complex(A: list[list[complex]], exp: int) -> list[list[complex]]:
    n = len(A)
    res = [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]
    base = [row[:] for row in A]
    e = exp
    while e > 0:
        if e & 1:
            res = _mat_mul_complex(res, base)
        base = _mat_mul_complex(base, base)
        e >>= 1
    return res


def _trace_complex(A: list[list[complex]]) -> complex:
    return sum(A[i][i] for i in range(len(A)))


def _is_psd_cholesky_or_gershgorin(H: list[list[complex]], tol: float = 1e-9) -> bool:
    """Hermitian PSD check via LDL* / Cholesky with shift tol*I."""
    n = len(H)
    A = [[H[i][j] + (tol if i == j else 0.0) for j in range(n)] for i in range(n)]
    # Check Hermitian first
    for i in range(n):
        for j in range(i, n):
            if abs(H[i][j] - H[j][i].conjugate()) > 1e-8:
                return False
    # Attempt Cholesky on H + tol*I
    L = [[0j] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = A[i][j]
            for k in range(j):
                s -= L[i][k] * L[j][k].conjugate()
            if i == j:
                if s.real < 0.0 or abs(s.imag) > 1e-7:
                    return False
                L[i][j] = math.sqrt(max(0.0, s.real))
            else:
                if abs(L[j][j]) < 1e-15:
                    L[i][j] = 0j
                else:
                    L[i][j] = s / L[j][j]
    return True


def _group_ops(kind: str):
    """Return (N, add, neg, char_fn) for finite abelian group Z_N or Z_2^3."""
    if kind.startswith("Z_"):
        N = int(kind.split("_")[1])
        def add(a, b): return (a + b) % N
        def neg(a): return (-a) % N
        def chi(j, s): return cmath.exp(2j * math.pi * (j * s) / N)
        return N, add, neg, chi
    elif kind == "Z2^3":
        N = 8
        def add(a, b): return a ^ b
        def neg(a): return a
        def chi(j, s):
            parity = bin(j & s).count("1") & 1
            return -1.0 + 0j if parity else 1.0 + 0j
        return N, add, neg, chi
    else:
        raise ValueError(kind)


def test_exact_combinatorial_reduction():
    """
    Test Theorem 1 / Corollary 1 reduction:
      t(f) = tr(T^5) and m^15 <= N^5 L
    on concrete finite abelian groups including NON-SYMMETRIC sets A != -A on
    Z_5, Z_7, Z_9, and Z_2^3.
    """
    cases = [
        ("Z_5", [0, 1], True),         # non-symmetric! -A = {0, 4} != A; density 2/5
        ("Z_5", [0, 1, 3], True),      # non-symmetric! -A = {0, 2, 4} != A; density 3/5
        ("Z_7", [0, 1], True),         # non-symmetric! density 2/7
        ("Z_7", [0, 1, 3], True),      # Singer diff set, non-symmetric! density 3/7
        ("Z_9", [0, 1], True),         # non-symmetric! density 2/9
        ("Z_9", [0, 1, 2, 4], True),   # non-symmetric! density 4/9
        ("Z2^3", [0], False),          # sharp density 1/8 >= 4/39 (subgroup)
        ("Z2^3", [0, 1, 2, 4], False), # density 1/2
    ]
    for kind, A_list, expect_nonsym in cases:
        N, add, neg, _ = _group_ops(kind)
        A = set(A_list)
        m = len(A)
        negA = {neg(a) for a in A}
        if expect_nonsym:
            assert A != negA, f"Expected non-symmetric A on {kind}, got {A}"
        assert 39 * m >= 4 * N

        # Independent Route 1: Exact combinatorial count L of 10-tuples (x, y) in G^5 x G^5
        # satisfying x_i + y_{i+d} in A for all i in Z/5, d in {0, 1, 2}.
        # Factor over independent y_k: y_k satisfies x_{k-2}+y_k, x_{k-1}+y_k, x_k+y_k in A.
        triple_cnt = {}
        for x0 in range(N):
            for x1 in range(N):
                for x2 in range(N):
                    c = 0
                    for y in range(N):
                        if add(x0, y) in A and add(x1, y) in A and add(x2, y) in A:
                            c += 1
                    triple_cnt[(x0, x1, x2)] = c
        L = 0
        for x in itertools.product(range(N), repeat=5):
            prod = 1
            for k in range(5):
                prod *= triple_cnt[(x[(k - 2) % 5], x[(k - 1) % 5], x[k])]
                if prod == 0:
                    break
            L += prod

        # Cross-check on Z_5 against direct definition t(f) with offsets {-1, 0, 1}
        if N == 5:
            L_alt = 0
            for a in itertools.product(range(N), repeat=5):
                p = 1
                for k in range(5):
                    # b_k appears in a_{k-1}+b_k, a_k+b_k, a_{k+1}+b_k
                    p *= triple_cnt[(a[(k - 1) % 5], a[k], a[(k + 1) % 5])]
                L_alt += p
            assert L_alt == L, f"Reindexing mismatch on {kind}"

        # Independent Route 2: Exact integer matrix T_int on S = {(a,b) : a+b in A}
        # In L^2(S, pi), pi(i) = 1/(m*N), W(a,d)W(c,b) = (N/m)^2 * 1_A(a+d) 1_A(c+b).
        # So T_mat[i][j] = (N / m^3) * 1_A(a_i + b_j) * 1_A(a_j + b_i).
        S = [(a, b) for a in range(N) for b in range(N) if add(a, b) in A]
        assert len(S) == N * m
        M_int = [
            [1 if (add(a, d) in A and add(c, b) in A) else 0 for (c, d) in S]
            for (a, b) in S
        ]
        # Verify M_int is symmetric even when A != -A!
        for i in range(len(S)):
            for j in range(i + 1, len(S)):
                assert M_int[i][j] == M_int[j][i], f"T not symmetric for non-symmetric A on {kind}!"
        M2 = _mat_mul_int(M_int, M_int)
        M4 = _mat_mul_int(M2, M2)
        M5 = _mat_mul_int(M4, M_int)
        tr_M5 = sum(M5[i][i] for i in range(len(S)))
        # tr(T^5) = (N / m^3)^5 * tr(M_int^5) = N^5 * tr_M5 / m^15
        # Wait: check! Since t(f) = N^5 * L / m^15, we must have tr_M5 == L!
        assert tr_M5 == L, f"tr(T^5) != t(f) on {kind} A={A}: tr_M5={tr_M5} vs L={L}"
        assert m ** 15 <= (N ** 5) * L, f"Corollary 1 violated on {kind} A={A}"

        # Also check Lemma 2(1) four-step fold tr(T^4) <= tr(D T^3) in exact integer arithmetic!
        # h(i) = (N / m^3) * row_sum(M_int[i])
        h_int = [sum(row) for row in M_int]
        M3 = _mat_mul_int(M2, M_int)
        tr_M4 = sum(M4[i][i] for i in range(len(S)))
        tr_DM3 = sum(h_int[i] * M3[i][i] for i in range(len(S)))
        assert tr_M4 <= tr_DM3, f"Four-step fold failed on {kind} A={A}"

        # Exact Lemma 3(2) trace identity check on Z_5 (with exact Fraction)
        if kind == "Z_5" and A == {0, 1}:
            scale = Fraction(N, m ** 3)
            ns = len(S)
            T_f = [[M_int[i][j] * scale for j in range(ns)] for i in range(ns)]
            h_f = [h_int[i] * scale for i in range(ns)]
            r_val = Fraction(3, 100)
            # Build J = T^2 - (1/6) D T + r T
            def mmf(X, Y):
                out = [[Fraction(0)] * ns for _ in range(ns)]
                for i in range(ns):
                    for k in range(ns):
                        if X[i][k] == 0: continue
                        for j in range(ns):
                            if Y[k][j] != 0:
                                out[i][j] += X[i][k] * Y[k][j]
                return out
            T2_f = mmf(T_f, T_f)
            T3_f = mmf(T2_f, T_f)
            T4_f = mmf(T3_f, T_f)
            T5_f = mmf(T4_f, T_f)
            J_f = [[T2_f[i][j] - Fraction(1, 6) * h_f[i] * T_f[i][j] + r_val * T_f[i][j] for j in range(ns)] for i in range(ns)]
            Jt_f = [[J_f[j][i] for j in range(ns)] for i in range(ns)]
            S_f = [[T_f[i][j] + (Fraction(1, 3) * h_f[i] if i == j else Fraction(0)) for j in range(ns)] for i in range(ns)]
            lhs_tr = sum(mmf(mmf(Jt_f, S_f), J_f)[i][i] for i in range(ns))
            # RHS from the paper:
            # tr(T^5) + (1/36) tr(DTDT^2) - (1/9) tr(D^2 T^3) + 2r tr(T^4) + (r/3) tr(DT^3) + r^2 tr(T^3) + (1/108) tr(D(D-6rI)^2 T^2)
            trT5 = sum(T5_f[i][i] for i in range(ns))
            trDTDT2 = sum(h_f[i] * T_f[i][j] * h_f[j] * T2_f[j][i] for i in range(ns) for j in range(ns))
            trD2T3 = sum((h_f[i] ** 2) * T3_f[i][i] for i in range(ns))
            trT4 = sum(T4_f[i][i] for i in range(ns))
            trDT3 = sum(h_f[i] * T3_f[i][i] for i in range(ns))
            trT3 = sum(T3_f[i][i] for i in range(ns))
            trLast = sum(h_f[i] * ((h_f[i] - 6 * r_val) ** 2) * T2_f[i][i] for i in range(ns))
            rhs_tr = (
                trT5 + Fraction(1, 36) * trDTDT2 - Fraction(1, 9) * trD2T3
                + 2 * r_val * trT4 + (r_val / 3) * trDT3 + (r_val ** 2) * trT3
                + Fraction(1, 108) * trLast
            )
            assert lhs_tr == rhs_tr, f"Lemma 3(2) trace identity mismatch: {lhs_tr} vs {rhs_tr}"


def test_complex_fourier_and_operator_lemmas(cert: dict):
    """
    Rigorously test Lemmas 1-9 on explicit non-symmetric functions f : G -> [0, 39/4]
    of mean 1 on Z_5, Z_7, Z_9, Z_2^3 with genuinely complex Fourier coefficients,
    plus 500 adversarial complex Fourier profiles for Lemma 6(2) and random complex
    Hermitian momentum blocks for Lemma 7(3).
    """
    C_star = 39.0 / 4.0
    K = C_star - 1.0
    P_K = 10.0 + 10.0 * K + 5.0 * K * K + K ** 3

    # Construct non-symmetric weighted functions with mean 1 and range in [0, 39/4]
    profiles = [
        ("Z_5", [0.0, 3.6, 0.2, 1.2, 0.0]),                  # non-symmetric, zero support points
        ("Z_5", [4.0, 0.7, 0.3, 0.0, 0.0]),                  # strongly asymmetric
        ("Z_7", [6.2, 0.5, 0.0, 0.3, 0.0, 0.0, 0.0]),        # high peak (< 9.75), non-symmetric
        ("Z_7", [0.0, 2.5, 2.5, 0.0, 2.0, 0.0, 0.0]),        # multi-peak asymmetric
        ("Z_9", [8.5, 0.5, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]),  # near C* = 9.75 peak!
        ("Z_9", [0.0, 3.2, 1.8, 0.5, 3.5, 0.0, 0.0, 0.0, 0.0]),  # broad asymmetric
        ("Z2^3", [7.5, 0.5, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]),      # Z_2^3 with order-2 chars
    ]

    saw_complex_fourier = 0
    for kind, f_vals in profiles:
        N, add, neg, chi = _group_ops(kind)
        assert len(f_vals) == N
        assert abs(sum(f_vals) / N - 1.0) < 1e-12
        assert all(0.0 <= v <= C_star for v in f_vals)

        # Fourier coefficients F_hat(j) = E_s[f(s) conj(chi_j(s))]
        fhat = [sum(f_vals[s] * chi(j, s).conjugate() for s in range(N)) / N for j in range(N)]
        assert abs(fhat[0] - 1.0) < 1e-12
        if any(abs(fhat[j].imag) > 0.05 for j in range(1, N)):
            saw_complex_fourier += 1
        s_vec = [abs(fhat[j]) for j in range(N)]
        alpha = [fhat[j] / s_vec[j] if s_vec[j] > 1e-14 else 1.0 + 0j for j in range(N)]
        F = [0j] + fhat[1:]
        u = [0.0] + s_vec[1:]

        # Check conjugate symmetry F_{-j} = conj(F_j), alpha_{-j} = conj(alpha_j)
        for j in range(N):
            nj = neg(j)
            assert abs(fhat[nj] - fhat[j].conjugate()) < 1e-11
            if s_vec[j] > 1e-14:
                assert abs(alpha[nj] - alpha[j].conjugate()) < 1e-11

        x = sum(uj ** 4 for uj in u)
        w = sum(uj ** 6 for uj in u)
        P = [sum((u[j] ** 2) * (u[add(h, neg(j))] ** 2) for j in range(N)) for h in range(N)]
        r_vec = [x - (u[h] ** 4) - P[h] for h in range(N)]
        e_val = sum((u[j] ** 4) * (x - P[j]) for j in range(N))

        # Lemma 1(3)
        assert sum(uj ** 2 for uj in u) <= K + 1e-11
        assert all(rh >= -1e-12 for rh in r_vec)
        assert -1e-12 <= e_val <= x * x + 1e-12

        # Build matrix T in counting coordinates on C^{G^2}: T_{(a,b),(c,d)} = w_ab w_cd W(a,d) W(c,b)
        pairs = [(a, b) for a in range(N) for b in range(N)]
        dim = N * N
        w_vec = [math.sqrt(f_vals[add(a, b)]) / N for (a, b) in pairs]
        T = [
            [
                w_vec[idx1] * w_vec[idx2] * f_vals[add(a, d)] * f_vals[add(c, b)] + 0j
                for idx2, (c, d) in enumerate(pairs)
            ]
            for idx1, (a, b) in enumerate(pairs)
        ]

        # h(a,b) = E_{c,d}[f(c+d) f(a+d) f(c+b)] and Lemma 1(2) Fourier formula
        h_s = [
            1.0 + sum((u[j] ** 2) * F[j] * chi(j, s) for j in range(1, N)).real
            for s in range(N)
        ]
        for idx1, (a, b) in enumerate(pairs):
            h_direct = sum(
                f_vals[add(c, d)] * f_vals[add(a, d)] * f_vals[add(c, b)]
                for c in range(N) for d in range(N)
            ) / (N * N)
            assert abs(h_direct - h_s[add(a, b)]) < 1e-10
        h_diag = [h_s[add(a, b)] for (a, b) in pairs]

        # Moments under pi
        pi = [f_vals[add(a, b)] / (N * N) for (a, b) in pairs]
        m1 = sum(pi[i] * h_diag[i] for i in range(dim))
        m2 = sum(pi[i] * (h_diag[i] ** 2) for i in range(dim))
        V = m2 - m1 * m1
        M3 = sum(pi[i] * h_diag[i] * ((h_diag[i] - m1) ** 2) for i in range(dim))
        assert abs(m1 - (1.0 + x)) < 1e-10
        assert V >= -1e-12 and M3 >= -1e-12

        # Lemma 2(1)-(2)
        T2 = _mat_mul_complex(T, T)
        T3 = _mat_mul_complex(T2, T)
        T4 = _mat_mul_complex(T3, T)
        T5 = _mat_mul_complex(T4, T)
        tf = _trace_complex(T5).real
        trT4 = _trace_complex(T4).real
        trDT3 = sum(h_diag[i] * T3[i][i].real for i in range(dim))
        assert trT4 <= trDT3 + 1e-9, "Lemma 2(1) failed"
        for i in range(dim):
            if pi[i] > 1e-14:
                # Diagonal kernel T^k(i,i) relative to pi = (counting diag T^k[i][i]) / pi[i]
                k2 = T2[i][i].real / pi[i]
                k3 = T3[i][i].real / pi[i]
                assert k2 <= (C_star ** 2) * h_diag[i] + 1e-8
                assert (h_diag[i] ** 4) - 1e-8 <= k3 <= (C_star ** 2) * (h_diag[i] ** 2) + 1e-8

        # Lemma 3(1): S = T + D/3 >= 0 in counting coords (restricted to S, or on all C^{G^2} since w_ab=0 outside S)
        S_mat = [
            [T[i][j] + ((h_diag[i] / 3.0) if (i == j and pi[i] > 0.0) else 0.0) for j in range(dim)]
            for i in range(dim)
        ]
        assert _is_psd_cholesky_or_gershgorin(S_mat), f"S = T + D/3 not PSD on {kind}!"

        # Lemma 3(2): verify sec2_xmax inequality t(f) >= m + n*x
        s2x = cert["sec2_xmax"]
        m_x = float(parse_frac(s2x["m"]))
        n_x = float(parse_frac(s2x["n"]))
        assert tf >= m_x + n_x * x - 1e-8, f"sec2_xmax violated on {kind}: tf={tf}, rhs={m_x + n_x*x}"

        # Lemma 4: V_ij, U, M = U*U, T = sum V_ij V_ji*, -T <= U U*
        def V_col(i, j):
            coef = math.sqrt(s_vec[i] * s_vec[j]) * alpha[i]
            return [w_vec[idx] * coef * chi(i, a) * chi(j, b).conjugate() for idx, (a, b) in enumerate(pairs)]

        # Check T == sum_{i,j} V_ij V_ji^*
        V_cache = [[V_col(i, j) for j in range(N)] for i in range(N)]
        for r1 in range(min(dim, 12)):
            for r2 in range(min(dim, 12)):
                val = sum(V_cache[i][j][r1] * V_cache[j][i][r2].conjugate() for i in range(N) for j in range(N))
                assert abs(val - T[r1][r2]) < 1e-10, "Lemma 4 T = sum V_ij V_ji* failed!"

        # Columns of U indexed by unordered distinct pairs i < j
        pair_idx = [(i, j) for i in range(N) for j in range(i + 1, N)]
        num_cols = len(pair_idx)
        inv_sqrt2 = 1.0 / math.sqrt(2.0)
        U_cols = [
            [(V_cache[i][j][r] - V_cache[j][i][r]) * inv_sqrt2 for r in range(dim)]
            for (i, j) in pair_idx
        ]
        # M = U^* U (num_cols x num_cols)
        M_mat = [
            [sum(U_cols[c1][r].conjugate() * U_cols[c2][r] for r in range(dim)) for c2 in range(num_cols)]
            for c1 in range(num_cols)
        ]
        # Check T + U U^* >= 0
        T_plus_UUt = [
            [
                T[r1][r2] + sum(U_cols[c][r1] * U_cols[c][r2].conjugate() for c in range(num_cols))
                for r2 in range(dim)
            ]
            for r1 in range(dim)
        ]
        assert _is_psd_cholesky_or_gershgorin(T_plus_UUt), "Lemma 4: T + U U^* not PSD!"
        trM5 = _trace_complex(_mat_pow_complex(M_mat, 5)).real

        # Lemma 5: Tilted zero-mode orthogonality u_tau perp v_h for ALL h != 0 & Rayleigh bound of Lemma 5(2)
        v_vecs = {}
        for h in range(1, N):
            denom = math.sqrt(2.0 * (1.0 + u[h]))
            v_vecs[h] = [
                w_vec[idx] * (alpha[h] * chi(h, a) + chi(h, b).conjugate()) / denom
                for idx, (a, b) in enumerate(pairs)
            ]
        # Orthonormality of {v_h}
        for h1 in range(1, N):
            for h2 in range(1, N):
                ip = sum(v_vecs[h1][r].conjugate() * v_vecs[h2][r] for r in range(dim))
                expected = 1.0 if h1 == h2 else 0.0
                assert abs(ip - expected) < 1e-10, f"v_h not orthonormal: <v_{h1},v_{h2}>={ip}"

        for tau in [-2.5, 0.0, 0.45, 0.65, 3.0]:
            norm_u = math.sqrt(1.0 + tau * tau * V)
            u_tau = [w_vec[r] * (1.0 + tau * (h_diag[r] - m1)) / norm_u + 0j for r in range(dim)]
            # Unit norm
            assert abs(sum(abs(z) ** 2 for z in u_tau) - 1.0) < 1e-10
            # Strict orthogonality <u_tau, v_h> = 0 for EVERY h != 0!
            for h in range(1, N):
                ip = sum(u_tau[r].conjugate() * v_vecs[h][r] for r in range(dim))
                assert abs(ip) < 1e-10, f"Lemma 5(1) FAILED: <u_tau, v_{h}> = {ip}!"
            # Rayleigh quotient <u_tau, T u_tau> and the bound of Lemma 5(2)
            q_tau = sum(
                u_tau[r1].conjugate() * T[r1][r2] * u_tau[r2]
                for r1 in range(dim) for r2 in range(dim)
            ).real
            rhs42 = m1 + ((2.0 * tau - tau * tau * m1) * V + (4.0 / 3.0) * (tau * tau * V * V) / m1 - (tau * tau / 3.0) * M3) / (1.0 + tau * tau * V)
            assert q_tau >= rhs42 - 1e-9, f"Lemma 5(2) bound failed: {q_tau} < {rhs42}"
            # Lemma 4 spectral mass inequality with {u_tau} U {v_h}
            q_hs = [
                sum(v_vecs[h][r1].conjugate() * T[r1][r2] * v_vecs[h][r2] for r1 in range(dim) for r2 in range(dim)).real
                for h in range(1, N)
            ]
            lhs41 = max(q_tau, 0.0) ** 5 + sum(max(qh, 0.0) ** 5 for qh in q_hs)
            assert lhs41 <= tf + trM5 + 1e-7, f"Lemma 4 eq (2.4) failed: {lhs41} > {tf + trM5}"

        # Lemma 6(1)-(4): q_h identity, variance identity, symmetrized |R_h|, Modes U & C
        R_vals = [0.0] * N
        for h in range(1, N):
            qh = sum(v_vecs[h][r1].conjugate() * T[r1][r2] * v_vecs[h][r2] for r1 in range(dim) for r2 in range(dim)).real
            Rh = sum((u[i] ** 2) * (alpha[h].conjugate() * F[i] * F[add(h, neg(i))]).real for i in range(N))
            R_vals[h] = Rh
            assert abs((1.0 + u[h]) * qh - (u[h] * ((1.0 + u[h]) ** 2) + P[h] + Rh)) < 1e-9, "Lemma 6(1) q_h failed"
            MR = math.sqrt(max(0.0, (x - u[h] ** 4 + P[h]) * P[h] / 2.0))
            assert abs(Rh) <= MR + 1e-10, f"Lemma 6(2) |R_h| bound failed: {abs(Rh)} > {MR}"
            # Mode U test
            delta_t, sig_t = 1.5, 0.6
            lhs_u = max(qh, 0.0) ** 5 - 5 * delta_t * (u[h] ** 3) * Rh - 5 * delta_t * (u[h] ** 6)
            rhs_u = (
                5 * delta_t * (u[h] ** 4) + 10 * delta_t * (u[h] ** 5) + 5 * delta_t * (u[h] ** 3) * P[h]
                - 3 * sig_t * delta_t * (u[h] ** 3) * (1 + u[h])
                - (delta_t ** 2) * (u[h] ** 6) * ((1 + u[h]) ** 2) / (sig_t ** 3)
            )
            assert lhs_u >= rhs_u - 1e-9, "Lemma 6(3) Mode U failed"
            # Mode C test (choose eta0 satisfying clamp delta*(1+u_h) >= eta0^4 * u_h)
            eta0 = 1.0 if delta_t * (1.0 + u[h]) >= u[h] else 0.5
            assert delta_t * (1.0 + u[h]) >= (eta0 ** 4) * u[h]
            rhs_c = (
                5 * (eta0 ** 4) * (u[h] ** 4) * (u[h] * (1 + u[h]) + P[h] / (1 + u[h]))
                - 4 * (eta0 ** 5) * (u[h] ** 5)
                - 5 * delta_t * (u[h] ** 6)
                - 5 * (u[h] ** 3) * (delta_t - (eta0 ** 4) * u[h] / (1 + u[h])) * MR
            )
            assert lhs_u >= rhs_c - 1e-9, "Lemma 6(4) Mode C failed"
        assert abs(w + sum((u[h] ** 3) * R_vals[h] for h in range(1, N)) - (x * x + V)) < 1e-9, "Lemma 6(1) variance id failed"

        # Lemma 7(1)-(3) & Lemma 8(1)-(3): momentum block diagonality, 8-term identity, E_h bound
        for c1, (i1, j1) in enumerate(pair_idx):
            for c2, (i2, j2) in enumerate(pair_idx):
                if add(i1, j1) != add(i2, j2):
                    assert abs(M_mat[c1][c2]) < 1e-10, f"Lemma 7(1) M not momentum-block-diagonal!"

        c5_blocks = 0.0
        for h in range(N):
            blk_cols = [c for c, (i, j) in enumerate(pair_idx) if add(i, j) == h]
            if not blk_cols:
                continue
            Mh = [[M_mat[c1][c2] for c2 in blk_cols] for c1 in blk_cols]
            trMh5 = _trace_complex(_mat_pow_complex(Mh, 5)).real
            if h == 0:
                c5_blocks += trMh5
                continue
            # Identify (0, h) column
            pos0 = [k for k, c in enumerate(blk_cols) if pair_idx[c] == (0, h)]
            assert len(pos0) == 1
            p0 = pos0[0]
            ah = Mh[p0][p0].real
            assert abs(ah - u[h] * (1.0 - u[h])) < 1e-10, "Lemma 7(2) a_h mismatch"
            rest = [k for k in range(len(blk_cols)) if k != p0]
            bh = [Mh[k][p0] for k in rest]
            dh2 = sum(abs(z) ** 2 for z in bh)
            Qh = [[Mh[k1][k2] for k2 in rest] for k1 in rest]
            Qh2 = _mat_mul_complex(Qh, Qh) if rest else []
            Qh3 = _mat_mul_complex(Qh2, Qh) if rest else []
            Qh5 = _mat_mul_complex(Qh3, Qh2) if rest else []
            trQh5 = _trace_complex(Qh5).real if rest else 0.0
            c5_blocks += trQh5
            def qform(Mat, vec):
                return sum(vec[i].conjugate() * Mat[i][j] * vec[j] for i in range(len(vec)) for j in range(len(vec))).real
            bQb = qform(Qh, bh) if rest else 0.0
            bQ2b = qform(Qh2, bh) if rest else 0.0
            bQ3b = qform(Qh3, bh) if rest else 0.0
            # Exact 8-term identity (the paper)
            eight_term = (
                ah ** 5 + trQh5 + 5 * (ah ** 3) * dh2 + 5 * ah * (dh2 ** 2)
                + 5 * (ah ** 2 + dh2) * bQb + 5 * ah * bQ2b + 5 * bQ3b
            )
            assert abs(trMh5 - eight_term) < 1e-8, f"Lemma 7(3) 8-term mismatch: {trMh5} vs {eight_term}"
            # Lemma 8(1) & (3): 2 E_h^2 + 4 E_h P_h <= r_h P_h and E_h <= (3/20)(x - u_h^4)
            Eh = (dh2 / u[h]) if u[h] > 1e-14 else 0.0
            assert 2 * Eh * Eh + 4 * Eh * P[h] <= r_vec[h] * P[h] + 1e-9, "Lemma 8(1) failed"
            assert Eh <= 0.15 * (x - u[h] ** 4) + 1e-9, "Lemma 8(3) failed"

        # Lemma 9(1)-(3): Q = D_0 + R, c^5 bound, 4 S_0 <= x(x^2 - e) - T_0, bilateral shift
        nz_cols = [c for c, (i, j) in enumerate(pair_idx) if i > 0 and j > 0]
        Q_mat = [[M_mat[c1][c2] for c2 in nz_cols] for c1 in nz_cols]
        lam_diag = [u[pair_idx[c][0]] * u[pair_idx[c][1]] for c in nz_cols]
        R_mat = [[Q_mat[a][b] - (lam_diag[a] if a == b else 0.0) for b in range(len(nz_cols))] for a in range(len(nz_cols))]
        c5_direct = _trace_complex(_mat_pow_complex(Q_mat, 5)).real if nz_cols else 0.0
        assert abs(c5_direct - c5_blocks) < 1e-8
        S0 = sum((lam_diag[a] ** 3) * (abs(R_mat[a][b]) ** 2) for a in range(len(nz_cols)) for b in range(len(nz_cols)))
        um = max(u[1:])
        assert c5_direct <= 0.5 * (1.0 + 5.0 * um) * x * w + P_K * S0 + 1e-8, "Lemma 9(1) c^5 failed"
        # T_0 = sum_{i,j,k} u_i^4 u_j^4 Re(C_i(k) conj(C_i(k-j))), C_i(k) = F_k F_{i-k}
        T0 = 0.0
        for i in range(N):
            if u[i] == 0: continue
            ui4 = u[i] ** 4
            Ci = [F[k] * F[add(i, neg(k))] for k in range(N)]
            for j in range(N):
                if u[j] == 0: continue
                T0 += ui4 * (u[j] ** 4) * sum((Ci[k] * Ci[add(k, neg(j))].conjugate()).real for k in range(N))
        assert 4.0 * S0 <= x * (x * x - e_val) - T0 + 1e-8, "Lemma 9(2) 4 S_0 <= x(x^2-e) - T_0 failed"
        for (d_b, eta_b) in [(0.75, 0.5), (0.65, 0.8)]:
            c_b = d_b + 4 * eta_b
            gam_b = d_b + 2 * eta_b
            Lb = max(c_b / (c_b - 1), d_b / (1 - d_b), (1 + d_b) * (1 + c_b) / (c_b - d_b))
            assert gam_b * x * T0 >= -(eta_b ** 2 * x * x + Lb * e_val) * (x * x - e_val) - 1e-8, "Lemma 9(3) bilateral shift failed"

    assert saw_complex_fourier >= 4, "Must exercise genuinely non-real complex Fourier profiles!"

    # Adversarial random complex Fourier stress test of Lemma 6(2) on Z_5, Z_7, Z_9, Z_11
    rng = random.Random(20261226)
    for N in [5, 7, 9, 11]:
        for _ in range(125):
            F = [0j] * N
            for j in range(1, (N + 1) // 2):
                mag = rng.random() ** 2
                ph = rng.uniform(0, 2 * math.pi)
                val = mag * cmath.exp(1j * ph)
                F[j] = val
                F[N - j] = val.conjugate()
            u = [abs(z) for z in F]
            alpha = [F[j] / u[j] if u[j] > 1e-15 else 1.0 + 0j for j in range(N)]
            x = sum(uj ** 4 for uj in u)
            for h in range(1, N):
                Ph = sum((u[i] ** 2) * (u[(h - i) % N] ** 2) for i in range(N))
                Rh = sum((u[i] ** 2) * (alpha[h].conjugate() * F[i] * F[(h - i) % N]).real for i in range(N))
                assert Rh * Rh <= 0.5 * (x - u[h] ** 4 + Ph) * Ph + 1e-12, "Adversarial Lemma 6(2) failed!"

    # Adversarial explicit complex Hermitian 5x5 block matrix check of Lemma 7(3) 8-term identity
    for _ in range(25):
        a_val = rng.uniform(0.0, 1.0)
        b_vec = [complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for _ in range(4)]
        # Make random complex Hermitian PSD 4x4 matrix Q = B^* B
        B = [[complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for _ in range(4)] for _ in range(4)]
        Q = [[sum(B[k][i].conjugate() * B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
        M = [[0j] * 5 for _ in range(5)]
        M[0][0] = a_val + 0j
        for i in range(4):
            M[i + 1][0] = b_vec[i]
            M[0][i + 1] = b_vec[i].conjugate()
            for j in range(4):
                M[i + 1][j + 1] = Q[i][j]
        trM5 = _trace_complex(_mat_pow_complex(M, 5)).real
        Q2 = _mat_mul_complex(Q, Q)
        Q3 = _mat_mul_complex(Q2, Q)
        trQ5 = _trace_complex(_mat_pow_complex(Q, 5)).real
        d2 = sum(abs(z) ** 2 for z in b_vec)
        def qf(Mat):
            return sum(b_vec[i].conjugate() * Mat[i][j] * b_vec[j] for i in range(4) for j in range(4)).real
        eight = (
            a_val ** 5 + trQ5 + 5 * (a_val ** 3) * d2 + 5 * a_val * (d2 ** 2)
            + 5 * (a_val ** 2 + d2) * qf(Q) + 5 * a_val * qf(Q2) + 5 * qf(Q3)
        )
        assert abs(trM5 - eight) < 1e-8, f"Complex Hermitian 8-term identity failed: {trM5} vs {eight}"


# =============================================================================
# 5. Clean-Room Exact Certificate Verification (Strictly from the paper Sec. 3-6)
# =============================================================================

def build_sec2_polys(
    C_star: Fraction,
    a: Fraction,
    b: Fraction,
    r: Fraction,
    thV: Fraction,
    thM3: Fraction,
    m: Fraction,
    n: Fraction,
    x_anchor: Fraction,
) -> tuple[list[Fraction], list[Fraction]]:
    """
    Build P_lo(h; x_anchor) and P_hi(h; x_anchor) directly from the paper Lemma 3(2)
    lines 175-178:
      R_r(h) = h^2/12 - 7*r*h/3 - r^2
      B(h; x) = (64ab/9 + 8br/3 + thV) h^2 - (4b/3) h^3 - (C*^2/108) h^2 (h - 6r)^2
                - (32 b a^2 / 9 + 4 b^2 / 3 + n + 2 thV) h + (n + thV - m)
                - thM3 * h * (h - 1 - x)^2
      P_lo = B + R_r * h^4
      P_hi = B + R_r * C*^2 * h^2
    """
    assert b >= 0 and r >= 0 and thV >= 0 and thM3 >= 0

    R_r = [-r * r, -Fraction(7, 3) * r, Fraction(1, 12)]

    # Base cubic part of B(h; x)
    c0 = n + thV - m
    c1 = -(Fraction(32, 9) * b * a * a + Fraction(4, 3) * b * b + n + 2 * thV)
    c2 = Fraction(64, 9) * a * b + Fraction(8, 3) * b * r + thV
    c3 = -Fraction(4, 3) * b
    B = [c0, c1, c2, c3]

    # Subtract (C*^2 / 108) * h^2 * (h - 6r)^2
    h_minus_6r = [-6 * r, Fraction(1)]
    term_C = poly1_mul([Fraction(0), Fraction(0), -(C_star * C_star) / 108], poly1_mul(h_minus_6r, h_minus_6r))
    B = poly1_add(B, term_C)

    # Subtract thM3 * h * (h - 1 - x)^2
    if thM3 != 0:
        h_minus_m1 = [-(1 + x_anchor), Fraction(1)]
        term_M3 = poly1_mul([Fraction(0), -thM3], poly1_mul(h_minus_m1, h_minus_m1))
        B = poly1_add(B, term_M3)

    P_lo = poly1_add(B, poly1_mul(R_r, [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1)]))
    P_hi = poly1_add(B, poly1_mul(R_r, [Fraction(0), Fraction(0), C_star * C_star]))
    # the paper Lemma 3(2) line 177 evaluates both P_lo and P_hi in the degree-6 Bernstein basis
    # (degree-elevating P_hi from degree 4 to degree 6 preserves P_hi identically and refines
    # its Bernstein control polygon; mathematically sum_{i=0}^6 b_i B_{i,6}(s) = P_hi(a+(b-a)s) >= 0).
    while len(P_lo) < 7:
        P_lo.append(Fraction(0))
    while len(P_hi) < 7:
        P_hi.append(Fraction(0))
    return P_lo, P_hi


def verify_sec2_tree_1d(poly: list[Fraction], tree: dict, label: str) -> int:
    """Verify poly(h) >= 0 for ALL h >= 0 via seamless [0, h_split] Bernstein + Taylor at h_split."""
    h_split = parse_frac(tree["h_split"])
    assert h_split > 0, f"{label}: h_split must be > 0"
    ivs = tree["intervals"]
    assert isinstance(ivs, list) and len(ivs) >= 1, f"{label}: empty intervals"

    cur = Fraction(0)
    for idx, pair in enumerate(ivs):
        lo = parse_frac(pair[0])
        hi = parse_frac(pair[1])
        assert lo == cur, f"{label}: gap/overlap at subinterval {idx}: expected {cur}, got {lo}"
        assert lo < hi, f"{label}: degenerate subinterval [{lo}, {hi}]"
        bern = poly1_bernstein_exact(poly, lo, hi)
        for j, bc in enumerate(bern):
            if bc < 0:
                raise AssertionError(f"{label}: negative 1D Bernstein coeff {bc} at iv {idx} [{lo},{hi}] idx {j}")
        cur = hi
    assert cur == h_split, f"{label}: partition ended at {cur}, expected h_split={h_split}"

    taylor = poly1_taylor_at(poly, h_split)
    for k, tc in enumerate(taylor):
        if tc < 0:
            raise AssertionError(f"{label}: negative Taylor coeff {tc} at h_split={h_split} deg {k}")
    return len(ivs)


def verify_sec2_certificate(
    C_star: Fraction,
    sec2: dict,
    thV: Fraction,
    thM3: Fraction,
    required_anchors: list[Fraction],
    label: str,
) -> tuple[Fraction, Fraction, int]:
    """Verify Lemma 3(2) certificate at all required anchors; returns (m, n, subinterval_count)."""
    a = parse_frac(sec2["a"])
    b = parse_frac(sec2["b"])
    r = parse_frac(sec2["r"])
    m = parse_frac(sec2["m"])
    n = parse_frac(sec2["n"])
    assert b >= 0 and r >= 0, f"{label}: b and r must be >= 0"

    entries = sec2["bernstein"]
    assert isinstance(entries, list) and len(entries) >= len(required_anchors)
    checked_anchors = set()
    total_subivs = 0
    for entry in entries:
        x_anc = parse_frac(entry["x_anchor"])
        P_lo, P_hi = build_sec2_polys(C_star, a, b, r, thV, thM3, m, n, x_anc)
        total_subivs += verify_sec2_tree_1d(P_lo, entry["lo"], f"{label}[x={x_anc}].lo")
        total_subivs += verify_sec2_tree_1d(P_hi, entry["hi"], f"{label}[x={x_anc}].hi")
        checked_anchors.add(x_anc)

    if thM3 > 0:
        for req in required_anchors:
            assert req in checked_anchors, f"{label}: missing required concavity anchor x={req} (have {checked_anchors})"
    else:
        assert len(checked_anchors) >= 1, f"{label}: no anchor verified"
    return m, n, total_subivs


def verify_2d_exact_grid_cover(
    boxes: list[dict],
    z_lo: Fraction,
    z_hi: Fraction,
    v_lo: Fraction,
    v_hi: Fraction,
    label: str,
) -> None:
    """
    Independent exact 2D coverage check (grid-cell decomposition, NOT sweep-line):
    Every elementary cell [Z_i, Z_{i+1}] x [V_j, V_{j+1}] inside [z_lo, z_hi] x [v_lo, v_hi]
    must be completely contained in at least one valid closed box from `boxes`.
    """
    assert z_lo < z_hi and v_lo < v_hi
    rects = []
    zs = {z_lo, z_hi}
    vs = {v_lo, v_hi}
    for idx, box in enumerate(boxes):
        za = parse_frac(box["z"][0])
        zb = parse_frac(box["z"][1])
        va = parse_frac(box["v"][0])
        vb = parse_frac(box["v"][1])
        assert za < zb and va < vb, f"{label}: degenerate box {idx}"
        assert z_lo <= za and zb <= z_hi, f"{label}: box {idx} z=[{za},{zb}] outside [{z_lo},{z_hi}]"
        assert v_lo <= va and vb <= v_hi, f"{label}: box {idx} v=[{va},{vb}] outside [{v_lo},{v_hi}]"
        rects.append((za, zb, va, vb))
        zs.add(za); zs.add(zb)
        vs.add(va); vs.add(vb)

    z_sorted = sorted(zs)
    v_sorted = sorted(vs)
    for i in range(len(z_sorted) - 1):
        cz0, cz1 = z_sorted[i], z_sorted[i + 1]
        for j in range(len(v_sorted) - 1):
            cv0, cv1 = v_sorted[j], v_sorted[j + 1]
            covered = False
            for (za, zb, va, vb) in rects:
                if za <= cz0 and cz1 <= zb and va <= cv0 and cv1 <= vb:
                    covered = True
                    break
            if not covered:
                raise AssertionError(
                    f"{label}: uncovered 2D cell [{cz0}, {cz1}] x [{cv0}, {cv1}]!"
                )


def verify_certificate_cleanroom(cert: dict, expected_C_star: Fraction = Fraction(39, 4)) -> dict:
    """Full clean-room exact verification of cert_green12_4of39.json strictly from the paper."""
    C_star = parse_frac(cert["C_star"])
    assert C_star == expected_C_star, f"Unexpected C_star={C_star} (expected {expected_C_star})"
    assert C_star >= 2, "Lemma 9(1) requires K = C* - 1 >= 1"
    K = C_star - 1
    P_K = 10 + 10 * K + 5 * (K ** 2) + (K ** 3)

    # -------------------------------------------------------------------------
    # Step 2 (the paper): Small-x exclusion on (0, x0]
    # -------------------------------------------------------------------------
    sm = cert["small_x"]
    x0 = parse_frac(sm["x0"])
    gamma = parse_frac(sm["gamma"])
    K14 = parse_frac(sm["K14"])
    K12 = parse_frac(sm["K12"])
    K34 = parse_frac(sm["K34"])
    u0p = parse_frac(sm["x0_14"])
    r0p = parse_frac(sm["x0_12"])
    s3p = parse_frac(sm["inv_sqrt3"])
    d_sm = parse_frac(sm["d_bilat"])
    eta_sm = parse_frac(sm["eta_bilat"])

    # Verify every rational power bound in exact integer/Fraction arithmetic
    assert x0 > 0 and gamma > 0
    assert K14 > 0 and (K14 ** 4) >= K, "small_x: K14^4 < K"
    assert K12 > 0 and (K12 ** 2) >= K, "small_x: K12^2 < K"
    assert K34 > 0 and (K34 ** 4) >= (K ** 3), "small_x: K34^4 < K^3"
    assert u0p > 0 and (u0p ** 4) >= x0, "small_x: x0_14^4 < x0"
    assert r0p > 0 and (r0p ** 2) >= x0, "small_x: x0_12^2 < x0"
    assert s3p > 0 and 3 * (s3p ** 2) >= 1, "small_x: 3 * inv_sqrt3^2 < 1"
    # Note the paper bounds w <= x0^(1/2) x <= (u0')^2 x; check (u0')^2 >= x0^(1/2) (follows from u0'^4 >= x0)
    assert (u0p ** 4) >= x0

    # Bilateral shift for small_x (Lemma 9(3))
    assert 0 < d_sm < 1 and eta_sm > 0
    c_sm = d_sm + 4 * eta_sm
    assert c_sm > 1
    gam_sm = d_sm + 2 * eta_sm
    L_sm = max(c_sm / (c_sm - 1), d_sm / (1 - d_sm), (1 + d_sm) * (1 + c_sm) / (c_sm - d_sm))
    Ab_sm = 1 + (eta_sm ** 2) / gam_sm
    Bb_sm = L_sm / gam_sm
    assert Bb_sm >= Ab_sm, "small_x: bilateral shift requires B_b >= A_b for universal max"
    M_bilat_sm = ((Ab_sm + Bb_sm) ** 2) / (4 * Bb_sm)

    tc_sm = Fraction(3, 20) * (
        (Fraction(4, 27) + Fraction(3, 20) * x0) / (gamma ** 4)
        + Fraction(4, 3) * s3p * u0p / (gamma ** 3)
        + 3 * r0p / (gamma ** 2)
    )
    kc_sm = 1 + tc_sm
    C1 = Fraction(3125, 46656)
    C2 = (
        Fraction(3, 4)
        + Fraction(9, 320) * K
        + Fraction(3, 5) * gamma * K14
        + Fraction(9, 100) * gamma * K34 * r0p
        + Fraction(9, 20) * (gamma ** 2) * K12
        + Fraction(3, 10) * (gamma ** 3) * K34
        + kc_sm * (1 + 5 * u0p) / 2 * (u0p ** 2)
    )
    C3 = kc_sm * (P_K / 4) * M_bilat_sm
    P_sm = [5 - C1, 10 - C2, 10 - C3, Fraction(5), Fraction(1)]
    bern_sm = poly1_bernstein_exact(P_sm, Fraction(0), x0)
    min_bern_sm = min(bern_sm)
    assert min_bern_sm > 0, f"small_x Bernstein FAILED: min={min_bern_sm}"
    if "min_bern" in sm:
        assert min_bern_sm == parse_frac(sm["min_bern"]), "small_x min_bern mismatch!"

    # -------------------------------------------------------------------------
    # Step 1 (the paper): Upper cutoff x < x_max = 27/125
    # -------------------------------------------------------------------------
    sec2_xmax = cert["sec2_xmax"]
    x_max = parse_frac(sec2_xmax["x_max"])
    m_xmax, n_xmax, total_sec2_subivs = verify_sec2_certificate(
        C_star, sec2_xmax, Fraction(0), Fraction(0), [x_max], "sec2_xmax"
    )
    assert n_xmax > 0, f"sec2_xmax: n must be > 0, got {n_xmax}"
    assert m_xmax + n_xmax * x_max >= 1, f"sec2_xmax: m + n*x_max = {m_xmax + n_xmax * x_max} < 1"

    # -------------------------------------------------------------------------
    # Step 3 (the paper): 14-interval 3D Bernstein cover on [x0, x_max]
    # -------------------------------------------------------------------------
    intervals = cert["intervals"]
    assert isinstance(intervals, list) and len(intervals) >= 1

    D_poly_v = Poly3D.const(1) + 2 * V3 - V3 ** 2
    D2_poly_v = D_poly_v ** 2
    one_m_v = Poly3D.const(1) - V3
    one_p_z2 = Poly3D.const(1) + Z3 ** 2
    one_m_z2 = Poly3D.const(1) - Z3 ** 2

    cur_x = x0
    total_boxes_A = 0
    total_boxes_B = 0
    total_mode_C = 0
    total_mode_U = 0

    for iv_idx, iv in enumerate(intervals):
        xL = parse_frac(iv["x"][0])
        xR = parse_frac(iv["x"][1])
        assert xL == cur_x, f"Interval {iv_idx}: gap/overlap in x: expected {cur_x}, got {xL}"
        assert xL < xR, f"Interval {iv_idx}: degenerate x interval [{xL}, {xR}]"
        cur_x = xR

        dg = parse_frac(iv["dg"])
        tau = parse_frac(iv["tau"])
        qref = parse_frac(iv["qref"])
        tc = parse_frac(iv["tc"])
        u0 = parse_frac(iv["u0"])
        xi = parse_frac(iv["xi"])
        d5 = parse_frac(iv["d_bilat"])
        eta5 = parse_frac(iv["eta_bilat"])
        um = parse_frac(iv["um"])
        z_cut = parse_frac(iv["z_cut"])
        z_max = parse_frac(iv["z_max"])

        # Parameter inequalities (the paper)
        assert dg >= 0 and tau >= 0 and qref > 0 and tc > 0
        assert Fraction(0) <= u0 <= Fraction(1)
        assert um > 0 and (um ** 4) >= xR, f"Interval {iv_idx}: um^4 < xR"
        assert Fraction(0) < z_cut <= z_max < Fraction(1), f"Interval {iv_idx}: invalid z_cut/z_max"
        assert (z_cut ** 8) <= xL, f"Interval {iv_idx}: z_cut^8 > xL"
        assert (z_max ** 8) >= xR, f"Interval {iv_idx}: z_max^8 < xR"

        # Bilateral shift parameters (Lemma 9(3))
        assert 0 < d5 < 1 and eta5 > 0
        c5 = d5 + 4 * eta5
        assert c5 > 1
        gam5 = d5 + 2 * eta5
        L5 = max(c5 / (c5 - 1), d5 / (1 - d5), (1 + d5) * (1 + c5) / (c5 - d5))
        Ab = 1 + (eta5 ** 2) / gam5
        Bb = L5 / gam5
        kc = 1 + tc
        C_x3 = kc * (P_K / 4) * (Ab + Bb * (u0 ** 2))
        C_xe = kc * (P_K / 4) * (Ab - Bb + 2 * Bb * u0)
        C_xw = kc * (1 + 5 * um) / 2
        assert C_xe >= 0, f"Interval {iv_idx}: C_xe = {C_xe} < 0 (breaks Region B monotonicity)"

        # Build c_*(x) (the paper)
        if tau == 0:
            c_star_1d = [
                Fraction(0),
                (5 + xi) / K,
                (10 + 5 * dg) / K,
                (10 - C_x3) / K,
                Fraction(5) / K,
                Fraction(1) / K,
            ]
        else:
            # 1) Pure-V Section-2 certificate sec2_V0 -> V >= V0
            s2_v0 = iv["sec2_V0"]
            assert s2_v0 is not None, f"Interval {iv_idx}: tau > 0 requires sec2_V0"
            thV0 = parse_frac(s2_v0["thV"])
            V0 = parse_frac(s2_v0["V0"])
            assert thV0 > 0 and V0 >= 0
            m0, n0, cnt_v0 = verify_sec2_certificate(
                C_star, s2_v0, thV0, Fraction(0), [xL], f"iv[{iv_idx}].sec2_V0"
            )
            total_sec2_subivs += cnt_v0
            # Concave quadratic in x: check both endpoints xL, xR
            for x_end in (xL, xR):
                lhs_v0 = m0 + n0 * x_end - thV0 * (x_end ** 2) - 1
                assert lhs_v0 >= thV0 * V0, f"Interval {iv_idx}: V0 bound failed at x={x_end}: {lhs_v0} < {thV0 * V0}"

            # 2) Lemma 5(4): alpha_V, w_V, w_M3
            m1_R = 1 + xR
            assert 2 * tau - (tau ** 2) * m1_R > 0, f"Interval {iv_idx}: 2*tau - tau^2*(1+xR) <= 0"
            alpha_V = ((2 * tau - (tau ** 2) * m1_R) + Fraction(4, 3) * (tau ** 2) * V0 / m1_R) / (1 + (tau ** 2) * V0)
            assert alpha_V > 0, f"Interval {iv_idx}: alpha_V <= 0"
            w_V = 5 * dg + 5 * (qref ** 4) * alpha_V
            w_M3 = Fraction(5, 3) * (qref ** 4) * (tau ** 2)
            assert w_V > 0 and w_M3 > 0

            # 3) Coupled Section-2 certificate sec2_coupled at BOTH anchors xL, xR
            s2_cp = iv["sec2_coupled"]
            assert s2_cp is not None, f"Interval {iv_idx}: tau > 0 requires sec2_coupled"
            sc = parse_frac(s2_cp["sc"])
            assert sc > 0
            thV_c = sc * w_V
            thM3_c = sc * w_M3
            mc, nc, cnt_cp = verify_sec2_certificate(
                C_star, s2_cp, thV_c, thM3_c, [xL, xR], f"iv[{iv_idx}].sec2_coupled"
            )
            total_sec2_subivs += cnt_cp

            # c_*(x) = [qref^5 + 5 qref^4 (1 + x - qref) - 1 + (mc + nc*x - thV_c*x^2 - 1)/sc + 5*dg*x^2 + xi*x - C_x3*x^3] / K
            c0 = (qref ** 5 + 5 * (qref ** 4) * (1 - qref) - 1 + (mc - 1) / sc) / K
            c1 = (5 * (qref ** 4) + nc / sc + xi) / K
            c2 = (-thV_c / sc + 5 * dg) / K
            c3 = -C_x3 / K
            c_star_1d = [c0, c1, c2, c3]

        # Check c_*(x) >= 0 on [xL, xR] via 1D Bernstein
        bern_cstar = poly1_bernstein_exact(c_star_1d, xL, xR)
        for j, bc in enumerate(bern_cstar):
            assert bc >= 0, f"Interval {iv_idx}: c_*(x) negative Bernstein coeff {bc} at idx {j}"

        c_star_3d = Poly3D({(k, 0, 0): c for k, c in enumerate(c_star_1d) if c != 0})

        # Verify exact 2D coverage of Region A and Region B
        boxes_A = iv["boxes_A"]
        boxes_B = iv["boxes_B"]
        verify_2d_exact_grid_cover(boxes_A, Fraction(0), z_cut, Fraction(0), Fraction(1), f"iv[{iv_idx}].RegionA")
        verify_2d_exact_grid_cover(boxes_B, z_cut, z_max, Fraction(0), Fraction(1), f"iv[{iv_idx}].RegionB")

        L_regA = X3 - (Z3 ** 8)
        L_hi = xR - (z_cut ** 8)
        assert L_hi >= 0

        for region_name, box_list in (("A", boxes_A), ("B", boxes_B)):
            is_A = (region_name == "A")
            if is_A:
                P_num = (one_m_v ** 2) * L_regA
                E_num = V3 * one_m_v * L_regA
                M_num = one_m_v * L_regA
                x_minus_P_num = D_poly_v * X3 - P_num
                # Consistency check against the paper explicit form
                assert (x_minus_P_num - ((4 * V3 - 2 * (V3 ** 2)) * X3 + (one_m_v ** 2) * (Z3 ** 8))).terms == {}
            else:
                P_num = Poly3D()
                E_num = V3 * one_m_v * L_hi
                M_num = one_m_v * L_hi
                x_minus_P_num = D_poly_v * X3 - (one_m_v ** 2) * L_hi

            E_num_sq = E_num * E_num
            D_E_num = D_poly_v * E_num
            D_P_num = D_poly_v * P_num
            D_M_num = D_poly_v * M_num

            # Common part of H_base independent of c_lam and mode:
            H_common = (
                D2_poly_v * (c_star_3d - xi * (Z3 ** 4) - C_xw * X3 * (Z3 ** 8) - (Z3 ** 6) * (one_m_z2 ** 5))
                + C_xe * X3 * (Z3 ** 4) * D_poly_v * x_minus_P_num
                - D_E_num * (5 * (Z3 ** 4) * (one_m_z2 ** 3))
                - E_num_sq * (5 * (Z3 ** 2) * one_m_z2)
            )

            for b_idx, box in enumerate(box_list):
                za = parse_frac(box["z"][0])
                zb = parse_frac(box["z"][1])
                va = parse_frac(box["v"][0])
                vb = parse_frac(box["v"][1])
                c_lam = parse_frac(box["c_lam"])
                mode = box["mode"]
                param = parse_frac(box["param"])
                assert c_lam > 0, f"iv[{iv_idx}].{region_name}[{b_idx}]: c_lam must be > 0"

                # Condition (2.13) multiplied by D(v)^2
                cond1 = (
                    tc * (c_lam ** 4) * D2_poly_v
                    - D_E_num * ((Z3 ** 2) * (one_m_z2 ** 2) + 2 * c_lam * Z3 * one_m_z2 + 3 * (c_lam ** 2))
                    - E_num_sq
                )
                cond1.check_bernstein_nonneg_3d(
                    (xL, xR), (za, zb), (va, vb),
                    f"iv[{iv_idx}].{region_name}[{b_idx}].cond1",
                )

                # H_base = H_common - c_lam terms of eq. (2.14)
                H_base = (
                    H_common
                    - D_E_num * (
                        4 * c_lam * (Z3 ** 3) * (one_m_z2 ** 2)
                        + 3 * (c_lam ** 2) * (Z3 ** 2) * one_m_z2
                        + 2 * (c_lam ** 3) * Z3
                    )
                    - E_num_sq * (4 * c_lam * Z3)
                )

                if mode == "U_const":
                    sig0 = param
                    assert sig0 > 0, f"iv[{iv_idx}].{region_name}[{b_idx}]: sigma_0 must be > 0"
                    H_poly = (
                        H_base
                        + D2_poly_v * (
                            5 * dg * (Z3 ** 4)
                            + 10 * dg * (Z3 ** 6)
                            - 3 * sig0 * dg * (Z3 ** 2) * one_p_z2
                            - (dg ** 2) / (sig0 ** 3) * (Z3 ** 8) * (one_p_z2 ** 2)
                        )
                        + 5 * dg * (Z3 ** 2) * D_P_num
                    )
                    if is_A:
                        total_mode_U += 1
                elif mode == "U_lin":
                    tau0 = param
                    assert tau0 > 0, f"iv[{iv_idx}].{region_name}[{b_idx}]: tau_0 must be > 0"
                    H_poly = (
                        H_base
                        + D2_poly_v * (
                            5 * dg * (Z3 ** 4)
                            + 10 * dg * (Z3 ** 6)
                            - 3 * tau0 * dg * (Z3 ** 4) * one_p_z2
                            - (dg ** 2) / (tau0 ** 3) * (Z3 ** 2) * (one_p_z2 ** 2)
                        )
                        + 5 * dg * (Z3 ** 2) * D_P_num
                    )
                    if is_A:
                        total_mode_U += 1
                elif mode == "C":
                    eta0 = param
                    assert eta0 >= 0, f"iv[{iv_idx}].{region_name}[{b_idx}]: eta_0 must be >= 0"
                    # Clamp condition: delta*(1 + z^2) >= eta0^4 * z^2 for all z in [za, zb]
                    # Equivalent to endpoint z = zb because z^2/(1+z^2) is increasing on [0, inf)
                    assert dg * (1 + zb * zb) >= (eta0 ** 4) * (zb * zb), (
                        f"iv[{iv_idx}].{region_name}[{b_idx}]: Mode C clamp violated at zb={zb}: "
                        f"dg*(1+zb^2)={dg*(1+zb*zb)} < eta0^4*zb^2={(eta0**4)*zb*zb}"
                    )
                    phi_c_scaled = (
                        D2_poly_v * (
                            5 * (eta0 ** 4) * (Z3 ** 6) * (one_p_z2 ** 2)
                            - 4 * (eta0 ** 5) * (Z3 ** 6) * one_p_z2
                            - 5 * dg * (Z3 ** 8) * one_p_z2
                        )
                        + 5 * (eta0 ** 4) * (Z3 ** 4) * D_P_num
                        - 5 * (Z3 ** 2) * (dg * one_p_z2 - (eta0 ** 4) * (Z3 ** 2)) * D_M_num
                    )
                    H_poly = one_p_z2 * H_base + phi_c_scaled
                    if is_A:
                        total_mode_C += 1
                else:
                    raise ValueError(f"Unknown mode: {mode!r}")

                H_poly.check_bernstein_nonneg_3d(
                    (xL, xR), (za, zb), (va, vb),
                    f"iv[{iv_idx}].{region_name}[{b_idx}].H_poly({mode})",
                )

            if is_A:
                total_boxes_A += len(box_list)
            else:
                total_boxes_B += len(box_list)

    assert cur_x == x_max, f"Interval partition ended at {cur_x}, expected x_max={x_max}"

    return {
        "C_star": str(C_star),
        "x0": str(x0),
        "x_max": str(x_max),
        "small_x_min_bern": str(min_bern_sm),
        "sec2_xmax_val": str(m_xmax + n_xmax * x_max),
        "intervals": len(intervals),
        "boxes_A": total_boxes_A,
        "boxes_A_mode_C": total_mode_C,
        "boxes_A_mode_U": total_mode_U,
        "boxes_B": total_boxes_B,
        "sec2_subivs": total_sec2_subivs,
    }


# =============================================================================
# 6. Certificate hash
# =============================================================================

def verify_disk_anchors() -> int:
    """The certificate file is the one described in the paper (SHA-256 recorded there)."""
    sha = hashlib.sha256(CERT_PATH.read_bytes()).hexdigest()
    expected_sha = "e8451a3961d9d014cb6aea7ee7bb373e52707de94ea843c2978eab6addf2bdaf"
    assert sha == expected_sha, f"cert SHA-256 mismatch: {sha} != {expected_sha}"
    return 1


# =============================================================================
# 7. Surgical Lethal Mutation Suite (11 mutations — ALL must be killed!)
# =============================================================================

def verify_lethal_mutations(base_cert: dict) -> int:
    mutations = []

    # M1: Raise C_star to 10/1 (target 1/10)
    def m1(c):
        c["C_star"] = [10, 1]
    mutations.append(("M1_raise_C_star_to_10", m1, Fraction(10, 1)))

    # M2: Drop an interval from the 14-interval tiling
    def m2(c):
        del c["intervals"][6]
    mutations.append(("M2_drop_x_interval", m2, Fraction(39, 4)))

    # M3: Weaken sec2_xmax m so m + n*x_max < 1
    def m3(c):
        c["sec2_xmax"]["m"] = [-1, 1]
    mutations.append(("M3_sec2_xmax_below_1", m3, Fraction(39, 4)))

    # M4: Corrupt sec2_V0 V0 upward (violating endpoint concavity check)
    def m4(c):
        c["intervals"][5]["sec2_V0"]["V0"] = [1, 1]
    mutations.append(("M4_sec2_V0_too_large", m4, Fraction(39, 4)))

    # M5: Drop the x_R concavity anchor from sec2_coupled
    def m5(c):
        c["intervals"][5]["sec2_coupled"]["bernstein"] = c["intervals"][5]["sec2_coupled"]["bernstein"][:1]
    mutations.append(("M5_missing_sec2_coupled_anchor", m5, Fraction(39, 4)))

    # M6: Violate Mode C clamp condition delta*(1+z_b^2) >= eta0^4 * z_b^2
    def m6(c):
        for box in c["intervals"][5]["boxes_A"]:
            if box["mode"] == "C":
                box["param"] = [10, 1]
                break
    mutations.append(("M6_mode_C_clamp_violation", m6, Fraction(39, 4)))

    # M7: Drop a Region-A box (create 2D cover gap)
    def m7(c):
        del c["intervals"][5]["boxes_A"][10]
    mutations.append(("M7_region_A_2D_gap", m7, Fraction(39, 4)))

    # M8: Lower c_lam on a tight box (break Condition 1)
    def m8(c):
        c["intervals"][5]["boxes_A"][0]["c_lam"] = [1, 10]
    mutations.append(("M8_cond1_violation", m8, Fraction(39, 4)))

    # M9: Increase tc on bottleneck interval 5 (break H_poly 3D Bernstein)
    def m9(c):
        num, den = c["intervals"][5]["tc"]
        c["intervals"][5]["tc"] = [num + 25, den]
    mutations.append(("M9_bottleneck_H_poly_fail", m9, Fraction(39, 4)))

    # M10: Corrupt Region B box parameter (break Region B)
    def m10(c):
        c["intervals"][13]["boxes_B"][0]["c_lam"] = [1, 100]
    mutations.append(("M10_region_B_fail", m10, Fraction(39, 4)))

    killed = 0
    for name, fn, exp_C in mutations:
        mut = copy.deepcopy(base_cert)
        fn(mut)
        try:
            verify_certificate_cleanroom(mut, expected_C_star=exp_C)
        except (AssertionError, ValueError) as exc:
            killed += 1
        else:
            raise RuntimeError(f"MUTATION SURVIVED: {name}!")

    # M11: Float injection in strict JSON parser
    try:
        load_strict_json('{"C_star": [9.75, 1]}')
    except ValueError:
        killed += 1
    else:
        raise RuntimeError("MUTATION SURVIVED: M11_float_injection!")

    assert killed == len(mutations) + 1
    return killed


# =============================================================================
# Main entry point
# =============================================================================

def main():
    t0 = time.perf_counter()

    # 1. Exact algebraic identities
    t_alg0 = time.perf_counter()
    verify_algebraic_identities()
    test_exact_combinatorial_reduction()
    raw_cert = CERT_PATH.read_text(encoding="utf-8")
    cert = load_strict_json(raw_cert)
    test_complex_fourier_and_operator_lemmas(cert)
    t_alg = time.perf_counter() - t_alg0

    # 2. Full clean-room exact certificate check
    t_cert0 = time.perf_counter()
    stats = verify_certificate_cleanroom(cert, expected_C_star=Fraction(39, 4))
    t_cert = time.perf_counter() - t_cert0

    # 3. Disk anchors
    anchors = verify_disk_anchors()

    # 4. Lethal mutations
    t_mut0 = time.perf_counter()
    killed = verify_lethal_mutations(cert)
    t_mut = time.perf_counter() - t_mut0

    t_tot = time.perf_counter() - t0
    print(
        f"DENSITY_CLEANROOM_PASS | C*={stats['C_star']} (density 4/39) | "
        f"x in [0, {stats['x0']}] U [{stats['x0']}, {stats['x_max']}] ({stats['intervals']} intervals) | "
        f"boxes A={stats['boxes_A']} (C={stats['boxes_A_mode_C']}, U={stats['boxes_A_mode_U']}) B={stats['boxes_B']} | "
        f"sec2_subivs={stats['sec2_subivs']} | small_x_min_bern={stats['small_x_min_bern']} | "
        f"sec2_xmax={stats['sec2_xmax_val']} | cert_sha256=ok | mutants={killed}/11 killed | "
        f"time={t_tot:.2f}s (alg+spec={t_alg:.2f}s, cert={t_cert:.2f}s, mut={t_mut:.2f}s)"
    )


if __name__ == "__main__":
    main()
