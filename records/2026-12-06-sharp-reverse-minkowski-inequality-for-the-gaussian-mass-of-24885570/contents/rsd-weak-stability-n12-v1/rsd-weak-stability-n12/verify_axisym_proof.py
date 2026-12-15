#!/usr/bin/env python3
"""
Standalone, zero-dependency, pure-exact-rational verifier for the 2D axisymmetric
computer-assisted proof of the sharp Regev--Stephens-Davidowitz Gaussian-mass
inequality Theta_L(t) <= Theta_{Z^n}(t) for stable and weakly stable lattices.

Uses ONLY Python standard library (`fractions.Fraction`, `math.isqrt`, `json`, `pathlib`).
Zero floating-point arithmetic is used in any mathematical assertion.
"""
import json
import math
import re
import sys
import time
from fractions import Fraction
from pathlib import Path


# ==============================================================================
# 1. PURE-EXACT RATIONAL BOUNDS FOR pi, exp(-x), sqrt(x), Theta_Z(t), Blichfeldt
# ==============================================================================
def atan_inv_bounds(m: int, terms: int):
    """Exact alternating-series enclosure for arctan(1/m), m >= 2."""
    assert m >= 2 and terms >= 1
    s = Fraction(0)
    m_pow = Fraction(m)
    m2 = m * m
    for k in range(2 * terms):
        s += Fraction(1 if k % 2 == 0 else -1, (2 * k + 1) * m_pow)
        m_pow *= m2
    lo = s
    hi = s + Fraction(1, (4 * terms + 1) * m_pow)
    assert lo < hi
    return lo, hi


def prove_pi_bounds():
    """Machin's formula pi/4 = 4*arctan(1/5) - arctan(1/239) in exact Q."""
    a5_lo, a5_hi = atan_inv_bounds(5, terms=12)
    a239_lo, a239_hi = atan_inv_bounds(239, terms=6)
    pi_lo = 4 * (4 * a5_lo - a239_hi)
    pi_hi = 4 * (4 * a5_hi - a239_lo)
    D = 10**12
    # Outward truncation (pure integer floor / ceil)
    p_lo = Fraction((pi_lo.numerator * D) // pi_lo.denominator, D)
    p_hi = Fraction((pi_hi.numerator * D + pi_hi.denominator - 1) // pi_hi.denominator, D)
    assert p_lo <= pi_lo < pi_hi <= p_hi
    assert p_lo > Fraction(31415926535, 10**10) and p_hi < Fraction(31415926536, 10**10)
    return p_lo, p_hi


def trunc_outward(lo: Fraction, hi: Fraction, keep_bits: int = 56):
    """Safely truncate [lo, hi] outward using pure integer arithmetic (zero floats)."""
    assert Fraction(0) < lo <= hi
    if lo.denominator.bit_length() <= 64 and hi.denominator.bit_length() <= 64:
        return lo, hi
    # Pick power of 2 denominator so lo retains at least keep_bits significant bits!
    # lo >= 2^(num_bits - den_bits - 1)
    scale_bits = max(keep_bits, lo.denominator.bit_length() - lo.numerator.bit_length() + keep_bits)
    S = 1 << scale_bits
    new_lo = Fraction((lo.numerator * S) // lo.denominator, S)
    new_hi = Fraction((hi.numerator * S + hi.denominator - 1) // hi.denominator, S)
    assert Fraction(0) < new_lo <= lo <= hi <= new_hi
    return new_lo, new_hi


def exp_neg_bounds(x: Fraction):
    """Proved exact rational enclosure 0 < lo < exp(-x) < hi for rational x >= 0."""
    assert x >= 0
    if x == 0:
        return Fraction(1), Fraction(1)
    k = 0
    r = x
    while r > Fraction(1, 2):
        r /= 2
        k += 1
    # Alternating Taylor series on [0, 1/2]: 16 terms (last term j=15 negative -> lower bound)
    s = Fraction(0)
    num = Fraction(1)
    den = 1
    for j in range(16):
        if j > 0:
            num *= r
            den *= j
        s += (num / den) if (j % 2 == 0) else -(num / den)
    lo = s
    hi = s + (num * r) / (den * 16)
    assert Fraction(0) < lo < hi
    for _ in range(k):
        lo = lo * lo
        hi = hi * hi
        lo, hi = trunc_outward(lo, hi, keep_bits=60)
    assert Fraction(0) < lo < hi
    return lo, hi


def sqrt_bounds(x: Fraction):
    """Pure integer-isqrt exact rational enclosure lo <= sqrt(x) <= hi."""
    assert x > 0
    # Scale x = p/q -> sqrt(x) = sqrt(p * q * S^2) / (q * S)
    S = 10**12
    N = x.numerator * x.denominator * S * S
    r = math.isqrt(N)
    den = x.denominator * S
    lo = Fraction(r, den)
    hi = Fraction(r + 1, den)
    assert lo > 0 and lo * lo <= x <= hi * hi
    return lo, hi


def rpow_neg_half_bounds(t: Fraction, n: int):
    """Exact rational enclosure for t^{-n/2}."""
    assert t > 0
    if n % 2 == 0:
        v = (Fraction(1) / t) ** (n // 2)
        return v, v
    sl, sh = sqrt_bounds(t)
    lo = (Fraction(1) / sh) ** n
    hi = (Fraction(1) / sl) ** n
    assert Fraction(0) < lo <= hi
    return lo, hi


def theta_Z_bounds(t: Fraction, pi_lo: Fraction, pi_hi: Fraction):
    """Proved exact rational enclosure for Theta_Z(t) = sum_{k in Z} exp(-pi*t*k^2)."""
    assert t > 0
    if t >= 1:
        e1_lo = exp_neg_bounds(pi_hi * t)[0]
        e1_hi = exp_neg_bounds(pi_lo * t)[1]
        e4_lo = exp_neg_bounds(4 * pi_hi * t)[0]
        e4_hi = exp_neg_bounds(4 * pi_lo * t)[1]
        e5_hi = exp_neg_bounds(5 * pi_lo * t)[1]
        assert e5_hi < 1
        # Since k^2 >= 4 + 5*(k-2) for all k >= 2 (as (k-2)(k-3) >= 0):
        lo = 1 + 2 * e1_lo + 2 * e4_lo
        hi = 1 + 2 * e1_hi + (2 * e4_hi) / (1 - e5_hi)
        assert lo < hi
        return lo, hi
    inv_lo, inv_hi = theta_Z_bounds(Fraction(1) / t, pi_lo, pi_hi)
    sl, sh = sqrt_bounds(t)
    lo = inv_lo / sh
    hi = inv_hi / sl
    assert lo < hi
    return lo, hi


def verify_blichfeldt_bound(n: int, G_n: Fraction, pi_lo: Fraction, pi_hi: Fraction):
    """Assert G_n > (2/pi) * Gamma(n/2 + 2)^{2/n} exactly over Q."""
    assert G_n > 1
    if n % 2 == 0:
        m = n // 2
        fac = 1
        for k in range(2, m + 2):
            fac *= k  # (m+1)!
        assert (pi_lo * G_n / 2) ** m > fac, f"Blichfeldt check failed for even n={n}"
    else:
        m = (n - 1) // 2
        odd_fac = 1
        for k in range(1, 2 * m + 4, 2):
            odd_fac *= k  # (2m+3)!!
        rhs_sq = pi_hi * (Fraction(odd_fac, 2 ** (m + 2)) ** 2)
        assert (pi_lo * G_n / 2) ** n > rhs_sq, f"Blichfeldt check failed for odd n={n}"


# ==============================================================================
# 2. EXACT RATIONAL POLYNOMIAL & SELF-DESCRIBING ATOM EVALUATOR
# ==============================================================================
class ExactPolyVerifier:
    def __init__(self, deg: int):
        assert deg in (3, 5)
        self.deg = deg
        self.monos = [(j, k) for d in range(deg + 1) for j in range(d, -1, -1) for k in [d - j]]
        self.midx = {m: i for i, m in enumerate(self.monos)}
        self.M = len(self.monos)
        self.pairs = [(j, k) for j in range(deg + 1) for k in range(deg + 1 - j)]
        self.idx_u1 = [self.midx[(k, 0)] for k in range(deg + 1)]
        self.idx_v2 = [self.midx[(0, k)] for k in range(deg + 1)]
        self.mul_triples = [
            (i, l, self.midx[(j1 + j2, k1 + k2)])
            for i, (j1, k1) in enumerate(self.monos)
            for l, (j2, k2) in enumerate(self.monos)
            if j1 + j2 + k1 + k2 <= deg
        ]
        self.mul1_triples = [(i, j, i + j) for i in range(deg + 1) for j in range(deg + 1 - i)]
        self.comb = [[0] * (deg + 1) for _ in range(deg + 1)]
        for i in range(deg + 1):
            self.comb[i][0] = 1
            for j in range(1, i + 1):
                self.comb[i][j] = self.comb[i - 1][j - 1] + self.comb[i - 1][j]

    def mul2(self, p, q):
        out = [Fraction(0)] * self.M
        for i, l, o in self.mul_triples:
            if p[i] != 0 and q[l] != 0:
                out[o] += p[i] * q[l]
        return out

    def mul1(self, p, q):
        out = [Fraction(0)] * (self.deg + 1)
        for i, j, o in self.mul1_triples:
            if p[i] != 0 and q[j] != 0:
                out[o] += p[i] * q[j]
        return out

    def make2(self, d):
        p = [Fraction(0)] * self.M
        for k, v in d.items():
            p[self.midx[k]] = Fraction(v)
        return p

    def lag_mono(self, k: int, alpha: Fraction):
        """Exact closed-form coefficients of L_k^{(alpha)}(2u) / L_k^{(alpha)}(0)."""
        c = [Fraction(0)] * (k + 1)
        val = Fraction(1)
        c[0] = val
        for m in range(1, k + 1):
            val = val * Fraction(-2 * (k - (m - 1)), m) / (alpha + m)
            c[m] = val
        return c

    def build_dim_basis(self, n: int):
        L1 = [self.lag_mono(j, Fraction(-1, 2)) for j in range(self.deg + 1)]
        L2 = [self.lag_mono(k, Fraction(n - 3, 2)) for k in range(self.deg + 1)]
        MP = [[Fraction(0)] * self.M for _ in range(self.M)]
        MQ = [[Fraction(0)] * self.M for _ in range(self.M)]
        for idx, (j, k) in enumerate(self.pairs):
            sgn = Fraction(1 if (j + k) % 2 == 0 else -1)
            for a in range(j + 1):
                for b in range(k + 1):
                    MP[self.midx[(a, b)]][idx] += L1[j][a] * L2[k][b]
                    MQ[self.midx[(a, b)]][idx] += sgn * L1[j][a] * L2[k][b]
        u_cut = Fraction(n + 2, 2)
        tH = self.make2({
            (2, 0): Fraction((n - 1) ** 2, n * n),
            (1, 1): Fraction(-2 * (n - 1), n * n),
            (0, 2): Fraction(1, n * n),
            (1, 0): Fraction(-((n - 1) ** 2), n * n),
            (0, 1): Fraction(-1, n * n),
        })
        tI = self.make2({(1, 0): Fraction(n - 1, n), (0, 1): Fraction(-1, n)})
        tD = self.make2({
            (2, 0): Fraction(1, n * n),
            (1, 1): Fraction(2, n * n),
            (0, 2): Fraction(1, n * n),
            (1, 0): -u_cut / (n * n),
            (0, 1): -u_cut / (n * n),
        })
        one = self.make2({(0, 0): 1})
        return MP, MQ, tH, tI, tD, one

    def eval_atom_2d(self, spec, gs):
        """Evaluate a self-describing manifestly nonnegative 2D atom on {g1,g2,g3 >= 0}."""
        kind = spec[0]
        one = self.make2({(0, 0): 1})
        if kind == "M":
            e = spec[1]
            assert len(e) == 3 and all(isinstance(x, int) and x >= 0 for x in e)
            assert sum(e) <= self.deg, f"2D monomial degree exceeds {self.deg}"
            p = one
            for gi, cnt in enumerate(e):
                for _ in range(cnt):
                    p = self.mul2(p, gs[gi])
            return p
        elif kind == "SL":
            e, lc = spec[1], [Fraction(x) for x in spec[2]]
            assert len(e) == 3 and all(isinstance(x, int) and x >= 0 for x in e)
            assert sum(e) + 2 <= self.deg, f"2D SL degree exceeds {self.deg}"
            assert len(lc) == 4
            L = [lc[0] * one[i] + lc[1] * gs[0][i] + lc[2] * gs[1][i] + lc[3] * gs[2][i] for i in range(self.M)]
            p = self.mul2(L, L)
            for gi, cnt in enumerate(e):
                for _ in range(cnt):
                    p = self.mul2(p, gs[gi])
            return p
        elif kind == "SQ":
            e, qc = spec[1], [Fraction(x) for x in spec[2]]
            assert len(e) == 3 and all(isinstance(x, int) and x >= 0 for x in e)
            assert sum(e) + 4 <= self.deg, f"2D SQ degree exceeds {self.deg}"
            assert len(qc) == 6
            g11 = self.mul2(gs[0], gs[0])
            g12 = self.mul2(gs[0], gs[1])
            g22 = self.mul2(gs[1], gs[1])
            Q = [
                qc[0] * one[i] + qc[1] * gs[0][i] + qc[2] * gs[1][i]
                + qc[3] * g11[i] + qc[4] * g12[i] + qc[5] * g22[i]
                for i in range(self.M)
            ]
            p = self.mul2(Q, Q)
            for gi, cnt in enumerate(e):
                for _ in range(cnt):
                    p = self.mul2(p, gs[gi])
            return p
        else:
            raise AssertionError(f"Unknown 2D atom kind: {kind}")

    def eval_atom_1d(self, spec, x0: Fraction):
        """Evaluate a self-describing manifestly nonnegative 1D atom on [x0, inf)."""
        kind = spec[0]
        d = self.deg
        one = [Fraction(1)] + [Fraction(0)] * d
        s = [-x0, Fraction(1)] + [Fraction(0)] * (d - 1)
        spow = [one]
        for _ in range(d):
            spow.append(self.mul1(spow[-1], s))
        if kind == "M":
            e = spec[1]
            assert isinstance(e, int) and 0 <= e <= d
            return spow[e]
        elif kind == "SL":
            e, lc = spec[1], [Fraction(x) for x in spec[2]]
            assert isinstance(e, int) and 0 <= e and e + 2 <= d and len(lc) == 2
            L = [lc[0] * one[i] + lc[1] * s[i] for i in range(d + 1)]
            return self.mul1(spow[e], self.mul1(L, L))
        elif kind == "SQ":
            e, qc = spec[1], [Fraction(x) for x in spec[2]]
            assert isinstance(e, int) and 0 <= e and e + 4 <= d and len(qc) == 3
            Q = [qc[0] * one[i] + qc[1] * s[i] + qc[2] * spow[2][i] for i in range(d + 1)]
            return self.mul1(spow[e], self.mul1(Q, Q))
        else:
            raise AssertionError(f"Unknown 1D atom kind: {kind}")

    def bernstein_min_1d(self, poly_1d, lo: Fraction, hi: Fraction):
        """Exact rational lower bound on poly_1d over [lo, hi] via Bernstein coefficients."""
        assert lo <= hi
        d = self.deg
        span = hi - lo
        # Shift poly_1d(lo + tau*span) into power basis in tau
        sh = [Fraction(0)] * (d + 1)
        for m in range(d + 1):
            cm = poly_1d[m]
            if cm == 0:
                continue
            xp = Fraction(1)
            for r in range(m, -1, -1):
                sh[r] += cm * self.comb[m][r] * xp
                xp *= lo
        a = [sh[k] * (span ** k) for k in range(d + 1)]
        bs = [
            sum(Fraction(self.comb[j][k], self.comb[d][k]) * a[k] for k in range(j + 1))
            for j in range(d + 1)
        ]
        return min(bs)


# ==============================================================================
# 3. FULL EXACT TREE VERIFIER
# ==============================================================================
VERIFIERS = {3: ExactPolyVerifier(3), 5: ExactPolyVerifier(5)}


def verify_certificate_data(data: dict, my_pi_lo: Fraction, my_pi_hi: Fraction):
    n = int(data["n"])
    assert n >= 5
    # Certificate stores its own rational outer enclosure [pi_lo, pi_hi] for pi;
    # assert that our independently proved Machin enclosure lies strictly inside it!
    pi_lo = Fraction(data["pi_lo"])
    pi_hi = Fraction(data["pi_hi"])
    assert pi_lo <= my_pi_lo < my_pi_hi <= pi_hi, f"Invalid pi enclosure in cert: [{pi_lo}, {pi_hi}] vs [{my_pi_lo}, {my_pi_hi}]"
    t_max = Fraction(data["t_max"])
    G_n = Fraction(data["G_n"])
    u_cut = Fraction(n + 2, 2)

    # Assert outer domain bounds cover all non-trivial (t, a^2, b^2)
    assert pi_lo * t_max > u_cut, f"t_max too small for n={n}"
    verify_blichfeldt_bound(n, G_n, pi_lo, pi_hi)

    basis_cache = {d: VERIFIERS[d].build_dim_basis(n) for d in (3, 5)}
    stats = {"RSD_triv": 0, "Deg1_RegI": 0, "d3_P": 0, "d3_D": 0, "d5_P": 0, "d5_D": 0}
    min_obj = None

    def check_node(node, t1: Fraction, t2: Fraction, a1: Fraction, a2: Fraction, b1: Fraction, b2: Fraction):
        nonlocal min_obj
        assert Fraction(1) <= t1 < t2 and Fraction(1) <= a1 < a2 and Fraction(1) <= b1 < b2

        if "split" in node:
            axis = node["split"]
            mid = Fraction(node["mid"])
            if axis == "t":
                assert t1 < mid < t2, f"Bad t split: {t1} < {mid} < {t2}"
                check_node(node["left"], t1, mid, a1, a2, b1, b2)
                check_node(node["right"], mid, t2, a1, a2, b1, b2)
            elif axis == "a":
                assert a1 < mid < a2, f"Bad a split: {a1} < {mid} < {a2}"
                check_node(node["left"], t1, t2, a1, mid, b1, b2)
                check_node(node["right"], t1, t2, mid, a2, b1, b2)
            elif axis == "b":
                assert b1 < mid < b2, f"Bad b split: {b1} < {mid} < {b2}"
                check_node(node["left"], t1, t2, a1, a2, b1, mid)
                check_node(node["right"], t1, t2, a1, a2, mid, b2)
            else:
                raise AssertionError(f"Unknown split axis: {axis}")
            return

        kind = node["type"]
        if kind == "RSD_triv":
            side = node["side"]
            if side == "P":
                assert pi_lo * t1 * a1 >= u_cut, f"RSD_triv P failed: {pi_lo*t1*a1} < {u_cut}"
            elif side == "D":
                assert pi_lo * b1 / t2 >= u_cut, f"RSD_triv D failed: {pi_lo*b1/t2} < {u_cut}"
            else:
                raise AssertionError(f"Unknown RSD_triv side: {side}")
            stats["RSD_triv"] += 1
            return

        if kind == "Deg1_RegI":
            U_lo = pi_lo * t1 * a1
            V_lo = pi_lo * b1 / t2
            thZ_t2_lo, _ = theta_Z_bounds(t2, pi_lo, pi_hi)
            thZ_inv_t1_lo, _ = theta_Z_bounds(Fraction(1) / t1, pi_lo, pi_hi)
            assert thZ_t2_lo >= 1 and thZ_inv_t1_lo >= 1, "Deg1_RegI theta_Z lower bound < 1"
            lhs = 2 * U_lo * (1 - Fraction(1) / (thZ_t2_lo ** n)) + 2 * V_lo * (1 - Fraction(1) / (thZ_inv_t1_lo ** n))
            assert lhs > n, f"Deg1_RegI failed: lhs={lhs} <= {n}"
            stats["Deg1_RegI"] += 1
            return

        assert kind == "SOS", f"Unknown leaf type: {kind}"
        deg = int(node["deg"])
        side = node["side"]
        assert deg in (3, 5) and side in ("P", "D")
        ver = VERIFIERS[deg]
        MP, MQ, tH, tI, tD, one = basis_cache[deg]

        # On side == "D", transform (L, t) -> (L*, 1/t) which maps [t1,t2]x[a1,a2]x[b1,b2] to [1/t2,1/t1]x[b1,b2]x[a1,a2]
        if side == "P":
            tt1, tt2, aa1, aa2, bb1, bb2 = t1, t2, a1, a2, b1, b2
        else:
            tt1, tt2, aa1, aa2, bb1, bb2 = Fraction(1) / t2, Fraction(1) / t1, b1, b2, a1, a2

        U_lo = pi_lo * tt1 * aa1
        U_hi = pi_hi * tt2 * aa2
        V_lo = pi_lo * bb1 / tt2
        U2_lo = pi_lo * tt1 / aa2
        V1_lo = (pi_lo * pi_lo) / U_hi

        c_Q = [Fraction(x) for x in node["c"]]
        assert len(c_Q) == ver.M
        lH, mI, lD, lT, lInd = [Fraction(x) for x in node["lams"]]
        assert lH >= 0 and lD >= 0 and lT >= 0 and lInd >= 0, "Negative cone multiplier!"

        # Reconstruct exact polynomials P, Q, FP, FAx, FM0
        P_Q = [sum(MP[i][j] * c_Q[j] for j in range(ver.M)) for i in range(ver.M)]
        Q_Q = [sum(MQ[i][j] * c_Q[j] for j in range(ver.M)) for i in range(ver.M)]
        FP_Q = [lH * tH[i] + mI * tI[i] + lD * tD[i] - lT * one[i] - P_Q[i] for i in range(ver.M)]
        FAx_Q = [FP_Q[i] for i in ver.idx_u1]
        FM0_Q = [Q_Q[i] + (lInd if idx == 0 else 0) for idx, i in enumerate(ver.idx_v2)]

        # 1. Verify exact 2D Primal off-axis identity on {u1 >= 0, u2 >= U2_lo, u1+u2 >= U_lo}
        gs_P = [
            ver.make2({(1, 0): 1}),
            ver.make2({(0, 0): -U2_lo, (0, 1): 1}),
            ver.make2({(0, 0): -U_lo, (1, 0): 1, (0, 1): 1}),
        ]
        sum_P = [Fraction(0)] * ver.M
        for spec, w_str in node["atoms_P"]:
            w = Fraction(w_str)
            assert w > 0, "Non-positive atom weight in atoms_P!"
            pol = ver.eval_atom_2d(spec, gs_P)
            for i in range(ver.M):
                sum_P[i] += w * pol[i]
        assert sum_P == FP_Q, "Exact 2D Primal polynomial identity FAILED!"

        # 2. Verify exact 2D Dual m>=1 identity on {v1 >= V1_lo, v2 >= 0, v1+v2 >= V_lo}
        gs_Q = [
            ver.make2({(0, 0): -V1_lo, (1, 0): 1}),
            ver.make2({(0, 1): 1}),
            ver.make2({(0, 0): -V_lo, (1, 0): 1, (0, 1): 1}),
        ]
        sum_Q = [Fraction(0)] * ver.M
        for spec, w_str in node["atoms_Q"]:
            w = Fraction(w_str)
            assert w > 0, "Non-positive atom weight in atoms_Q!"
            pol = ver.eval_atom_2d(spec, gs_Q)
            for i in range(ver.M):
                sum_Q[i] += w * pol[i]
        assert sum_Q == Q_Q, "Exact 2D Dual polynomial identity FAILED!"

        # 3. Verify exact 1D Primal higher-axis identity on u1 >= 4*U_lo
        sum_Ax = [Fraction(0)] * (deg + 1)
        for spec, w_str in node["atoms_Ax"]:
            w = Fraction(w_str)
            assert w > 0, "Non-positive atom weight in atoms_Ax!"
            pol = ver.eval_atom_1d(spec, 4 * U_lo)
            for i in range(deg + 1):
                sum_Ax[i] += w * pol[i]
        assert sum_Ax == FAx_Q, "Exact 1D Primal higher-axis polynomial identity FAILED!"

        # 4. Verify exact 1D Dual m=0 identity on v2 >= V_lo
        sum_M0 = [Fraction(0)] * (deg + 1)
        for spec, w_str in node["atoms_M0"]:
            w = Fraction(w_str)
            assert w > 0, "Non-positive atom weight in atoms_M0!"
            pol = ver.eval_atom_1d(spec, V_lo)
            for i in range(deg + 1):
                sum_M0[i] += w * pol[i]
        assert sum_M0 == FM0_Q, "Exact 1D Dual m=0 polynomial identity FAILED!"

        # 5. Verify strict positivity of the exact rational box objective lower bound!
        p0_Q = sum(c_Q)
        q0_Q = sum((c_Q[idx] if (j + k) % 2 == 0 else -c_Q[idx]) for idx, (j, k) in enumerate(ver.pairs))
        s_lo_Q, _ = rpow_neg_half_bounds(tt2, n)
        _, s_hi_Q = rpow_neg_half_bounds(tt1, n)
        term1_Q = (s_lo_Q * q0_Q if q0_Q >= 0 else s_hi_Q * q0_Q) - p0_Q

        r_min_Q = ver.bernstein_min_1d(FAx_Q, U_lo, U_hi)
        eU_hi_lo = exp_neg_bounds(U_hi)[0]
        eU_lo_hi = exp_neg_bounds(U_lo)[1]
        term2_Q = 2 * (eU_hi_lo * r_min_Q if r_min_Q >= 0 else eU_lo_hi * r_min_Q)

        thZ_tt2_lo, _ = theta_Z_bounds(tt2, pi_lo, pi_hi)
        term3_Q = lT * (thZ_tt2_lo ** n - 1)

        _, thZ_inv_tt2_hi = theta_Z_bounds(Fraction(1) / tt2, pi_lo, pi_hi)
        _, thZ_tt1_hi = theta_Z_bounds(tt1, pi_lo, pi_hi)
        sl_tt1, _ = sqrt_bounds(tt1)
        ub_ind_Q = min(
            s_hi_Q * (thZ_inv_tt2_hi ** (n - 1) - 1),
            (thZ_tt1_hi ** (n - 1)) / sl_tt1 - s_lo_Q,
        )
        term4_Q = -lInd * ub_ind_Q

        obj_Q = term1_Q + term2_Q + term3_Q + term4_Q
        assert obj_Q > 0, f"Box objective NOT strictly positive: obj_Q={obj_Q}"
        if min_obj is None or obj_Q < min_obj:
            min_obj = obj_Q
        stats[f"d{deg}_{side}"] += 1

    check_node(data["tree"], Fraction(1), t_max, Fraction(1), G_n, Fraction(1), G_n)
    return n, stats, min_obj


EXPECTED_TOTAL_LEAVES = 406


def check_cert_set(seen_n, total_leaves=None):
    assert len(seen_n) == len(set(seen_n)), f"duplicate dimensions in certificate set: {sorted(seen_n)}"
    assert sorted(seen_n) == list(range(5, 13)), f"certificate set must be exactly n=5..12, got {sorted(seen_n)}"
    if total_leaves is not None:
        assert total_leaves == EXPECTED_TOTAL_LEAVES, f"leaf total {total_leaves} != {EXPECTED_TOTAL_LEAVES}"


def run_certset_mutation_test(cert_dir: Path) -> int:
    """Set-level mutation: a certificate set with one file removed must be rejected."""
    files = sorted(cert_dir.glob("cert_n*.json"))
    seen = [int(json.loads(f.read_text())["n"]) for f in files[:-1]]
    try:
        check_cert_set(seen)
    except AssertionError:
        return 1
    raise RuntimeError("Mutation (dropped certificate file) was NOT rejected!")


def run_mutation_tests(cert_path: Path, pi_lo: Fraction, pi_hi: Fraction):
    """Adversarial mutation tests: every corrupted certificate MUST fail with AssertionError."""
    import copy
    base = json.loads(cert_path.read_text())

    def find_first_sos(node):
        if "split" in node:
            return find_first_sos(node["left"]) or find_first_sos(node["right"])
        return node if node["type"] == "SOS" else None

    tests = []
    # 1. Corrupt a polynomial coefficient c[0]
    m1 = copy.deepcopy(base)
    leaf = find_first_sos(m1["tree"])
    leaf["c"][0] = str(Fraction(leaf["c"][0]) + Fraction(1, 1000))
    tests.append(("corrupted c[0]", m1))

    # 2. Negate an atom weight
    m2 = copy.deepcopy(base)
    leaf = find_first_sos(m2["tree"])
    leaf["atoms_P"][0][1] = str(-Fraction(leaf["atoms_P"][0][1]))
    tests.append(("negative atom weight", m2))

    # 3. Corrupt Blichfeldt bound G_n downward
    m3 = copy.deepcopy(base)
    m3["G_n"] = "1/1"
    tests.append(("invalid G_n=1", m3))

    # 4. Corrupt t_max downward
    m4 = copy.deepcopy(base)
    m4["t_max"] = "1/1"
    tests.append(("invalid t_max=1", m4))

    # 5. Flip a multiplier lH negative
    m5 = copy.deepcopy(base)
    leaf = find_first_sos(m5["tree"])
    leaf["lams"][0] = "-1/100"
    tests.append(("negative multiplier lH", m5))

    for name, mutated in tests:
        failed = False
        try:
            verify_certificate_data(mutated, pi_lo, pi_hi)
        except AssertionError:
            failed = True
        assert failed, f"Mutation test '{name}' was NOT caught!"
    return len(tests)


def format_sci_floor(x: Fraction, dec_places: int = 3) -> str:
    """Exact pure-integer downward-truncated scientific notation guaranteeing printed <= x."""
    assert x > 0
    e = 0
    y = x
    while y >= 10:
        y /= 10
        e += 1
    while y < 1:
        y *= 10
        e -= 1
    scale = 10 ** dec_places
    m = (y.numerator * scale) // y.denominator
    val = Fraction(m, scale) * (Fraction(10) ** e if e >= 0 else Fraction(1, 10 ** (-e)))
    assert val <= x, f"Floor formatting error: {val} > {x}"
    return f"{m // scale}.{m % scale:0{dec_places}d}e{e:+03d}"


def main():
    t0 = time.time()
    pi_lo, pi_hi = prove_pi_bounds()
    # Print strictly truncated decimal bounds (never rounded inward!)
    lo_10 = (pi_lo.numerator * 10**10) // pi_lo.denominator
    hi_10 = (pi_hi.numerator * 10**10 + pi_hi.denominator - 1) // pi_hi.denominator
    print(f"Proved {lo_10 / 10**10:.10f} < pi < {hi_10 / 10**10:.10f} (exact Q Machin series)")

    here = Path(__file__).resolve().parent
    cert_dir = here / "certs"
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    if args:
        cert_files = [Path(a) for a in args]
    else:
        cert_files = sorted(cert_dir.glob("cert_n*.json"))
    assert cert_files, f"No certificate files found in {cert_dir}"

    # Completeness of the certificate set (default run only): exactly n = 5..12,
    # one file per n, file name matching the stored n.
    seen_n = []
    total_leaves = 0
    for cf in cert_files:
        ts = time.time()
        data = json.loads(cf.read_text())
        m = re.fullmatch(r"cert_n(\d+)\.json", cf.name)
        assert m is not None and int(m.group(1)) == int(data["n"]), \
            f"file name {cf.name} does not match stored n={data['n']}"
        n, stats, min_obj = verify_certificate_data(data, pi_lo, pi_hi)
        seen_n.append(n)
        tot = sum(stats.values())
        total_leaves += tot
        mo_str = format_sci_floor(min_obj, 3) if min_obj is not None else "n/a"
        print(f"  n={n:2d}: VERIFIED EXACT OVER Q | leaves={tot:4d} | min_obj>={mo_str} | {stats} | {time.time()-ts:.2f}s")

    assert len(seen_n) == len(set(seen_n)), f"duplicate dimensions in certificate set: {sorted(seen_n)}"
    if not args:
        check_cert_set(seen_n, total_leaves)

    if "--test-mutations" in sys.argv:
        n_mut = run_mutation_tests(cert_files[0], pi_lo, pi_hi)
        n_mut += run_certset_mutation_test(cert_dir)
        print(f"Mutation tests: {n_mut}/{n_mut} corrupted certificates rejected by AssertionError.")

    print(f"ALL {len(cert_files)} DIMENSIONS ({total_leaves} total leaves) VERIFIED IN {time.time()-t0:.2f}s.")


if __name__ == "__main__":
    main()
