#!/usr/bin/env python3
"""
Exact verifier (program 1) for the density theorem (Theorem 1 of the paper, ceiling 39/4).

Properties:
  - Pure Python 3 standard library ONLY (zero numpy, zero scipy, zero sympy, zero floats
    in any proof check or assertion!).
  - Refuses `python3 -O` (exits with code 2 if `__debug__` is False).
  - Zero shared code with `generate_cert.py`.
  - Verifies:
      1. Exact symbolic/algebraic identities & direct finite-abelian-group Cayley checks
         (Z_5 and Z_2^3: exact combinatorial Mobius-ladder 10-tuple count L vs
         tr(T^5), four-step fold, rectangle positivity S = T + D/3 >= 0, Section-2 trace
         expansion, Tilted Zero-Mode orthogonality <u_tau, v_h> = 0 in exact Q on Z_2^3,
         unconditional monotonicity lemma, Momentum-Block-Diagonal 8-term identity,
         exact (v, D(v)) rational identities for P, E, M_R, 3 D(v) - 20 v(1-v) > 0,
         quintic AM-GM polynomials, bilateral-shift identity, and exact Z_2^3 Fourier
         check of Symmetrized |R_h|^2 <= (x - u_h^4 + P_h)*P_h/2 and 2E_h^2+4E_h P_h <= r_h P_h).
      2. Full exact-integer / exact-Fraction verification of `cert_green12_4of39.json`:
         - Part 1: Small-x regime (0, 11/100] unified block-diagonal proof + 1D Bernstein.
         - Part 2: Section-2 upper cutoff x_max = 27/125 + seamless 1D Bernstein tiling + tail.
         - Part 3: Complete seamless tiling of [11/100, 27/125], every Section-2 V0 & coupled
           Bernstein tree (both x_L and x_R anchors), 1D Bernstein cs(x) >= 0, exact rational
           sweep-line 2D coverage proof of [0, z_cut] x [0, 1] and [z_cut, z_max] x [0, 1],
           and exact 3D integer tensor-product Bernstein positivity of Condition 1 and H_poly
           on every leaf box.
      3. SHA-256 of the certificate file.
      4. 11 targeted mutation tests (each asserting its exact expected failure message).
"""
import copy
import hashlib
import json
import math
import os
import sys
import time
from fractions import Fraction

if not __debug__:
    sys.stderr.write("ERROR: Verification requires assertions. Disable Python optimization (-O).\n")
    sys.exit(2)

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_FILE = os.path.join(HERE, "cert_green12_4of39.json")


def _forbid_float(s: str):
    raise ValueError(f"Floating-point literal forbidden in exact certificate: {s!r}")


def load_exact_json(path: str):
    with open(path, "r", encoding="utf-8") as f:
        return json.load(f, parse_float=_forbid_float)


def Q(pair) -> Fraction:
    if not (isinstance(pair, list) and len(pair) == 2
            and type(pair[0]) is int and type(pair[1]) is int and pair[1] > 0):
        raise ValueError(f"Invalid exact rational pair: {pair!r}")
    return Fraction(pair[0], pair[1])


# =============================================================================
# INDEPENDENT POLYNOMIAL RING IN Q[x, z, v] & DE CASTELJAU / BINOMIAL BERNSTEIN
# =============================================================================

class Poly3:
    """Exact multivariate polynomial over Q in 3 indeterminates (x, z, v)."""
    __slots__ = ("terms",)

    def __init__(self, terms=None):
        self.terms = {}
        if terms:
            for k, c in terms.items():
                cf = Fraction(c)
                if cf != 0:
                    self.terms[k] = cf

    @staticmethod
    def const(c):
        return Poly3({(0, 0, 0): Fraction(c)})

    @staticmethod
    def var(idx):
        k = [0, 0, 0]
        k[idx] = 1
        return Poly3({tuple(k): Fraction(1)})

    def __add__(self, other):
        out = dict(self.terms)
        for k, c in other.terms.items():
            nc = out.get(k, Fraction(0)) + c
            if nc == 0:
                out.pop(k, None)
            else:
                out[k] = nc
        return Poly3(out)

    def __sub__(self, other):
        out = dict(self.terms)
        for k, c in other.terms.items():
            nc = out.get(k, Fraction(0)) - c
            if nc == 0:
                out.pop(k, None)
            else:
                out[k] = nc
        return Poly3(out)

    def __neg__(self):
        return Poly3({k: -c for k, c in self.terms.items()})

    def scale(self, s):
        sf = Fraction(s)
        if sf == 0:
            return Poly3()
        return Poly3({k: c * sf for k, c in self.terms.items()})

    def __mul__(self, other):
        out = {}
        for (ax, az, av), ca in self.terms.items():
            for (bx, bz, bv), cb in other.terms.items():
                k = (ax + bx, az + bz, av + bv)
                out[k] = out.get(k, Fraction(0)) + ca * cb
        return Poly3(out)

    def pow(self, e: int):
        res = Poly3.const(1)
        base = self
        n = e
        while n > 0:
            if n & 1:
                res = res * base
            base = base * base
            n >>= 1
        return res


def bern1d_coeffs(coeffs, lo: Fraction, hi: Fraction):
    """Independent exact 1D power -> Bernstein on [lo, hi] via Taylor shift + binomial."""
    assert hi > lo, "Degenerate 1D interval"
    d = len(coeffs) - 1
    w = hi - lo
    # Expand P(lo + w*t) via Horner/binomial into t^j:
    shifted = [Fraction(0)] * (d + 1)
    for k in range(d + 1):
        ck = coeffs[k]
        if ck == 0:
            continue
        p_lo = Fraction(1)
        p_w = Fraction(1)
        # Precompute powers
        lo_pows = [Fraction(1)] * (k + 1)
        w_pows = [Fraction(1)] * (k + 1)
        for j in range(1, k + 1):
            lo_pows[j] = lo_pows[j - 1] * lo
            w_pows[j] = w_pows[j - 1] * w
        for j in range(k + 1):
            shifted[j] += ck * math.comb(k, j) * lo_pows[k - j] * w_pows[j]
    # Bernstein b_i = sum_{j=0}^i shifted[j] * C(i, j) / C(d, j):
    out = []
    for i in range(d + 1):
        acc = Fraction(0)
        for j in range(i + 1):
            acc += shifted[j] * Fraction(math.comb(i, j), math.comb(d, j))
        out.append(acc)
    return out


def taylor_shift_1d(coeffs, h0: Fraction):
    d = len(coeffs) - 1
    out = [Fraction(0)] * (d + 1)
    for k in range(d + 1):
        ck = coeffs[k]
        if ck == 0:
            continue
        for j in range(k + 1):
            out[j] += ck * math.comb(k, j) * (h0 ** (k - j))
    return out


_CACHE_1D = {}

def power_to_bern_int_matrix(deg: int, lo: Fraction, hi: Fraction):
    """Exact integer matrix M and positive integer D such that B = (1/D) * M @ c."""
    key = (deg, lo, hi)
    if key in _CACHE_1D:
        return _CACHE_1D[key]
    assert hi > lo
    w = hi - lo
    # Build columns by transforming basis monomial t^k:
    cols = []
    for k in range(deg + 1):
        mono = [Fraction(0)] * (deg + 1)
        mono[k] = Fraction(1)
        cols.append(bern1d_coeffs(mono, lo, hi))
    # Transpose to row-major M[i][k]:
    den = 1
    for k in range(deg + 1):
        for i in range(deg + 1):
            den = math.lcm(den, cols[k][i].denominator)
    Mi = [[int(cols[k][i] * den) for k in range(deg + 1)] for i in range(deg + 1)]
    _CACHE_1D[key] = (Mi, den)
    return Mi, den


def assert_poly3_bern_nonneg(poly: Poly3, xL: Fraction, xR: Fraction,
                             za: Fraction, zb: Fraction, va: Fraction, vb: Fraction,
                             label: str):
    """Verify EVERY 3D tensor-product Bernstein coefficient of poly on [xL,xR]x[za,zb]x[va,vb] >= 0."""
    if not poly.terms:
        return
    dx = max(k[0] for k in poly.terms)
    dz = max(k[1] for k in poly.terms)
    dv = max(k[2] for k in poly.terms)
    den_p = 1
    for c in poly.terms.values():
        den_p = math.lcm(den_p, c.denominator)
    grid = [[[0] * (dv + 1) for _ in range(dz + 1)] for _ in range(dx + 1)]
    for (ix, iz, iv), c in poly.terms.items():
        grid[ix][iz][iv] = int(c * den_p)
    Mx, _ = power_to_bern_int_matrix(dx, xL, xR)
    Mz, _ = power_to_bern_int_matrix(dz, za, zb)
    Mv, _ = power_to_bern_int_matrix(dv, va, vb)

    # Contract v -> z -> x (all exact Python arbitrary-precision ints, denominators strictly > 0):
    g1 = [[[sum(Mv[jv][iv] * grid[ix][iz][iv] for iv in range(dv + 1))
            for jv in range(dv + 1)] for iz in range(dz + 1)] for ix in range(dx + 1)]
    g2 = [[[sum(Mz[jz][iz] * g1[ix][iz][jv] for iz in range(dz + 1))
            for jv in range(dv + 1)] for jz in range(dz + 1)] for ix in range(dx + 1)]
    for jx in range(dx + 1):
        row_x = Mx[jx]
        for jz in range(dz + 1):
            for jv in range(dv + 1):
                val = sum(row_x[ix] * g2[ix][jz][jv] for ix in range(dx + 1))
                if val < 0:
                    raise AssertionError(f"{label}: negative Bernstein coeff {val} at ({jx},{jz},{jv})")


def verify_2d_cover_sweepline(boxes, z_lo: Fraction, z_hi: Fraction, v_lo: Fraction, v_hi: Fraction, label: str):
    """Exact rational sweep-line proof that [z_lo, z_hi] x [v_lo, v_hi] subseteq union(boxes)."""
    assert z_hi > z_lo and v_hi > v_lo
    rects = []
    z_events = {z_lo, z_hi}
    for b in boxes:
        za, zb = Q(b["z"][0]), Q(b["z"][1])
        va, vb = Q(b["v"][0]), Q(b["v"][1])
        if not (z_lo <= za < zb <= z_hi and v_lo <= va < vb <= v_hi):
            raise AssertionError(f"{label}: 2D box cover invalid or out-of-domain box")
        rects.append((za, zb, va, vb))
        z_events.add(za)
        z_events.add(zb)
    zs = sorted(z_events)
    assert zs[0] == z_lo and zs[-1] == z_hi
    for i in range(len(zs) - 1):
        zl, zr = zs[i], zs[i + 1]
        active = [(va, vb) for (za, zb, va, vb) in rects if za <= zl and zb >= zr]
        if not active:
            raise AssertionError(f"{label}: 2D box cover incomplete on z-strip [{zl}, {zr}]")
        active.sort()
        covered = v_lo
        for va, vb in active:
            if va > covered:
                raise AssertionError(f"{label}: 2D box cover incomplete gap at v in [{covered}, {va}] on z=[{zl},{zr}]")
            if vb > covered:
                covered = vb
        if covered < v_hi:
            raise AssertionError(f"{label}: 2D box cover incomplete at top v in [{covered}, {v_hi}] on z=[{zl},{zr}]")


# =============================================================================
# PART A: EXACT ALGEBRAIC IDENTITIES & COMBINATORIAL CAYLEY VERIFICATIONS (Q)
# =============================================================================

def verify_algebraic_and_cayley_identities():
    """Verify every lemma's algebraic identities and finite-group realizations in exact Q."""
    # 1. Exact rational polynomial identities in (x, z, v):
    Px, Pz, Pv = Poly3.var(0), Poly3.var(1), Poly3.var(2)
    P1 = Poly3.const(1)
    Dv = P1 + Pv.scale(2) - Pv * Pv
    L = Px - Pz.pow(8)
    Pnum = (P1 - Pv).pow(2) * L
    Enum = (Pv * (P1 - Pv)) * L
    MRnum = (P1 - Pv) * L

    # (a) 2 E^2 + 4 E P + P^2 == (x - s^4) P  (cleared by D(v)^2):
    lhs_a = (Enum * Enum).scale(2) + (Enum * Pnum).scale(4) + (Pnum * Pnum)
    rhs_a = L * Pnum * Dv
    assert (lhs_a - rhs_a).terms == {}, "Identity 2E^2+4EP+P^2 = LP FAILED"

    # (b) (x - s^4 + P)*P / 2 == M_R^2  (cleared by 2 D(v)^2):
    lhs_b = (L * Dv + Pnum) * Pnum
    rhs_b = (MRnum * MRnum).scale(2)
    assert (lhs_b - rhs_b).terms == {}, "Identity (L+P)P/2 = M_R^2 FAILED"
    # And P + E == M_R:
    assert ((Pnum + Enum) - MRnum).terms == {}, "Identity P + E = M_R FAILED"

    # (c) 3 D(v) - 20 v(1-v) == 17(v - 7/17)^2 + 2/17 > 0:
    lhs_c = Dv.scale(3) - (Pv * (P1 - Pv)).scale(20)
    rhs_c = (Pv - Poly3.const(Fraction(7, 17))).pow(2).scale(17) + Poly3.const(Fraction(2, 17))
    assert (lhs_c - rhs_c).terms == {}, "Identity 3D(v)-20v(1-v) FAILED"

    # (d) Exact quintic AM-GM identities (in u = Px):
    u = Px
    assert (u.pow(5).scale(3) + Poly3.const(2) - u.pow(3).scale(5) - (u - P1).pow(2) * (u.pow(3).scale(3) + u.pow(2).scale(6) + u.scale(4) + Poly3.const(2))).terms == {}
    assert (u.pow(5).scale(2) + Poly3.const(3) - u.pow(2).scale(5) - (u - P1).pow(2) * (u.pow(3).scale(2) + u.pow(2).scale(4) + u.scale(6) + Poly3.const(3))).terms == {}
    assert (u.pow(5) + Poly3.const(4) - u.scale(5) - (u - P1).pow(2) * (u.pow(3) + u.pow(2).scale(2) + u.scale(3) + Poly3.const(4))).terms == {}

    # (e) Bilateral shift scalar identity: (l - k)(k q^2 - l p^2) == k*l*(q - p)^2 - (l*p - k*q)^2
    # Test symbolically with p=Px, q=Pz, k=Pv, l=Poly3.const(7/3):
    for l_val in [Fraction(7, 3), Fraction(11, 4), Fraction(5, 2)]:
        pl = Poly3.const(l_val)
        lhs_e = (pl - Pv) * (Pv * Pz * Pz - pl * Px * Px)
        rhs_e = Pv * pl * (Pz - Px).pow(2) - (pl * Px - Pv * Pz).pow(2)
        assert (lhs_e - rhs_e).terms == {}, "Bilateral scalar identity FAILED"

    # (f) Unconditional Monotonicity Lemma for Tilted Zero Mode:
    # Let t = Px, m1 = Pz, V = Pv, V0 = Poly3.const(v0):
    # [(2t - t^2 m1) + (4/3) t^2 V / m1]*(1 + t^2 V0) - [(2t - t^2 m1) + (4/3) t^2 V0 / m1]*(1 + t^2 V)
    #   == t^2 * (V - V0) * (1/(3 m1) + m1*(t - 1/m1)^2)   (multiply by 3*m1 to clear denom!)
    for v0 in [Fraction(0), Fraction(1, 100), Fraction(1, 10)]:
        V0p = Poly3.const(v0)
        t, m1, V = Px, Pz, Pv
        c0 = t.scale(2) - t * t * m1
        lhs_f = (c0.scale(3) * m1 + (t * t * V).scale(4)) * (P1 + t * t * V0p) \
              - (c0.scale(3) * m1 + (t * t * V0p).scale(4)) * (P1 + t * t * V)
        rhs_f = t * t * (V - V0p) * (P1 + (t * m1 - P1).pow(2).scale(3))
        assert (lhs_f - rhs_f).terms == {}, "Unconditional monotonicity identity FAILED"

    # (g) Exact Momentum-Block-Diagonal 8-Term Trace Identity on explicit 5x5 rational PSD block matrix!
    a_val = Fraction(7, 13)
    b_vec = [Fraction(2, 5), Fraction(-1, 3), Fraction(3, 7), Fraction(1, 11)]
    # Construct PSD 4x4 Q = B^T B:
    B4 = [
        [Fraction(1, 2), Fraction(1, 3), Fraction(0), Fraction(1, 5)],
        [Fraction(0), Fraction(2, 3), Fraction(-1, 4), Fraction(1, 2)],
        [Fraction(1, 4), Fraction(0), Fraction(3, 5), Fraction(-1, 3)],
        [Fraction(-1, 5), Fraction(1, 2), Fraction(1, 3), Fraction(2, 5)],
    ]
    Q4 = [[sum(B4[r][i] * B4[r][j] for r in range(4)) for j in range(4)] for i in range(4)]
    M5 = [[Fraction(0)] * 5 for _ in range(5)]
    M5[0][0] = a_val
    for i in range(4):
        M5[0][i + 1] = b_vec[i]
        M5[i + 1][0] = b_vec[i]
        for j in range(4):
            M5[i + 1][j + 1] = Q4[i][j]

    def mmul(A, B):
        n = len(A)
        return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    def mpow(A, e):
        n = len(A)
        res = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        base = A
        while e > 0:
            if e & 1:
                res = mmul(res, base)
            base = mmul(base, base)
            e >>= 1
        return res

    def mtr(A):
        return sum(A[i][i] for i in range(len(A)))

    def quad(v, A):
        return sum(v[i] * A[i][j] * v[j] for i in range(len(v)) for j in range(len(v)))

    tr_M5 = mtr(mpow(M5, 5))
    tr_Q5 = mtr(mpow(Q4, 5))
    d2 = sum(x * x for x in b_vec)
    Q4_2 = mmul(Q4, Q4)
    Q4_3 = mmul(Q4_2, Q4)
    rhs_8 = (a_val**5 + tr_Q5 + 5 * (a_val**3) * d2 + 5 * a_val * (d2**2)
             + 5 * (a_val**2 + d2) * quad(b_vec, Q4)
             + 5 * a_val * quad(b_vec, Q4_2)
             + 5 * quad(b_vec, Q4_3))
    assert tr_M5 == rhs_8, f"8-term block trace identity FAILED: {tr_M5} != {rhs_8}"

    # (h) Exact Combinatorial & Operator Checks on Finite Abelian Groups Z_5 and Z_2^3 (100% pure Fraction!):
    # Check 1: Z_5 with A = {0, 1, 2} (m=3, N=5): compare exact 10-tuple Mobius-ladder count L with tr(T^5)!
    N = 5
    A = {0, 1, 2}
    m_sz = len(A)
    f_vals = [Fraction(N, m_sz) if x in A else Fraction(0) for x in range(N)]
    # Direct combinatorial count L of (x, y) in G^5 x G^5 with x_i + y_{(i+d)%5} in A for i in 0..4, d in {0,1,2}:
    # Factor via transfer over pairs (y_i, y_{i+1}) -> exact integer count!
    # For fixed y in G^5, choices for x_i are |{x in G: x+y_i in A, x+y_{i+1} in A, x+y_{i+2} in A}|!
    L_direct = 0
    for y0 in range(N):
        for y1 in range(N):
            for y2 in range(N):
                c0 = sum(1 for x in range(N) if (x + y0) % N in A and (x + y1) % N in A and (x + y2) % N in A)
                if c0 == 0: continue
                for y3 in range(N):
                    c1 = sum(1 for x in range(N) if (x + y1) % N in A and (x + y2) % N in A and (x + y3) % N in A)
                    if c1 == 0: continue
                    for y4 in range(N):
                        c2 = sum(1 for x in range(N) if (x + y2) % N in A and (x + y3) % N in A and (x + y4) % N in A)
                        c3 = sum(1 for x in range(N) if (x + y3) % N in A and (x + y4) % N in A and (x + y0) % N in A)
                        c4 = sum(1 for x in range(N) if (x + y4) % N in A and (x + y0) % N in A and (x + y1) % N in A)
                        L_direct += c0 * c1 * c2 * c3 * c4
    # Build exact operator T_op on G x G in Fraction:
    idx_list = [(a, b) for a in range(N) for b in range(N)]
    nn = N * N
    pi = [f_vals[(a + b) % N] / (N * N) for (a, b) in idx_list]
    T_op = [[f_vals[(a + d) % N] * f_vals[(c + b) % N] * pi[j]
             for j, (c, d) in enumerate(idx_list)] for (a, b) in idx_list]
    T2 = mmul(T_op, T_op)
    T3 = mmul(T2, T_op)
    T4 = mmul(T3, T_op)
    T5 = mmul(T4, T_op)
    t_op = mtr(T5)
    t_comb = Fraction((N**5) * L_direct, m_sz**15)
    assert t_op == t_comb, f"Z_5 Mobius count mismatch: {t_op} != {t_comb}"
    assert t_op >= 1
    # Check 4-step fold tr(T^4) <= tr(D T^3) and exact Section-2 trace identity tr(J* S J):
    h_vec = [sum(T_op[i][j] for j in range(nn)) for i in range(nn)]
    D_mat = [[h_vec[i] if i == j else Fraction(0) for j in range(nn)] for i in range(nn)]
    tr_T4 = mtr(T4)
    tr_DT3 = sum(h_vec[i] * T3[i][i] for i in range(nn))
    assert tr_T4 <= tr_DT3, "Four-step fold failed on Z_5"
    # Verify exact Section-2 trace expansion on Z_5 with r = 1/30:
    r_val = Fraction(1, 30)
    # In L^2(pi), T_op = T_K diag(pi), D = diag(h); T^* = T in L^2(pi), so J = T^2 - D T / 6 + r T,
    # J^* = T^2 - T D / 6 + r T, S = T + D/3!
    J_op = [[T2[i][j] - h_vec[i] * T_op[i][j] / 6 + r_val * T_op[i][j] for j in range(nn)] for i in range(nn)]
    Js_op = [[T2[i][j] - T_op[i][j] * h_vec[j] / 6 + r_val * T_op[i][j] for j in range(nn)] for i in range(nn)]
    S_op = [[T_op[i][j] + (h_vec[i] / 3 if i == j else Fraction(0)) for j in range(nn)] for i in range(nn)]
    tr_JSJ = mtr(mmul(mmul(Js_op, S_op), J_op))
    # Formula from Section 2:
    # t + tr(D T D T^2)/36 - tr(D^2 T^3)/9 + 2 r tr(T^4) + (r/3) tr(D T^3) + r^2 tr(T^3) + tr(D(D-6r)^2 T^2)/108
    tr_DTDT2 = mtr(mmul(mmul(D_mat, T_op), mmul(D_mat, T2)))
    tr_D2T3 = sum((h_vec[i]**2) * T3[i][i] for i in range(nn))
    tr_T3 = mtr(T3)
    tr_D_shift_T2 = sum(h_vec[i] * ((h_vec[i] - 6 * r_val)**2) * T2[i][i] for i in range(nn))
    rhs_JSJ = (t_op + tr_DTDT2 / 36 - tr_D2T3 / 9 + 2 * r_val * tr_T4
               + (r_val / 3) * tr_DT3 + (r_val**2) * tr_T3 + tr_D_shift_T2 / 108)
    assert tr_JSJ == rhs_JSJ, f"Section-2 trace identity FAILED on Z_5: {tr_JSJ} != {rhs_JSJ}"

    # Check 2: Exact rational Fourier & Tilted Zero-Mode Orthogonality on Z_2^3 (all characters in {+1, -1} subset Q!):
    # Weight f on Z_2^3 (8 elements, mean 1):
    f8 = [Fraction(3, 2), Fraction(1, 2), Fraction(2), Fraction(0),
          Fraction(5, 4), Fraction(3, 4), Fraction(1), Fraction(1)]
    assert sum(f8) == 8
    def chi2(h, x):
        return -1 if bin(h & x).count("1") % 2 else 1
    # Exact Fourier transform F_h = (1/8) sum_s f(s) chi_h(s) in Q!
    F8 = [sum(f8[s] * chi2(h, s) for s in range(8)) / 8 for h in range(8)]
    assert F8[0] == 1
    u8 = [Fraction(0)] + [abs(F8[h]) for h in range(1, 8)]
    al8 = [1] + [1 if F8[h] >= 0 else -1 for h in range(1, 8)]
    x8 = sum(u**4 for u in u8)
    # Build T_op on Z_2^3 x Z_2^3 (64 states) in exact Fraction:
    pi8 = [f8[a ^ b] / 64 for a in range(8) for b in range(8)]
    h8 = [sum(f8[a ^ d] * f8[c ^ b] * pi8[c * 8 + d] for c in range(8) for d in range(8))
          for a in range(8) for b in range(8)]
    m1_8 = sum(pi8[i] * h8[i] for i in range(64))
    assert m1_8 == 1 + x8, "m1 != 1 + x on Z_2^3"
    V_8 = sum(pi8[i] * ((h8[i] - m1_8)**2) for i in range(64))
    M3_8 = sum(pi8[i] * h8[i] * ((h8[i] - m1_8)**2) for i in range(64))
    # Verify EXACT <u_tau, v_h> = 0 in Q (unnormalized numerator = 0) for EVERY h in 1..7 and tau = 3/5!
    tau_8 = Fraction(3, 5)
    g8 = [1 + tau_8 * (h8[i] - m1_8) for i in range(64)]
    for h in range(1, 8):
        ip = sum(pi8[a * 8 + b] * g8[a * 8 + b] * (al8[h] * chi2(h, a) + chi2(h, b))
                 for a in range(8) for b in range(8))
        assert ip == 0, f"Tilted Zero-Mode orthogonality FAILED on Z_2^3 at h={h}: {ip}"
    # Verify exact Rayleigh lower bound <g, T g> / <g, g> >= m1 + [(2t - t^2 m1)V + (4/3)t^2 V^2/m1 - (1/3)t^2 M3]/(1 + t^2 V):
    gTg = sum(pi8[a * 8 + b] * pi8[c * 8 + d] * f8[a ^ d] * f8[c ^ b] * g8[a * 8 + b] * g8[c * 8 + d]
              for a in range(8) for b in range(8) for c in range(8) for d in range(8))
    gg = sum(pi8[i] * g8[i] * g8[i] for i in range(64))
    assert gg == 1 + (tau_8**2) * V_8
    q_exact = gTg / gg
    q_lb = m1_8 + ((2 * tau_8 - (tau_8**2) * m1_8) * V_8 + Fraction(4, 3) * (tau_8**2) * (V_8**2) / m1_8
                   - Fraction(1, 3) * (tau_8**2) * M3_8) / (1 + (tau_8**2) * V_8)
    assert q_exact >= q_lb, f"Tilted Rayleigh LB FAILED on Z_2^3: {q_exact} < {q_lb}"
    # Verify Symmetrized |R_h|^2 <= (x - u_h^4 + P_h)*P_h/2 and 2 E_h^2 + 4 E_h P_h <= r_h P_h on Z_2^3!
    for h in range(1, 8):
        Ph = sum((u8[i]**2) * (u8[h ^ i]**2) for i in range(8))
        rh = x8 - (u8[h]**4) - Ph
        assert rh >= 0
        Rh = sum((u8[i]**2) * al8[h] * (F8[i] if i else 0) * (F8[h ^ i] if (h ^ i) else 0) for i in range(8))
        assert (Rh * Rh) * 2 <= (x8 - (u8[h]**4) + Ph) * Ph, f"Symmetrized R_h FAILED at h={h}"
        # Cross-block E_h = d_h^2 / u_h <= D_h = (1/2) sum_{i^j=h} u_i u_j (u_i - u_j)^2:
        Dh = sum(u8[i] * u8[h ^ i] * ((u8[i] - u8[h ^ i])**2) for i in range(8)) / 2
        assert 2 * (Dh**2) + 4 * Dh * Ph <= rh * Ph, f"Cross-block quadratic FAILED at h={h}"


# =============================================================================
# PART B: FULL EXACT CERTIFICATE VERIFICATION (ZERO FLOATS!)
# =============================================================================

def verify_sec2_bernstein(C_star: Fraction, a: Fraction, b: Fraction, r: Fraction,
                          thV: Fraction, thM3: Fraction, m: Fraction, n: Fraction,
                          xL: Fraction, xR: Fraction, bern_list, label: str):
    if b < 0 or r < 0 or thV < 0 or thM3 < 0:
        raise AssertionError(f"{label}: Section-2 Bernstein FAILED (negative b/r/thV/thM3)")
    expected_anchors = [xL, xR] if (thM3 > 0 and xL != xR) else [xL]
    if len(bern_list) != len(expected_anchors):
        raise AssertionError(f"{label}: Section-2 Bernstein FAILED (anchor count mismatch)")
    C2 = C_star * C_star
    for entry, xa_exp in zip(bern_list, expected_anchors):
        xa = Q(entry["x_anchor"])
        if xa != xa_exp:
            raise AssertionError(f"{label}: Section-2 Bernstein FAILED (anchor {xa} != {xa_exp})")
        m1 = 1 + xa
        B = [
            n + thV - m,
            -(Fraction(32, 9) * b * a * a + Fraction(4, 3) * b * b + n + 2 * thV) - thM3 * m1 * m1,
            Fraction(64, 9) * a * b + Fraction(8, 3) * b * r + thV - C2 * r * r / 3 + 2 * thM3 * m1,
            -Fraction(4, 3) * b + C2 * r / 9 - thM3,
            -C2 / 108,
            Fraction(0),
            Fraction(0),
        ]
        R0, R1, R2 = -r * r, -Fraction(7, 3) * r, Fraction(1, 12)
        P_lo = list(B)
        P_lo[4] += R0; P_lo[5] += R1; P_lo[6] += R2
        P_hi = list(B)
        P_hi[2] += C2 * R0; P_hi[3] += C2 * R1; P_hi[4] += C2 * R2
        for tag, poly in (("lo", P_lo), ("hi", P_hi)):
            sub = entry[tag]
            h_split = Q(sub["h_split"])
            if h_split <= 0:
                raise AssertionError(f"{label}: Section-2 Bernstein FAILED (h_split <= 0)")
            tail = taylor_shift_1d(poly, h_split)
            if min(tail) < 0:
                raise AssertionError(f"{label}/{tag}: Section-2 Bernstein FAILED (tail negative)")
            ivs = sub["intervals"]
            if not ivs:
                raise AssertionError(f"{label}/{tag}: Section-2 Bernstein FAILED (empty intervals)")
            cur = Fraction(0)
            for iv in ivs:
                lo, hi = Q(iv[0]), Q(iv[1])
                if lo != cur or hi <= lo:
                    raise AssertionError(f"{label}/{tag}: Section-2 Bernstein FAILED (tiling gap at {cur} vs {lo})")
                bc = bern1d_coeffs(poly, lo, hi)
                if min(bc) < 0:
                    raise AssertionError(f"{label}/{tag}: Section-2 Bernstein FAILED on [{lo},{hi}]")
                cur = hi
            if cur != h_split:
                raise AssertionError(f"{label}/{tag}: Section-2 Bernstein FAILED (did not reach h_split)")


def verify_certificate(cert: dict, expected_C_star: Fraction = Fraction(39, 4)):
    C_star = Q(cert["C_star"])
    if C_star != expected_C_star:
        raise AssertionError(f"C_star mismatch: got {C_star}, expected {expected_C_star}")
    K = C_star - 1
    polyK = 10 + 10 * K + 5 * K * K + K * K * K

    # --- PART 1: Small-x regime ---
    sm = cert["small_x"]
    x0 = Q(sm["x0"])
    gamma = Q(sm["gamma"])
    K14, K12, K34 = Q(sm["K14"]), Q(sm["K12"]), Q(sm["K34"])
    x0_14, x0_12, inv_s3 = Q(sm["x0_14"]), Q(sm["x0_12"]), Q(sm["inv_sqrt3"])
    d_sm, eta_sm = Q(sm["d_bilat"]), Q(sm["eta_bilat"])
    if not (x0 > 0 and gamma > 0 and K14 > 0 and K12 > 0 and K34 > 0 and x0_14 > 0 and x0_12 > 0 and inv_s3 > 0):
        raise AssertionError("small_x Bernstein FAILED (non-positive parameter)")
    if not (K14**4 >= K and K12**2 >= K and K34**4 >= K**3 and x0_14**4 >= x0 and x0_12**2 >= x0 and 3 * inv_s3**2 >= 1):
        raise AssertionError("small_x Bernstein FAILED (rational power upper bound invalid)")
    c_sm, gam_sm = d_sm + 4 * eta_sm, d_sm + 2 * eta_sm
    if not (0 < d_sm < 1 and eta_sm > 0 and c_sm > 1):
        raise AssertionError("small_x Bernstein FAILED (bilateral params invalid)")
    L_sm = max(c_sm / (c_sm - 1), d_sm / (1 - d_sm), (1 + d_sm) * (1 + c_sm) / (c_sm - d_sm))
    Ab_sm, Bb_sm = 1 + eta_sm**2 / gam_sm, L_sm / gam_sm
    if Bb_sm < Ab_sm:
        raise AssertionError("small_x Bernstein FAILED (expected Bb >= Ab for max_quad formula)")
    max_quad = (Ab_sm + Bb_sm)**2 / (4 * Bb_sm)
    tc_sm = Fraction(3, 20) * (
        (Fraction(4, 27) + Fraction(3, 20) * x0) / (gamma**4)
        + Fraction(4, 3) * inv_s3 * x0_14 / (gamma**3)
        + 3 * x0_12 / (gamma**2)
    )
    kc_sm = 1 + tc_sm
    C1 = Fraction(3125, 46656)
    C2 = (Fraction(3, 4) + Fraction(9, 320) * K
          + Fraction(3, 5) * gamma * K14
          + Fraction(9, 100) * gamma * K34 * x0_12
          + Fraction(9, 20) * (gamma**2) * K12
          + Fraction(3, 10) * (gamma**3) * K34
          + kc_sm * ((1 + 5 * x0_14) / 2) * (x0_14**2))
    C3 = kc_sm * (polyK / 4) * max_quad
    p_sm = [5 - C1, 10 - C2, 10 - C3, Fraction(5), Fraction(1)]
    b_sm = bern1d_coeffs(p_sm, Fraction(0), x0)
    if min(b_sm) <= 0:
        raise AssertionError(f"small_x Bernstein FAILED: min coeff {min(b_sm)}")

    # --- PART 2: Section-2 x_max ---
    sx = cert["sec2_xmax"]
    x_max = Q(sx["x_max"])
    a_xm, b_xm, r_xm, m_xm, n_xm = Q(sx["a"]), Q(sx["b"]), Q(sx["r"]), Q(sx["m"]), Q(sx["n"])
    if m_xm + n_xm * x_max < 1 or n_xm <= 0:
        raise AssertionError("Section-2 Bernstein FAILED (m + n*x_max < 1 or n <= 0)")
    verify_sec2_bernstein(C_star, a_xm, b_xm, r_xm, Fraction(0), Fraction(0),
                          m_xm, n_xm, x_max, x_max, sx["bernstein"], "sec2_xmax")
    tot_sec2_ivs = sum(len(e["lo"]["intervals"]) + len(e["hi"]["intervals"]) for e in sx["bernstein"])

    # --- PART 3: [x0, x_max] interval cover ---
    intervals = cert["intervals"]
    if not intervals:
        raise AssertionError("x-interval tiling gap: empty interval list")
    cur_x = x0
    tot_A = 0
    tot_B = 0

    Px, Pz, Pv = Poly3.var(0), Poly3.var(1), Poly3.var(2)
    P1 = Poly3.const(1)
    Pz2, Pz4, Pz6, Pz8 = Pz.pow(2), Pz.pow(4), Pz.pow(6), Pz.pow(8)
    P1mz2 = P1 - Pz2
    P1pz2 = P1 + Pz2
    P1mz2_2 = P1mz2.pow(2)
    P1mz2_3 = P1mz2.pow(3)
    P1mz2_5 = P1mz2.pow(5)
    P1pz2_2 = P1pz2.pow(2)
    Dv = P1 + Pv.scale(2) - Pv * Pv
    Dv2 = Dv * Dv
    P1mv = P1 - Pv
    P1mv2 = P1mv * P1mv
    Pv1mv = Pv * P1mv
    P_L = Px - Pz8
    P_Pnum = P1mv2 * P_L
    P_Enum = Pv1mv * P_L
    P_MRnum = P1mv * P_L
    P_xmPnum = P1mv2 * Pz8 + (Pv.scale(4) - (Pv * Pv).scale(2)) * Px

    for idx, ic in enumerate(intervals):
        xL, xR = Q(ic["x"][0]), Q(ic["x"][1])
        if xL != cur_x or xR <= xL:
            raise AssertionError(f"x-interval tiling gap at interval {idx}: expected start {cur_x}, got [{xL}, {xR}]")
        cur_x = xR

        dg, tau, qref = Q(ic["dg"]), Q(ic["tau"]), Q(ic["qref"])
        tc, u0, xi = Q(ic["tc"]), Q(ic["u0"]), Q(ic["xi"])
        d5, eta5 = Q(ic["d_bilat"]), Q(ic["eta_bilat"])
        um, z_cut, z_max = Q(ic["um"]), Q(ic["z_cut"]), Q(ic["z_max"])

        if not (dg >= 0 and tau >= 0 and tc > 0 and 0 <= u0 <= 1 and um > 0):
            raise AssertionError(f"Interval {idx}: invalid spectral parameters")
        if not (um**4 >= xR):
            raise AssertionError(f"Interval {idx}: um^4 < xR")
        if not (0 < z_cut <= z_max < 1 and z_cut**8 <= xL and z_max**8 >= xR):
            raise AssertionError(f"Interval {idx}: z_cut/z_max bound FAILED")
        c5, gam5 = d5 + 4 * eta5, d5 + 2 * eta5
        if not (0 < d5 < 1 and eta5 > 0 and c5 > 1):
            raise AssertionError(f"Interval {idx}: invalid bilateral parameters")
        L5 = max(c5 / (c5 - 1), d5 / (1 - d5), (1 + d5) * (1 + c5) / (c5 - d5))
        Ab, Bb = 1 + eta5**2 / gam5, L5 / gam5
        kc = 1 + tc
        Cx3 = kc * (polyK / 4) * (Ab + Bb * u0 * u0)
        Cxe = kc * (polyK / 4) * (Ab - Bb + 2 * Bb * u0)
        Cxw = kc * (1 + 5 * um) / 2
        if Cxe < 0:
            raise AssertionError(f"Interval {idx}: Cxe < 0")

        if tau > 0:
            sV = ic["sec2_V0"]
            sC = ic["sec2_coupled"]
            if sV is None or sC is None:
                raise AssertionError(f"Interval {idx}: missing Section-2 certs for tau > 0")
            a0, b0, r0, thV0, m0, n0, V0 = (Q(sV["a"]), Q(sV["b"]), Q(sV["r"]),
                                            Q(sV["thV"]), Q(sV["m"]), Q(sV["n"]), Q(sV["V0"]))
            if thV0 <= 0 or V0 < 0:
                raise AssertionError(f"Interval {idx}: invalid thV0/V0")
            verify_sec2_bernstein(C_star, a0, b0, r0, thV0, Fraction(0), m0, n0, xL, xR,
                                  sV["bernstein"], f"int{idx}_V0")
            tot_sec2_ivs += sum(len(e["lo"]["intervals"]) + len(e["hi"]["intervals"]) for e in sV["bernstein"])
            # Concave quadratic m0 + n0*x - thV0*x^2 - 1 >= thV0 * V0 on [xL, xR] <=> holds at both endpoints:
            if not (m0 + n0 * xL - thV0 * xL * xL - 1 >= thV0 * V0 and
                    m0 + n0 * xR - thV0 * xR * xR - 1 >= thV0 * V0):
                raise AssertionError(f"Interval {idx}: V0 lower bound FAILED at endpoint")
            m1R = 1 + xR
            c0_t = 2 * tau - tau * tau * m1R
            if c0_t <= 0 or qref <= 0:
                raise AssertionError(f"Interval {idx}: invalid tau or qref")
            alpha_V = (c0_t + Fraction(4, 3) * tau * tau * V0 / m1R) / (1 + tau * tau * V0)
            wV = 5 * dg + 5 * (qref**4) * alpha_V
            wM3 = 5 * (qref**4) * tau * tau / 3
            ac, bc, rc, sc, mc, nc = (Q(sC["a"]), Q(sC["b"]), Q(sC["r"]),
                                      Q(sC["sc"]), Q(sC["m"]), Q(sC["n"]))
            if sc <= 0:
                raise AssertionError(f"Interval {idx}: sc <= 0")
            thVc = sc * wV
            thM3c = sc * wM3
            verify_sec2_bernstein(C_star, ac, bc, rc, thVc, thM3c, mc, nc, xL, xR,
                                  sC["bernstein"], f"int{idx}_coupled")
            tot_sec2_ivs += sum(len(e["lo"]["intervals"]) + len(e["hi"]["intervals"]) for e in sC["bernstein"])
            cs_x = [
                (qref**5 + 5 * (qref**4) * (1 - qref) - 1 + (mc - 1) / sc) / K,
                (5 * (qref**4) + nc / sc + xi) / K,
                (5 * dg - thVc / sc) / K,
                (-Cx3) / K,
            ]
        else:
            cs_x = [
                Fraction(0),
                (5 + xi) / K,
                (10 + 5 * dg) / K,
                (10 - Cx3) / K,
                Fraction(5) / K,
                Fraction(1) / K,
            ]

        if min(bern1d_coeffs(cs_x, xL, xR)) < 0:
            raise AssertionError(f"Interval {idx}: cs(x) Bernstein FAILED")

        P_cs = Poly3({(k, 0, 0): c for k, c in enumerate(cs_x)})

        # Verify both Region A ([0, z_cut] x [0, 1]) and Region B ([z_cut, z_max] x [0, 1]):
        Lhi_B = xR - z_cut**8
        regions = [
            ("A", ic["boxes_A"], Fraction(0), z_cut, None),
            ("B", ic["boxes_B"], z_cut, z_max, Lhi_B),
        ]
        for rtag, boxes, zlo, zhi, lhi in regions:
            verify_2d_cover_sweepline(boxes, zlo, zhi, Fraction(0), Fraction(1), f"int{idx}_{rtag}")
            if lhi is None:
                Enum = P_Enum
                xmPnum = P_xmPnum
                Pnum = P_Pnum
                MRnum = P_MRnum
            else:
                Enum = Pv1mv.scale(lhi)
                xmPnum = Px * Dv - P1mv2.scale(lhi)
                Pnum = Poly3()
                MRnum = P1mv.scale(lhi)

            Base_D2 = ((P_cs - Pz4.scale(xi) - (Px * Pz8).scale(Cxw)) * Dv2
                       - (Pz6 * P1mz2_5) * Dv2
                       - (Pz4 * P1mz2_3 * Enum * Dv).scale(5)
                       - (Pz2 * P1mz2 * Enum * Enum).scale(5)
                       + (Px * Pz4 * xmPnum * Dv).scale(Cxe))

            for bi, box in enumerate(boxes):
                za, zb = Q(box["z"][0]), Q(box["z"][1])
                va, vb = Q(box["v"][0]), Q(box["v"][1])
                c_lam = Q(box["c_lam"])
                mode = box["mode"]
                pf = Q(box["param"])
                if c_lam <= 0:
                    raise AssertionError(f"int{idx}_{rtag}[{bi}]: c_lam <= 0")

                # Condition 1: tc * c^4 * D^2 - Enum * [ z^2(1-z^2)^2 D + Enum + 2 c z(1-z^2) D + 3 c^2 D ] >= 0
                inner1 = Pz2 * P1mz2_2 * Dv + Enum + (Pz * P1mz2 * Dv).scale(2 * c_lam) + Dv.scale(3 * c_lam * c_lam)
                cond1 = Dv2.scale(tc * (c_lam**4)) - Enum * inner1
                assert_poly3_bern_nonneg(cond1, xL, xR, za, zb, va, vb, f"int{idx}_{rtag}[{bi}] Condition 1 Bernstein FAILED")

                # mix_ub * D^2:
                mix_D2 = (Enum * (Pz2 * Pz * P1mz2_2 * Dv).scale(4 * c_lam)
                          + (Pz * Enum * Enum).scale(4 * c_lam)
                          + Enum * (Pz2 * P1mz2 * Dv).scale(3 * c_lam * c_lam)
                          + Enum * (Pz * Dv).scale(2 * (c_lam**3)))
                rem_D2 = Base_D2 - mix_D2

                if mode == "U_const":
                    if pf <= 0:
                        raise AssertionError(f"int{idx}_{rtag}[{bi}]: U_const sig0 <= 0")
                    sec3 = (Pz4.scale(5 * dg) + Pz6.scale(10 * dg)
                            - (Pz2 * P1pz2).scale(3 * pf * dg)
                            - (Pz8 * P1pz2_2).scale((dg * dg) / (pf**3)))
                    H_poly = rem_D2 + sec3 * Dv2 + (Pz2 * Pnum * Dv).scale(5 * dg)
                elif mode == "U_lin":
                    if pf <= 0:
                        raise AssertionError(f"int{idx}_{rtag}[{bi}]: U_lin tau0 <= 0")
                    sec3 = (Pz4.scale(5 * dg) + Pz6.scale(10 * dg)
                            - (Pz4 * P1pz2).scale(3 * pf * dg)
                            - (Pz2 * P1pz2_2).scale((dg * dg) / (pf**3)))
                    H_poly = rem_D2 + sec3 * Dv2 + (Pz2 * Pnum * Dv).scale(5 * dg)
                elif mode == "C":
                    if pf < 0 or dg * (1 + zb * zb) < (pf**4) * (zb * zb):
                        raise AssertionError(f"int{idx}_{rtag}[{bi}]: Mode C validity FAILED")
                    H_poly = rem_D2 * P1pz2
                    if pf > 0:
                        H_poly = H_poly + (Pz4 * (Pz2 * P1pz2_2 * Dv2 + Pnum * Dv)).scale(5 * (pf**4))
                        H_poly = H_poly - (Pz6 * P1pz2 * Dv2).scale(4 * (pf**5))
                    H_poly = H_poly - (Pz8 * P1pz2 * Dv2).scale(5 * dg)
                    coef_MR = P1pz2.scale(dg) - Pz2.scale(pf**4)
                    H_poly = H_poly - (Pz2 * coef_MR * MRnum * Dv).scale(5)
                else:
                    raise AssertionError(f"Unknown mode {mode!r}")

                assert_poly3_bern_nonneg(H_poly, xL, xR, za, zb, va, vb, f"int{idx}_{rtag}[{bi}] H_poly Bernstein FAILED")

            if rtag == "A":
                tot_A += len(boxes)
            else:
                tot_B += len(boxes)

    if cur_x != x_max:
        raise AssertionError(f"x-interval tiling gap: ended at {cur_x} != {x_max}")

    return {
        "C_star": str(C_star),
        "x0": str(x0),
        "x_max": str(x_max),
        "intervals": len(intervals),
        "boxes_A": tot_A,
        "boxes_B": tot_B,
        "sec2_bernstein_subintervals": tot_sec2_ivs,
    }


# =============================================================================
# PART C: CERTIFICATE HASH & 11 TARGETED MUTATIONS
# =============================================================================

def verify_disk_anchors():
    """The certificate file is the one described in the paper (SHA-256 recorded there)."""
    with open(CERT_FILE, "rb") as f:
        sha = hashlib.sha256(f.read()).hexdigest()
    assert sha == "e8451a3961d9d014cb6aea7ee7bb373e52707de94ea843c2978eab6addf2bdaf", f"certificate SHA-256 mismatch: {sha}"
    return 1


def run_lethal_mutations(cert: dict):
    """Run 9 targeted surgical mutations; EVERY ONE must fail with its exact expected error."""
    def expect_fail(name, mutated, expected_substr, exp_C=Fraction(39, 4)):
        try:
            verify_certificate(mutated, expected_C_star=exp_C)
        except AssertionError as e:
            msg = str(e)
            if expected_substr not in msg:
                raise AssertionError(f"Mutant {name} failed with WRONG reason: {msg!r} (expected {expected_substr!r})")
            return
        raise AssertionError(f"Mutant {name} UNEXPECTEDLY PASSED!")

    # M1: Raise C_star to 10/1 (with exp_C=10) -> breaks small_x / sec2_xmax!
    m1 = copy.deepcopy(cert); m1["C_star"] = [10, 1]
    expect_fail("M1_raise_Cstar_10", m1, "Bernstein FAILED", exp_C=Fraction(10, 1))

    # M2: Create a tiny gap in x-interval tiling:
    m2 = copy.deepcopy(cert)
    x_old = Q(m2["intervals"][2]["x"][0])
    x_new = x_old + Fraction(1, 100000)
    m2["intervals"][2]["x"][0] = [x_new.numerator, x_new.denominator]
    expect_fail("M2_x_tiling_gap", m2, "x-interval tiling gap")

    # M3: Drop ONE box from boxes_A:
    m3 = copy.deepcopy(cert); m3["intervals"][0]["boxes_A"].pop(5)
    expect_fail("M3_drop_2d_box", m3, "2D box cover incomplete")

    # M4: Decrease c_lam on a box with E > 0 so Condition 1 fails:
    m4 = copy.deepcopy(cert)
    # Find a box with v > 0 and v < 1 in interval 0:
    for b in m4["intervals"][0]["boxes_A"]:
        if Q(b["v"][0]) > 0 and Q(b["v"][1]) < 1:
            b["c_lam"] = [1, 1000]
            break
    expect_fail("M4_shrink_clam", m4, "Condition 1 Bernstein FAILED")

    # M5: Corrupt Mode-C eta0 to violate dg*(1+zb^2) >= eta0^4 * zb^2:
    m5 = copy.deepcopy(cert)
    found_c = False
    for ic in m5["intervals"]:
        for b in ic["boxes_A"]:
            if b["mode"] == "C" and Q(b["z"][1]) > 0:
                b["param"] = [100, 1]
                found_c = True
                break
        if found_c:
            break
    assert found_c, "Expected at least one Mode C box in certificate"
    expect_fail("M5_modeC_invalid_eta0", m5, "Mode C validity FAILED")

    # M6: Perturb sec2_xmax m upward so P_lo/P_hi Bernstein fails:
    m6 = copy.deepcopy(cert)
    m_old = Q(m6["sec2_xmax"]["m"]) + Fraction(1, 10)
    m6["sec2_xmax"]["m"] = [m_old.numerator, m_old.denominator]
    expect_fail("M6_sec2_xmax_m_bump", m6, "Section-2 Bernstein FAILED")

    # M7: Lower cs by raising tc slightly on bottleneck interval (so H_poly fails while Cond1 holds!):
    m7 = copy.deepcopy(cert)
    # Pick bottleneck interval around x=0.160 (index 5) and raise tc by +0.05 (tightens C_x3, relaxes Cond1!):
    t_old = Q(m7["intervals"][5]["tc"]) + Fraction(1, 20)
    m7["intervals"][5]["tc"] = [t_old.numerator, t_old.denominator]
    expect_fail("M7_bottleneck_H_breach", m7, "H_poly Bernstein FAILED")

    # M8: Break z_cut^8 <= xL:
    m8 = copy.deepcopy(cert); m8["intervals"][0]["z_cut"] = [99, 100]
    expect_fail("M8_zcut_breach", m8, "z_cut/z_max bound FAILED")

    # M9: Raise small_x x0 to 3/25 (0.12, beyond small_x validity):
    m9 = copy.deepcopy(cert); m9["small_x"]["x0"] = [3, 25]
    expect_fail("M9_smallx_breach", m9, "small_x Bernstein FAILED")

    # M10: Negative um = -1 (passes um^4 >= xR if positivity is unchecked):
    m10 = copy.deepcopy(cert); m10["intervals"][0]["um"] = [-1, 1]
    expect_fail("M10_negative_um", m10, "invalid spectral parameters")

    # M11: Negative K14 = -7/4 (passes K14^4 >= K if positivity is unchecked):
    m11 = copy.deepcopy(cert); m11["small_x"]["K14"] = [-7, 4]
    expect_fail("M11_negative_K14", m11, "small_x Bernstein FAILED")

    return 11


def main():
    t0 = time.time()
    verify_algebraic_and_cayley_identities()
    t_alg = time.time() - t0

    t1 = time.time()
    cert = load_exact_json(CERT_FILE)
    stats = verify_certificate(cert)
    t_cert = time.time() - t1

    n_anchors = verify_disk_anchors()
    t2 = time.time()
    n_mut = run_lethal_mutations(cert)
    t_mut = time.time() - t2

    tot = time.time() - t0
    print(f"DENSITY_CHECK_PASS | C*={stats['C_star']} (density 4/39) | "
          f"x in [0, {stats['x0']}] U [{stats['x0']}, {stats['x_max']}] ({stats['intervals']} intervals) | "
          f"boxes A={stats['boxes_A']} B={stats['boxes_B']} | sec2_ivs={stats['sec2_bernstein_subintervals']} | "
          f"cert_sha256=ok | mutants={n_mut}/11 killed | "
          f"time={tot:.2f}s (alg={t_alg:.2f}s, cert={t_cert:.2f}s, mut={t_mut:.2f}s)")


if __name__ == "__main__":
    main()
