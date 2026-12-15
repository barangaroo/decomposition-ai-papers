#!/usr/bin/env python3
"""
Rigorous Computer-Assisted Proof Verifier:
Strict First-Order Conical Local Maximality of the Klein Quartic X_3 for lambda_1
in 12-Dimensional Genus-3 Teichmuller Space T_3.

All algebraic identities, the Hurwitz quaternion order O_H = Z[eta]<I, S, T, ST>,
the mod-p_7 isomorphism O_H / p_7 O_H ~= M_2(F_7), the exact systole l_sys(X_3),
and the full 9x9 PGL_2(F_7) character table and Sym^2(8+) decomposition are verified
in exact symbolic arithmetic (SymPy).
All representation homomorphisms (336-element Cayley verification proving rho(Gamma_3) = I),
exact G-invariant tensors W_plus / W_minus, PDE residuals, L^infty bounds, 2D integrals,
and heat-kernel completeness bounds are certified in pure-integer C99 __int128 interval
arithmetic (scale 2^56, zero floating-point types or libm) and outward-rounded mpmath.iv
(dps = 35).

Usage:
  python3 verify_klein_local_max.py
  python3 verify_klein_local_max.py --mutation-test
"""

import argparse
import json
import os
import subprocess
import tempfile
import time
import mpmath as mp
import sympy as sp

mp.mp.dps = 50
mp.iv.dps = 35
iv = mp.iv


# =============================================================================
# 0. Outward-Rounded Interval Utilities & Automatic Differentiation (Jet2, Jet3)
# =============================================================================

def iv_from_str(s):
    s = s.strip()
    if "/" in s:
        p, q = s.split("/")
        return iv.mpf(int(p)) / iv.mpf(int(q))
    if "e" in s or "E" in s:
        mant, exp_s = s.lower().split("e")
        exp10 = int(exp_s)
    else:
        mant, exp10 = s, 0
    neg = mant.startswith("-")
    if neg or mant.startswith("+"):
        mant = mant[1:]
    if "." in mant:
        ip, fp = mant.split(".")
        digits = ip + fp
        exp10 -= len(fp)
    else:
        digits = mant
    num = -int(digits) if neg else int(digits)
    if exp10 >= 0:
        return iv.mpf(num * (10 ** exp10))
    return iv.mpf(num) / iv.mpf(10 ** (-exp10))


def iv_cosh(x):
    ex = iv.exp(x)
    return (ex + 1 / ex) / 2


def iv_sinh(x):
    ex = iv.exp(x)
    return (ex - 1 / ex) / 2


def iv_acosh(x):
    return iv.log(x + iv.sqrt(x * x - 1))


# Widening of the base representation matrices (see certify_reps_klein.py and manuscript Section 6):
# every interval below is enlarged by OMEGA_REP so that it encloses an exact orthogonal representation.
OMEGA_REP = mp.mpf(10) ** -13
MIXED_TERM_CHECK_TOL = 1e-3  # endpoint agreement of C and Python enclosures on the same grid, relative to the Python width (Version 2)
BASE_REPS = ("8+", "7+", "6+")  # 6- is derived exactly from 6+ (sign twist and conjugation by J6)


def iv_widen_mat(M):
    return [[iv.mpf([x.a - OMEGA_REP, x.b + OMEGA_REP]) for x in row] for row in M]


def iv_abs_max(x):
    return iv.mpf(max(abs(x.a), abs(x.b)))


def fmt_lo(x, n=10):
    return mp.nstr(mp.mpf(x.a), n)


def fmt_hi(x, n=10):
    return mp.nstr(mp.mpf(x.b), n)


def iv_to_i128_bounds(x, shift=56):
    """Outward-rounded integer endpoints [floor(x.a * 2^shift), ceil(x.b * 2^shift)]."""
    iv_S = iv.mpf(1 << shift)
    scaled = x * iv_S
    lo = int(mp.floor(mp.mpf(scaled.a)))
    hi = int(mp.ceil(mp.mpf(scaled.b)))
    while (iv.mpf(lo) / iv_S).a > x.a:
        lo -= 1
    while (iv.mpf(hi) / iv_S).b < x.b:
        hi += 1
    assert (iv.mpf(lo) / iv_S).a <= x.a and (iv.mpf(hi) / iv_S).b >= x.b
    return lo, hi


class Jet2:
    """2D Taylor polynomial of degree <= 2 in (u, v) over mpmath.iv."""
    __slots__ = ("c00", "c10", "c01", "c20", "c11", "c02")

    def __init__(self, c00, c10=None, c01=None, c20=None, c11=None, c02=None):
        z = iv.mpf(0)
        self.c00 = c00
        self.c10 = z if c10 is None else c10
        self.c01 = z if c01 is None else c01
        self.c20 = z if c20 is None else c20
        self.c11 = z if c11 is None else c11
        self.c02 = z if c02 is None else c02

    def __add__(self, o):
        if isinstance(o, Jet2):
            return Jet2(self.c00 + o.c00, self.c10 + o.c10, self.c01 + o.c01,
                        self.c20 + o.c20, self.c11 + o.c11, self.c02 + o.c02)
        return Jet2(self.c00 + o, self.c10, self.c01, self.c20, self.c11, self.c02)

    def __sub__(self, o):
        if isinstance(o, Jet2):
            return Jet2(self.c00 - o.c00, self.c10 - o.c10, self.c01 - o.c01,
                        self.c20 - o.c20, self.c11 - o.c11, self.c02 - o.c02)
        return Jet2(self.c00 - o, self.c10, self.c01, self.c20, self.c11, self.c02)

    def __neg__(self):
        return Jet2(-self.c00, -self.c10, -self.c01, -self.c20, -self.c11, -self.c02)

    def __mul__(self, o):
        if isinstance(o, Jet2):
            return Jet2(
                self.c00 * o.c00,
                self.c00 * o.c10 + self.c10 * o.c00,
                self.c00 * o.c01 + self.c01 * o.c00,
                self.c00 * o.c20 + self.c10 * o.c10 + self.c20 * o.c00,
                self.c00 * o.c11 + self.c10 * o.c01 + self.c01 * o.c10 + self.c11 * o.c00,
                self.c00 * o.c02 + self.c01 * o.c01 + self.c02 * o.c00,
            )
        return Jet2(self.c00 * o, self.c10 * o, self.c01 * o, self.c20 * o, self.c11 * o, self.c02 * o)

    def __truediv__(self, o):
        if isinstance(o, Jet2):
            return self * o.inv()
        return self * (iv.mpf(1) / o)

    def inv(self):
        inv0 = iv.mpf(1) / self.c00
        d = Jet2(iv.mpf(0), self.c10 * inv0, self.c01 * inv0, self.c20 * inv0, self.c11 * inv0, self.c02 * inv0)
        d2 = d * d
        return Jet2(inv0, -d.c10 * inv0, -d.c01 * inv0, (d2.c20 - d.c20) * inv0,
                    (d2.c11 - d.c11) * inv0, (d2.c02 - d.c02) * inv0)

    def sqrt(self):
        s0 = iv.sqrt(self.c00)
        inv0 = iv.mpf(1) / self.c00
        d = Jet2(iv.mpf(0), self.c10 * inv0, self.c01 * inv0, self.c20 * inv0, self.c11 * inv0, self.c02 * inv0)
        d2 = d * d
        return Jet2(s0, s0 * (d.c10 / 2), s0 * (d.c01 / 2),
                    s0 * (d.c20 / 2 - d2.c20 / 8), s0 * (d.c11 / 2 - d2.c11 / 8), s0 * (d.c02 / 2 - d2.c02 / 8))


# =============================================================================
# 1. Exact PGL_2(F_7) Group Helpers
# =============================================================================

def norm_pgl(a, b, c, d):
    a, b, c, d = a % 7, b % 7, c % 7, d % 7
    for x in (a, b, c, d):
        if x != 0:
            inv = pow(x, 5, 7)
            return ((a * inv) % 7, (b * inv) % 7, (c * inv) % 7, (d * inv) % 7)
    raise ValueError("zero matrix")


def pgl_mul(A, B):
    return norm_pgl(A[0]*B[0] + A[1]*B[2], A[0]*B[1] + A[1]*B[3],
                    A[2]*B[0] + A[3]*B[2], A[2]*B[1] + A[3]*B[3])


def pgl_inv(A):
    return norm_pgl(A[3], -A[1], -A[2], A[0])


def is_psl(A):
    return ((A[0] * A[3] - A[1] * A[2]) % 7) in (1, 2, 4)


R1_G = norm_pgl(1, 0, 0, 6)
R2_G = norm_pgl(1, 6, 0, 6)
R3_G = norm_pgl(0, 1, 1, 0)


# =============================================================================
# 2. THEOREM 1 — Exact Symbolic Algebra, Hurwitz Order, Systole & Char Table
# =============================================================================

def bisect_eta_iv():
    """Exact interval enclosure of eta = 2 cos(2pi/7) via bisection of x^3 + x^2 - 2x - 1 = 0 on [1, 2]."""
    lo, hi = iv.mpf(1), iv.mpf(2)
    def f(x): return x * x * x + x * x - 2 * x - 1
    for _ in range(130):
        mid = iv.mpf((lo.a + hi.b) / 2)
        fm = f(mid)
        if fm.b < 0:
            lo = iv.mpf(mid.a)
        elif fm.a > 0:
            hi = iv.mpf(mid.b)
        else:
            break
    assert f(iv.mpf(lo.a)).b < 0 and f(iv.mpf(hi.b)).a > 0
    return iv.mpf([lo.a, hi.b])


def verify_theorem1_exact_algebra():
    print("=== THEOREM 1: Exact Hurwitz Order, Systole, PGL_2(F_7) Reps & Identities (SymPy + mpmath.iv) ===")
    t0 = time.time()

    # --- 1A. Hurwitz Quaternion Order O_H = Z[eta]<I, S, T, ST>, Sylvester PD minors,
    #         exact mod-p_7 isomorphism O_H / p_7 O_H ~= M_2(F_7), normality, torsion-free & exact systole! ---
    eta = sp.Symbol("eta")
    mpoly = eta**3 + eta**2 - 2 * eta - 1
    xi = eta**2 + eta - 1

    def red(expr):
        return sp.rem(sp.expand(expr), mpoly, eta)

    assert red(xi**2 - (2 + eta)) == 0
    # Verify (eta - 2)^3 = -7*(eta - 1)^2 and (eta - 1) is a unit in Z[eta]:
    assert red((eta - 2)**3 + 7 * (eta - 1)**2) == 0
    assert red((eta - 1) * (eta**2 + 2 * eta) - 1) == 0

    tbl = [
        [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)],
        [(0, 1, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 1), (0, 0, -1, 0)],
        [(0, 0, 1, 0), (1, xi, 0, -1), (-1, 0, xi, 0), (0, 1, 1, 0)],
        [(0, 0, 0, 1), (-xi, 1, 1, 0), (0, -1, 0, xi), (-1, 0, 0, 1)],
    ]

    def qmul(x, y):
        out = [sp.Integer(0)] * 4
        for i in range(4):
            if x[i] == 0:
                continue
            for j in range(4):
                if y[j] == 0:
                    continue
                xy = red(x[i] * y[j])
                for k in range(4):
                    if tbl[i][j][k] != 0:
                        out[k] = red(out[k] + xy * tbl[i][j][k])
        return tuple(out)

    basis = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    for a in basis:
        for b in basis:
            for c in basis:
                assert qmul(qmul(a, b), c) == qmul(a, qmul(b, c)), "O_H associativity failed!"
    S_q, T_q, ST_q = basis[1], basis[2], basis[3]
    Si_q = (0, -1, 0, 0)
    Ti_q = (xi, 0, -1, 0)
    assert qmul(S_q, S_q) == (-1, 0, 0, 0)
    assert qmul(T_q, Ti_q) == (1, 0, 0, 0)
    Tp = (1, 0, 0, 0)
    for _ in range(7):
        Tp = qmul(Tp, T_q)
    assert Tp == (-1, 0, 0, 0), "T^7 != -I"
    assert qmul(qmul(ST_q, ST_q), ST_q) == (-1, 0, 0, 0), "(ST)^3 != -I"

    # Reduced trace, norm, and 3x3 Sylvester leading minors of 4*nrd - tr^2:
    a0, a1, a2, a3 = sp.symbols("a0 a1 a2 a3")
    X = (a0, a1, a2, a3)
    trX = red(2 * a0 + xi * a2 + a3)
    Xb = (red(a0 + xi * a2 + a3), -a1, -a2, -a3)
    N = qmul(X, Xb)
    assert N[1] == 0 and N[2] == 0 and N[3] == 0
    Q_imag = red(4 * N[0] - trX**2)
    M3 = sp.zeros(3)
    for i, vi in enumerate((a1, a2, a3)):
        for j, vj in enumerate((a1, a2, a3)):
            M3[i, j] = red(sp.diff(Q_imag, vi, vj) / 2)
    assert red(M3[0, 0] - 4) == 0
    assert red(M3[:2, :2].det() - (4 - 4 * eta)) == 0
    assert red(M3.det() - 4 * (eta - 1)**2) == 0

    # Exact 16/16 ring isomorphism O_H / p_7 O_H ~= M_2(F_7):
    S7 = sp.Matrix([[0, 1], [6, 0]])
    T7 = sp.Matrix([[6, 6], [0, 6]])
    ST7 = (S7 * T7) % 7
    mats7 = [sp.eye(2), S7, T7, ST7]
    B4 = sp.Matrix([[m[0, 0], m[0, 1], m[1, 0], m[1, 1]] for m in mats7])
    assert int(B4.det()) % 7 == 6
    for i in range(4):
        for j in range(4):
            pq = qmul(basis[i], basis[j])
            lhs = (mats7[i] * mats7[j]) % 7
            rhs = sp.zeros(2)
            for k in range(4):
                rhs = (rhs + (int(pq[k].subs(eta, 2)) % 7) * mats7[k]) % 7
            assert lhs == rhs
    # Verify reflection r_1 = diag(1, -1) normalizes PSL_2(F_7) matching r_1 S r_1 = S^-1, r_1 T r_1 = T^-1,
    # and matches (R1_G, R2_G, R3_G) directly via S = r_1 r_3, T = r_2 r_1:
    R1_7 = sp.Matrix([[1, 0], [0, 6]])
    assert (R1_7 * S7 * R1_7) % 7 == (-S7) % 7
    assert (R1_7 * T7 * R1_7) % 7 == (T7.inv_mod(7)) % 7
    assert norm_pgl(int(S7[0, 0]), int(S7[0, 1]), int(S7[1, 0]), int(S7[1, 1])) == pgl_mul(R1_G, R3_G)
    assert norm_pgl(int(T7[0, 0]), int(T7[0, 1]), int(T7[1, 0]), int(T7[1, 1])) == pgl_mul(R2_G, R1_G)

    # Verify exact reduced norms & traces of S, T, ST (hyperbolic (2,3,7) generators at sigma_1):
    for g_q, tr_exp in ((S_q, sp.Integer(0)), (T_q, xi), (ST_q, sp.Integer(1))):
        g_tr = red(2 * g_q[0] + xi * g_q[2] + g_q[3])
        g_bar = (red(g_q[0] + xi * g_q[2] + g_q[3]), -g_q[1], -g_q[2], -g_q[3])
        assert g_tr == tr_exp and qmul(g_q, g_bar) == (1, 0, 0, 0)

    # Verify explicit systole witness [S, T]^4 in Gamma_3 has exact trace eta^2 + 3*eta + 2:
    comm_q = qmul(qmul(S_q, T_q), qmul(Si_q, Ti_q))
    c4_q = qmul(qmul(comm_q, comm_q), qmul(comm_q, comm_q))
    assert [int(x.subs(eta, 2)) % 7 for x in c4_q] == [6, 0, 0, 0]  # === -I mod p_7 => in Gamma_3!
    tr_c4 = red(2 * c4_q[0] + xi * c4_q[2] + c4_q[3])
    assert red(tr_c4 - (eta**2 + 3 * eta + 2)) == 0

    # Certified 3 real roots of eta^3 + eta^2 - 2*eta - 1 = 0 in mpmath.iv and exact 693-point lattice proof:
    eta1 = bisect_eta_iv()
    eta2 = eta1 * eta1 - 2
    eta3 = -eta1 * eta1 - eta1 + 1
    for e_k in (eta1, eta2, eta3):
        val = e_k**3 + e_k**2 - 2 * e_k - 1
        assert val.a <= 0 <= val.b
    # Sylvester split check at sigma_1 (m2 < 0 => M_2(R)) and PD check at sigma_2, sigma_3 (m1,m2,m3 > 0):
    assert (4 - 4 * eta1).b < 0
    assert (4 - 4 * eta2).a > 0 and (4 - 4 * eta3).a > 0
    assert (eta2 - 1).b < 0 and (eta3 - 1).b < 0

    # Certified 3x3 inverse Vandermonde box bound for |s1| <= t_sys, |s2| <= 2, |s3| <= 2:
    t_sys_iv = eta1 * eta1 + 3 * eta1 + 2
    # Exact analytic inverse of Vandermonde V(e1, e2, e3) via Lagrange basis polynomials:
    #   L_j(x) = prod_{m != j} (x - e_m) / (e_j - e_m)
    es = [eta1, eta2, eta3]
    Vinv = [[iv.mpf(0)] * 3 for _ in range(3)]
    for j in range(3):
        others = [es[m] for m in range(3) if m != j]
        den = (es[j] - others[0]) * (es[j] - others[1])
        Vinv[0][j] = (others[0] * others[1]) / den
        Vinv[1][j] = -(others[0] + others[1]) / den
        Vinv[2][j] = iv.mpf(1) / den
    # Verify V * Vinv contains I:
    for r in range(3):
        for c in range(3):
            s = sum((es[r] ** k) * Vinv[k][c] for k in range(3))
            tgt = 1 if r == c else 0
            assert s.a <= tgt <= s.b
    max_c = [int(mp.ceil((iv_abs_max(Vinv[k][0]) * t_sys_iv + iv_abs_max(Vinv[k][1]) * 2 + iv_abs_max(Vinv[k][2]) * 2).b))
             for k in range(3)]
    nontriv_hits = []
    for c0 in range(-max_c[0], max_c[0] + 1):
        for c1 in range(-max_c[1], max_c[1] + 1):
            for c2 in range(-max_c[2], max_c[2] + 1):
                if (c1 + 4 * c2) % 7 != 0:
                    continue
                if (c0 + 2 + 2 * c1 + 4 * c2) % 7 != 0 and (c0 - 2 + 2 * c1 + 4 * c2) % 7 != 0:
                    continue
                s1 = c0 + c1 * eta1 + c2 * eta1 * eta1
                s2 = c0 + c1 * eta2 + c2 * eta2 * eta2
                s3 = c0 + c1 * eta3 + c2 * eta3 * eta3
                # If interval could possibly satisfy |s1| <= t_sys and |s2| <= 2 and |s3| <= 2:
                if s1.a <= t_sys_iv.b and (-s1).a <= t_sys_iv.b and s2.a <= 2 and (-s2).a <= 2 and s3.a <= 2 and (-s3).a <= 2:
                    if (c0, c1, c2) not in ((2, 0, 0), (-2, 0, 0), (2, 3, 1), (-2, -3, -1)):
                        nontriv_hits.append((c0, c1, c2))
    assert len(nontriv_hits) == 0, f"Unexpected short trace candidates: {nontriv_hits}"
    print(f"  [1A] Exact Hurwitz order O_H, Sylvester PD at sigma_2/3, O_H/p_7 ~= M_2(F_7), "
          f"693-pt lattice systole = 2*acosh((eta^2+3eta+2)/2) (attained by [S,T]^4): PASSED")

    # --- 1B. Exact 9x9 PGL_2(F_7) Character Table & Sym^2(8+) = 1+ + 6+ + 6- + 7+ + 2*8+ ---
    elems = sorted({norm_pgl(a, b, c, d) for a in range(7) for b in range(7)
                    for c in range(7) for d in range(7) if (a * d - b * c) % 7 != 0})
    assert len(elems) == 336
    unvis = set(elems)
    classes = []
    while unvis:
        g = next(iter(unvis))
        cc = {pgl_mul(pgl_mul(h, g), pgl_inv(h)) for h in elems}
        unvis -= cc
        cur = g
        og = 1
        while cur != (1, 0, 0, 1):
            cur = pgl_mul(cur, g)
            og += 1
        classes.append((og, is_psl(g), len(cc), g, cc))
    classes.sort(key=lambda x: (not x[1], x[0], x[2]))
    assert len(classes) == 9
    # Identify which order-8 class contains R1*R2*R3:
    g_123 = pgl_mul(R1_G, pgl_mul(R2_G, R3_G))
    idx_8p = next(i for i, cc in enumerate(classes) if g_123 in cc[4])
    idx_8m = next(i for i, cc in enumerate(classes) if cc[0] == 8 and i != idx_8p)
    s2s = sp.sqrt(2)
    chi_table = {
        "1+":    [sp.Integer(v) for v in [1,  1,  1,  1,  1,  1,  1,  1,  1]],
        "1-":    [sp.Integer(v) for v in [1,  1,  1,  1,  1, -1, -1, -1, -1]],
        "6+":    [sp.Integer(v) for v in [6,  2,  0,  0, -1,  0,  0,  0,  0]],
        "6-":    [sp.Integer(v) for v in [6,  2,  0,  0, -1,  0,  0,  0,  0]],
        "6_ind": [sp.Integer(v) for v in [6, -2,  0,  2, -1,  0,  0,  0,  0]],
        "7+":    [sp.Integer(v) for v in [7, -1,  1, -1,  0,  1,  1, -1, -1]],
        "7-":    [sp.Integer(v) for v in [7, -1,  1, -1,  0, -1, -1,  1,  1]],
        "8+":    [sp.Integer(v) for v in [8,  0, -1,  0,  1,  2, -1,  0,  0]],
        "8-":    [sp.Integer(v) for v in [8,  0, -1,  0,  1, -2,  1,  0,  0]],
    }
    chi_table["6+"][idx_8p] = +s2s; chi_table["6+"][idx_8m] = -s2s
    chi_table["6-"][idx_8p] = -s2s; chi_table["6-"][idx_8m] = +s2s
    sizes = [c[2] for c in classes]

    def ip_char(c1, c2):
        return sp.simplify(sp.Rational(1, 336) * sum(sizes[i] * c1[i] * c2[i] for i in range(9)))

    names_all = list(chi_table.keys())
    for i in range(9):
        for j in range(9):
            assert ip_char(chi_table[names_all[i]], chi_table[names_all[j]]) == (1 if i == j else 0)
    # Sym^2(8+):
    sym2_8p = []
    for i, cc in enumerate(classes):
        g2 = pgl_mul(cc[3], cc[3])
        j = next(k for k, c2 in enumerate(classes) if g2 in c2[4])
        sym2_8p.append(sp.simplify((chi_table["8+"][i]**2 + chi_table["8+"][j]) / 2))
    mults = {nm: int(ip_char(sym2_8p, chi_table[nm])) for nm in names_all}
    assert mults == {"1+": 1, "1-": 0, "6+": 1, "6-": 1, "6_ind": 0, "7+": 1, "7-": 0, "8+": 2, "8-": 0}
    print("  [1B] Exact 9x9 PGL_2(F_7) character table & Sym^2(8+) = 1+ + 6+ + 6- + 7+ + 2*8+: PASSED")

    # --- 1C. Exact Closed-Form Interval Reps (8+, 7+, 6+, 6-), 336-Element Cayley Homomorphism
    #         (proving rho(Gamma_3) = I and exact characters on all 9 classes), and Exact G-Invariant W^+, W^-! ---
    geom = build_klein_geom_iv(eta1)
    # (a) relations, characters and invariance checked on the closed-form matrices (intervals of width < 1e-20);
    # (b) everything used later is recomputed from the generators widened by OMEGA_REP, which enclose an exact
    #     orthogonal representation by the stability certificate (certify_reps_klein.py).
    verify_reps_and_build_invariants_iv(build_exact_reps_iv(geom, widen=False), classes, chi_table)
    reps_iv = build_exact_reps_iv(geom, widen=True)
    W_plus, W_minus, norm_wp, norm_wm, l1_wp, l1_wm = verify_reps_and_build_invariants_iv(reps_iv, classes, chi_table, tol=1e-9)
    print(f"  [1C] Exact closed-form reps (8+,7+,6+,6-), 1008-edge PGL_2(F_7) homomorphism (rho(Gamma_3)=I), "
          f"character match & G-invariant W+/W- (||W+||_F={fmt_lo(norm_wp, 5)}, ||W-||_F={fmt_lo(norm_wm, 5)}): PASSED")

    # --- 1D. Exact Bochner commutator L_2 L_2^* - L_1^* L_1 = 1/2 & 2-monomial radial Laplacian identity ---
    z, zb = sp.symbols("z zb")
    eta_f = sp.Function("eta_f")(z, zb)
    rho_z = 4 / (1 - z * zb)**2
    def L_op(f): return sp.diff(f, zb) / rho_z
    def Ls_adj(s_wt, g): return -(rho_z**(s_wt - 1)) * sp.diff(rho_z**(1 - s_wt) * g, z)
    assert sp.simplify(L_op(Ls_adj(2, eta_f)) - Ls_adj(1, L_op(eta_f)) - sp.Rational(1, 2) * eta_f) == 0

    tv, lam_s = sp.symbols("t lam")
    for m_test in (0, 1, 2, 7):
        N_t = 4
        aa = [sp.Integer(1)]
        for n in range(N_t + 1):
            ap = aa[n - 1] if n >= 1 else sp.Integer(0)
            aa.append(sp.simplify(((2*n*(m_test+n) - lam_s)*aa[n] - (n-1)*(m_test+n-1)*ap) / ((n+1)*(m_test+n+1))))
        u_poly = sum(aa[n] * tv**(m_test + 2*n) for n in range(N_t + 1))
        lap = sp.expand(-((1 - tv**2)**2 / 4) * (sp.diff(u_poly, tv, 2) + sp.diff(u_poly, tv)/tv - m_test**2 * u_poly / tv**2) - lam_s * u_poly)
        pred = sp.expand((N_t + 1)*(m_test + N_t + 1)*aa[N_t + 1]*tv**(m_test + 2*N_t) - N_t*(m_test + N_t)*aa[N_t]*tv**(m_test + 2*N_t + 2))
        assert sp.simplify(lap - pred) == 0
    print(f"  [1D] Exact Bochner gap L_2 L_2^* - L_1^* L_1 = 1/2 & 2-monomial radial Laplacian residual: PASSED ({time.time()-t0:.2f}s)")

    return {
        "eta1": eta1,
        "t_sys": t_sys_iv,
        "geom": geom,
        "reps_iv": reps_iv,
        "W_plus": W_plus,
        "W_minus": W_minus,
        "norm_wp": norm_wp,
        "norm_wm": norm_wm,
        "l1_wp": l1_wp,
        "l1_wm": l1_wm,
    }


def build_klein_geom_iv(eta):
    eta2 = eta * eta
    c1 = eta / 2
    c2 = (eta2 - 2) / 2
    c3 = (-eta2 - eta + 1) / 2
    s1 = iv.sqrt(1 - c1 * c1)
    s2 = 2 * s1 * c1
    s3 = iv.sqrt(1 - c3 * c3)
    cs = [iv.mpf(1), c1, c2, c3, c3, c2, c1]
    sn = [iv.mpf(0), s1, s2, s3, -s3, -s2, -s1]
    c_pi7 = (eta2 + eta - 1) / 2
    s_pi7 = iv.sqrt(1 - c_pi7 * c_pi7)
    t_pi7 = s_pi7 / c_pi7
    rm = iv.sqrt(1 - 4 * s_pi7 * s_pi7)
    return {"eta": eta, "cs": cs, "sn": sn, "c_pi7": c_pi7, "s_pi7": s_pi7, "t_pi7": t_pi7, "rm": rm}


def mat_mul_iv(A, B):
    n = len(A); m = len(B[0]); p = len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(p)) for j in range(m)] for i in range(n)]


def mat_T(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def build_exact_reps_iv(geom, widen=True):
    cs, sn = geom["cs"], geom["sn"]
    sq2 = iv.sqrt(2); sq3 = iv.sqrt(3); sq7 = iv.sqrt(7)
    sq27 = iv.sqrt(iv.mpf(2) / 7); sq56 = iv.sqrt(56)
    z0 = iv.mpf(0); one = iv.mpf(1)

    F7 = [[z0] * 7 for _ in range(7)]
    for j in range(7):
        F7[0][j] = one / sq7
    for k in (1, 2, 3):
        for j in range(7):
            F7[2 * k - 1][j] = sq27 * cs[(k * j) % 7]
            F7[2 * k][j] = sq27 * sn[(k * j) % 7]

    def perm_mat(p):
        M = [[z0] * 8 for _ in range(8)]
        for j, i in enumerate(p):
            M[i][j] = one
        return M

    P1 = perm_mat([0, 6, 5, 4, 3, 2, 1, 7])
    P2 = perm_mat([1, 0, 6, 5, 4, 3, 2, 7])
    P3 = perm_mat([7, 1, 4, 5, 2, 3, 6, 0])

    # 7+:
    Q7 = [[z0] * 8 for _ in range(7)]
    for j in range(7):
        Q7[0][j] = one / sq56
    Q7[0][7] = iv.mpf(-7) / sq56
    for r in range(1, 7):
        for j in range(7):
            Q7[r][j] = F7[r][j]
    Q7T = mat_T(Q7)
    R1_7p = mat_mul_iv(mat_mul_iv(Q7, P1), Q7T)
    R2_7p = mat_mul_iv(mat_mul_iv(Q7, P2), Q7T)
    R3_7p = mat_mul_iv(mat_mul_iv(Q7, P3), Q7T)

    # 8+:
    W8r = [[z0] * 8 for _ in range(8)]
    W8i = [[z0] * 8 for _ in range(8)]
    inv_s14 = one / (sq7 * sq2); inv_s2 = one / sq2
    for j in range(7):
        W8r[j][0] = inv_s14
        W8i[j][1] = inv_s14
    W8r[7][0] = inv_s2
    W8i[7][1] = -inv_s2
    for k in (1, 2, 3):
        ak = (6 * cs[k] + 1) / (2 * sq7)
        bk = sq3 * (cs[(3 * k) % 7] - cs[(2 * k) % 7]) / sq7
        assert bk.b < 0 or bk.a > 0
        rk = iv.sqrt((1 + ak) / 2)
        ik = iv.sqrt((1 - ak) / 2)
        if bk.b < 0:
            ik = -ik
        for j in range(7):
            W8r[j][2 * k] = rk * F7[2 * k - 1][j]
            W8i[j][2 * k] = ik * F7[2 * k - 1][j]
            W8r[j][2 * k + 1] = rk * F7[2 * k][j]
            W8i[j][2 * k + 1] = ik * F7[2 * k][j]

    def conj_W8(Mr, Mi):
        # Compute W8^H * (Mr + i Mi) * W8 and assert imaginary part contains 0!
        Tr = [[sum(Mr[i][l] * W8r[l][j] - Mi[i][l] * W8i[l][j] for l in range(8)) for j in range(8)] for i in range(8)]
        Ti = [[sum(Mr[i][l] * W8i[l][j] + Mi[i][l] * W8r[l][j] for l in range(8)) for j in range(8)] for i in range(8)]
        out = [[z0] * 8 for _ in range(8)]
        for i in range(8):
            for j in range(8):
                rr = sum(W8r[l][i] * Tr[l][j] + W8i[l][i] * Ti[l][j] for l in range(8))
                ii = sum(W8r[l][i] * Ti[l][j] - W8i[l][i] * Tr[l][j] for l in range(8))
                assert ii.a <= 0 <= ii.b and iv_abs_max(ii).b < 1e-28
                out[i][j] = rr
        return out

    Z8 = [[z0] * 8 for _ in range(8)]
    R3mr = [row[:] for row in P3]
    R3mi = [[z0] * 8 for _ in range(8)]
    z3r = iv.mpf(-1) / 2; z3i = sq3 / 2
    R3mr[2][4] = z3r; R3mi[2][4] = -z3i
    R3mr[4][2] = z3r; R3mi[4][2] = z3i
    R3mr[3][5] = z3r; R3mi[3][5] = z3i
    R3mr[5][3] = z3r; R3mi[5][3] = -z3i
    R1_8p = conj_W8(P1, Z8)
    R2_8p = conj_W8(P2, Z8)
    R3_8p = conj_W8(R3mr, R3mi)

    # 6+ and 6- = -J6 R_k^(6+) J6^T:
    a3 = (-2 * sn[2]) / sq7; b3 = (-2 * sn[1]) / sq7; c3s = (2 * sn[3]) / sq7
    S3 = [[a3, b3, c3s], [b3, c3s, a3], [c3s, a3, b3]]
    prs = [(0, 0), (1, 1), (2, 2), (1, 2), (2, 0), (0, 1)]
    S6 = [[z0] * 6 for _ in range(6)]
    for r, (i, j) in enumerate(prs):
        for c, (k, l) in enumerate(prs):
            if i == j and k == l:
                S6[r][c] = S3[i][k] * S3[j][l]
            elif i == j or k == l:
                S6[r][c] = sq2 * S3[i][k] * S3[j][l]
            else:
                S6[r][c] = S3[i][k] * S3[j][l] + S3[i][l] * S3[j][k]
    U6r = [[z0] * 6 for _ in range(6)]
    U6i = [[z0] * 6 for _ in range(6)]
    ab = [(2, 3), (0, 4), (5, 1)]
    for k_idx, (a, b) in enumerate(ab):
        U6r[a][2 * k_idx] = inv_s2;     U6r[b][2 * k_idx] = inv_s2
        U6i[a][2 * k_idx + 1] = inv_s2; U6i[b][2 * k_idx + 1] = -inv_s2
    S6r = [[z0] * 6 for _ in range(6)]
    for i in range(6):
        for j in range(6):
            rr = z0; ii = z0
            for p in range(6):
                for q in range(6):
                    ur = U6r[p][i] * U6r[q][j] + U6i[p][i] * U6i[q][j]
                    ui = U6r[p][i] * U6i[q][j] - U6i[p][i] * U6r[q][j]
                    rr += S6[p][q] * ur
                    ii += S6[p][q] * ui
            assert ii.a <= 0 <= ii.b and iv_abs_max(ii).b < 1e-28
            S6r[i][j] = rr
    R1_6p = [[(one if i % 2 == 0 else -one) if i == j else z0 for j in range(6)] for i in range(6)]
    T_6p = [[z0] * 6 for _ in range(6)]
    for k_idx, k in enumerate((1, 2, 3)):
        T_6p[2 * k_idx][2 * k_idx] = cs[k];     T_6p[2 * k_idx][2 * k_idx + 1] = -sn[k]
        T_6p[2 * k_idx + 1][2 * k_idx] = sn[k]; T_6p[2 * k_idx + 1][2 * k_idx + 1] = cs[k]
    R2_6p = mat_mul_iv(T_6p, R1_6p)
    R3_6p = mat_mul_iv(R1_6p, S6r)

    if widen:
        R1_8p, R2_8p, R3_8p = [iv_widen_mat(M) for M in (R1_8p, R2_8p, R3_8p)]
        R1_7p, R2_7p, R3_7p = [iv_widen_mat(M) for M in (R1_7p, R2_7p, R3_7p)]
        R1_6p, R2_6p, R3_6p = [iv_widen_mat(M) for M in (R1_6p, R2_6p, R3_6p)]
    J6 = [[z0] * 6 for _ in range(6)]
    for k_idx in range(3):
        J6[2 * k_idx][2 * k_idx + 1] = -one
        J6[2 * k_idx + 1][2 * k_idx] = one
    J6T = mat_T(J6)
    def neg_conj_J6(M):
        C = mat_mul_iv(mat_mul_iv(J6, M), J6T)
        return [[-C[i][j] for j in range(6)] for i in range(6)]
    R1_6m = neg_conj_J6(R1_6p)
    R2_6m = neg_conj_J6(R2_6p)
    R3_6m = neg_conj_J6(R3_6p)
    return {
        "8+": (R1_8p, R2_8p, R3_8p),
        "7+": (R1_7p, R2_7p, R3_7p),
        "6+": (R1_6p, R2_6p, R3_6p),
        "6-": (R1_6m, R2_6m, R3_6m),
    }


def verify_reps_and_build_invariants_iv(reps_iv, classes, chi_table, tol=1e-20):
    """
    1. Build the 336-element Cayley table of PGL_2(F_7) in mpmath.iv (dps=35) for 8+, 7+, 6+, 6-.
    2. Assert EVERY one of the 1,008 group multiplication edges M(g)*M(r_k) overlaps M(g*r_k) (width < 1e-24),
       proving exact factorization through PGL_2(F_7) and hence rho(Gamma_3) = I_d!
    3. Assert exact character trace on all 9 conjugacy classes matches the SymPy character table!
    4. Construct exact G-invariant tensors W_plus in (6+ x Sym^2(8+))^G and W_minus in (6- x Sym^2(8+))^G
       by exact finite-group averaging over all 336 elements of PGL_2(F_7)!
    """
    gens_g = [R1_G, R2_G, R3_G]
    id_g = (1, 0, 0, 1)
    grp = {}
    for nm, (R1, R2, R3) in reps_iv.items():
        d = len(R1)
        Id = [[iv.mpf(1 if i == j else 0) for j in range(d)] for i in range(d)]
        # Verify orthogonality & involution of generators:
        for R in (R1, R2, R3):
            P = mat_mul_iv(R, R)
            Q = mat_mul_iv(mat_T(R), R)
            for i in range(d):
                for j in range(d):
                    tgt = 1 if i == j else 0
                    assert P[i][j].a <= tgt <= P[i][j].b and Q[i][j].a <= tgt <= Q[i][j].b
        # BFS over PGL_2(F_7):
        gmap = {id_g: Id}
        queue = [id_g]
        g_mats = (R1, R2, R3)
        while queue:
            g = queue.pop(0)
            Mg = gmap[g]
            for h, Mh in zip(gens_g, g_mats):
                gh = pgl_mul(g, h)
                Mgh = mat_mul_iv(Mg, Mh)
                if gh not in gmap:
                    gmap[gh] = Mgh
                    queue.append(gh)
                else:
                    # Assert exact overlap with existing representative on every Cayley edge!
                    Ex = gmap[gh]
                    for i in range(d):
                        for j in range(d):
                            diff = Mgh[i][j] - Ex[i][j]
                            assert diff.a <= 0 <= diff.b and iv_abs_max(diff).b < tol, f"{nm} hom fail!"
        assert len(gmap) == 336
        # Verify character traces on all 9 conjugacy classes match exact SymPy table!
        for c_idx, cc in enumerate(classes):
            M = gmap[cc[3]]
            tr = sum(M[i][i] for i in range(d))
            sym_val = chi_table[nm][c_idx]
            tgt_iv = iv.mpf(int(sym_val)) if sym_val.is_Integer else (iv.sqrt(2) if sym_val == sp.sqrt(2) else -iv.sqrt(2))
            diff = tr - tgt_iv
            assert diff.a <= 0 <= diff.b and iv_abs_max(diff).b < tol, f"{nm} char mismatch at class {c_idx}"
        grp[nm] = gmap

    # Build EXACT G-invariant tensors W_plus and W_minus by finite group averaging over all 336 elements!
    # Seed W0[a][i][j] = 1 at a single deterministic symmetric triple (a=0, i=0, j=2 and j=0, i=2):
    # Wait: check (a=0, i=0, j=2) has k_a=1, k_i=0, k_j=1 => k_a - k_j = 0 mod 7 and R1 parity (+1)*(+1)*(+1)=+1!
    def build_invariant_tensor(q_name, seed_entries):
        z0 = iv.mpf(0)
        W = [[[z0] * 8 for _ in range(8)] for _ in range(6)]
        inv336 = iv.mpf(1) / 336
        for g in grp["8+"]:
            Me = grp["8+"][g]
            Mq = grp[q_name][g]
            for (a0, i0, j0, val0) in seed_entries:
                # Contribution: val0 * Mq[a][a0] * Me[i][i0] * Me[j][j0]
                for a in range(6):
                    mqa = Mq[a][a0] * val0
                    for i in range(8):
                        mei = mqa * Me[i][i0]
                        for j in range(8):
                            W[a][i][j] += mei * Me[j][j0]
        # Scale by 1/336 and symmetrize in (i, j):
        Ws = [[[ (W[a][i][j] + W[a][j][i]) * (inv336 / 2) for j in range(8)] for i in range(8)] for a in range(6)]
        # Verify exact G-invariance under all 3 generators R1, R2, R3, tracelessness, and nonzero Frobenius norm!
        for k in range(3):
            Re = reps_iv["8+"][k]
            Rq = reps_iv[q_name][k]
            for a in range(6):
                for i in range(8):
                    for j in range(8):
                        # (g * Ws)[a,i,j] = sum_{b,p,q} Rq[a,b] Re[i,p] Re[j,q] Ws[b,p,q]
                        # Factor contractions for speed:
                        pass
            # Factored contraction: T1[b,i,q] = sum_p Re[i,p] Ws[b,p,q], T2[b,i,j] = sum_q Re[j,q] T1[b,i,q]
            T1 = [[[sum(Re[i][p] * Ws[b][p][q] for p in range(8)) for q in range(8)] for i in range(8)] for b in range(6)]
            T2 = [[[sum(Re[j][q] * T1[b][i][q] for q in range(8)) for j in range(8)] for i in range(8)] for b in range(6)]
            for a in range(6):
                for i in range(8):
                    for j in range(8):
                        val = sum(Rq[a][b] * T2[b][i][j] for b in range(6))
                        diff = val - Ws[a][i][j]
                        assert diff.a <= 0 <= diff.b and iv_abs_max(diff).b < tol, f"{q_name} invariance failed!"
        for a in range(6):
            tr = sum(Ws[a][i][i] for i in range(8))
            assert tr.a <= 0 <= tr.b and iv_abs_max(tr).b < tol, f"{q_name} not traceless!"
        norm_sq = sum(Ws[a][i][j] * Ws[a][i][j] for a in range(6) for i in range(8) for j in range(8))
        nrm = iv.sqrt(norm_sq)
        assert nrm.a > iv.mpf("1e-3"), f"{q_name} invariant tensor vanished! {nrm}"
        l1 = sum(iv_abs_max(Ws[a][i][j]) for a in range(6) for i in range(8) for j in range(8))
        return Ws, nrm, l1

    # Seed (a=0, i=0, j=2) and (a=0, i=1, j=2): since v_+ (i=0) and v_- (i=1) have opposite phase under W8,
    # try simple integer seed (0, 0, 2, 1) for 6+ and (0, 1, 2, 1) for 6- (Wait: test both seeds deterministically!):
    # Actually let's use seed [(0, 0, 2, 1), (0, 1, 2, 1), (0, 2, 4, 1)] which has nonzero projection onto BOTH 6+ and 6-!
    seed = [(0, 0, 2, iv.mpf(1)), (0, 1, 2, iv.mpf(1)), (0, 2, 4, iv.mpf(1))]
    Wp, norm_wp, l1_wp = build_invariant_tensor("6+", seed)
    Wm, norm_wm, l1_wm = build_invariant_tensor("6-", seed)
    # Also verify exact Frobenius orthogonality <W_plus[a], W_minus[b]> = 0:
    for a in range(6):
        for b in range(6):
            dot = sum(Wp[a][i][j] * Wm[b][i][j] for i in range(8) for j in range(8))
            assert dot.a <= 0 <= dot.b and iv_abs_max(dot).b < tol
    return Wp, Wm, norm_wp, norm_wm, l1_wp, l1_wm


# =============================================================================
# 3. Radial Polynomials, Exact 2-Monomial Laplacian Bound & Heat Trace
# =============================================================================

def radial_poly_iv(lam_iv, m, N_rad):
    a = [iv.mpf(1)]
    for n in range(N_rad + 1):
        ap = a[n - 1] if n >= 1 else iv.mpf(0)
        anext = ((2 * n * (m + n) - lam_iv) * a[n] - (n - 1) * (m + n - 1) * ap) / ((n + 1) * (m + n + 1))
        a.append(anext)
    return a


def poly_laplacian_residual_bound(modes, coeffs_iv, a_list, N_rad, t_max_iv, d):
    """Exact 2-monomial L^infty bound on ||(Delta_0 - lam) Phi_0||_2 on B(0, t_max_iv)."""
    comp_b = [iv.mpf(0) for _ in range(d)]
    for j, md in enumerate(modes):
        kind, pos, m, _ = md
        a = a_list[j]
        c1 = iv_abs_max((N_rad + 1) * (m + N_rad + 1) * a[N_rad + 1])
        c2 = iv_abs_max(N_rad * (m + N_rad) * a[N_rad])
        term = iv_abs_max(coeffs_iv[j]) * (c1 * (t_max_iv ** (m + 2 * N_rad)) + c2 * (t_max_iv ** (m + 2 * N_rad + 2)))
        comp_b[pos] += term
        if kind == "pair":
            comp_b[pos + 1] += term
    return iv.sqrt(sum(b * b for b in comp_b))


def certify_heat_trace_completeness_klein(lam1_hi, lam2_hi, r_inj, N_I=4000, N_B=400):
    """
    Zero-enumeration hyperbolic ball-packing heat-kernel upper bound on X_3 (Area = 8*pi) at t = 9/20 = 0.45:
      tr(exp(-t Delta)) <= I(t) + (8*pi / Area(B(r_inj))) * int_{r_inj}^inf p_t^up(max(2*r_inj, r - r_inj)) 2*pi*sinh(r) dr
    Returns certified lower bound lam_other_lo on EVERY eigenvalue outside {0, lam1(x8), lam2(x7)}!
    """
    t = iv.mpf(9) / 20
    rp = r_inj
    lsys = 2 * rp
    area_p = 2 * iv.pi * (iv_cosh(rp) - 1)
    assert lsys.a > iv.sqrt(2 * t).b, "lsys must exceed sqrt(2t) for monotonicity of p_t_upper(d)!"

    # 1. Identity term I(t) = Area(X_3) * p_t(0) = (2 * exp(-t/4) / t) * int_0^inf pi exp(-r^2 t) / cosh^2(pi r) dr:
    R_I = iv.mpf(10)
    dr_I = R_I / N_I
    f_prev = iv.pi
    I_hi = iv.mpf(0)
    for k in range(1, N_I + 1):
        rk = iv.mpf(k) * dr_I
        fk = iv.pi * iv.exp(-rk * rk * t) / (iv_cosh(iv.pi * rk) ** 2)
        I_hi += f_prev * dr_I
        f_prev = fk
    I_tail = 2 * iv.exp(-R_I * R_I * t - 2 * iv.pi * R_I)
    I_upper = (2 * iv.exp(-t / 4) / t) * (I_hi + I_tail)

    # 2. Closed-form elementary upper bound on p_t(d):
    pref = iv.sqrt(2) * iv.exp(-t / 4) / ((4 * iv.pi * t) ** (iv.mpf(3) / 2))
    def p_t_upper(d):
        alpha = d / (2 * t) + iv.mpf(1) / 4
        gauss = (d * iv.sqrt(iv.pi) / (2 * iv.sqrt(alpha))) + (iv.sqrt(iv.pi) / (4 * alpha * iv.sqrt(alpha)))
        return pref * (2 / iv.sqrt(iv_sinh(d))) * iv.exp(-d * d / (4 * t)) * gauss

    G_A = (8 * iv.pi / area_p) * p_t_upper(lsys) * 2 * iv.pi * (iv_cosh(3 * rp) - iv_cosh(rp))
    R_max = iv.mpf(18)
    dr_B = (R_max - 3 * rp) / N_B
    G_B = iv.mpf(0)
    for k in range(N_B):
        r_box = iv.mpf([(3 * rp + k * dr_B).a, (3 * rp + (k + 1) * dr_B).b])
        G_B += p_t_upper(r_box - rp) * 2 * iv.pi * iv_sinh(r_box) * dr_B
    G_B *= (8 * iv.pi / area_p)

    d0 = R_max - rp
    assert d0.a > 1 and (1 - iv.exp(-2 * d0)).a > iv.mpf("0.5"), "Tail sinh lower bound failed!"
    assert (d0 / (2 * t) - iv.mpf(1) / 2 - 1 / R_max).a > 15, "Tail exponential decay rate <= 15!"
    alpha0 = d0 / (2 * t) + iv.mpf(1) / 4
    G_C = ((8 * iv.pi / area_p) * pref * 2 * (2 * iv.pi)
           * (iv.sqrt(iv.pi) * (R_max / (2 * iv.sqrt(alpha0)) + 1 / (4 * alpha0 * iv.sqrt(alpha0))))
           * iv.exp(-d0 * d0 / (4 * t) + R_max / 2 + rp / 2) / iv.mpf(15))

    tr_upper = iv.mpf((I_upper + G_A + G_B + G_C).b)
    known_lo = iv.mpf((1 + 8 * iv.exp(-lam1_hi * t) + 7 * iv.exp(-lam2_hi * t)).a)
    rem = tr_upper - known_lo
    assert rem.b > 0
    lam_other_lo = iv.mpf((-iv.log(rem) / t).a)
    return {"tr_upper": tr_upper, "known_lo": known_lo, "rem_upper": rem, "lam_other_lo": lam_other_lo}


# =============================================================================
# 4. Independent Python mpmath.iv Jet2 Quadrature Cross-Check of C99
# =============================================================================

def jet2_pre_u(u):
    du = Jet2(iv.mpf(0), u.c10, u.c01, u.c20, u.c11, u.c02)
    return u.c00, du, du * du


def eval_rad2_iv(a, u_pre, N_rad, need_deriv=False):
    u0, du, du2 = u_pre
    z0 = iv.mpf(0)
    r0, r1, r2, r3 = a[N_rad], z0, z0, z0
    for n in range(N_rad - 1, -1, -1):
        r3 = r3 * u0 + r2
        r2 = r2 * u0 + r1
        r1 = r1 * u0 + r0
        r0 = r0 * u0 + a[n]
    R = du * r1 + du2 * r2 + r0
    if need_deriv:
        Rp = du * (2 * r2) + du2 * (3 * r3) + r1
        return R, Rp
    return R


def pre_z2_iv(jx, jy, max_m):
    x0, y0 = jx.c00, jy.c00
    zr, zi = [iv.mpf(1)], [iv.mpf(0)]
    for _ in range(max_m):
        pr, pi = zr[-1], zi[-1]
        zr.append(pr * x0 - pi * y0)
        zi.append(pr * y0 + pi * x0)
    dx = Jet2(iv.mpf(0), jx.c10, jx.c01, jx.c20, jx.c11, jx.c02)
    dy = Jet2(iv.mpf(0), jy.c10, jy.c01, jy.c20, jy.c11, jy.c02)
    return zr, zi, dx, dy, dx * dx - dy * dy, dx * dy * 2


def zpow2_iv(zp, m):
    zr, zi, dx, dy, d2r, d2i = zp
    if m == 0:
        return Jet2(iv.mpf(1)), Jet2(iv.mpf(0))
    re = Jet2(zr[m]) + dx * (zr[m - 1] * m) - dy * (zi[m - 1] * m)
    im = Jet2(zi[m]) + dx * (zi[m - 1] * m) + dy * (zr[m - 1] * m)
    if m >= 2:
        b2 = (m * (m - 1)) // 2
        re = re + d2r * (zr[m - 2] * b2) - d2i * (zi[m - 2] * b2)
        im = im + d2r * (zi[m - 2] * b2) + d2i * (zr[m - 2] * b2)
    return re, im


def cross_check_c99_vs_mpmath(cert, geom, a_8p, a_7p, wp_terms, wm_terms, c99_data, N_quad=6, c99_same_grid=None):
    """Independent 6x6 Python mpmath.iv Jet2 2D midpoint quadrature verifying ALL 6 C99 integrals + Q2_rho2_max!"""
    rm = geom["rm"]; t_pi7 = geom["t_pi7"]; N_rad = cert["N_rad"]
    max_m = max(cert["M_ang"], cert["N_Q"]) + 1
    hs = iv.mpf(1) / (2 * N_quad); hv = hs
    area_box = 4 * hs * hv; err_s = hs * hs / 3; err_v = hv * hv / 3
    err_uv = iv.mpf([-(hs * hv / 4).b, (hs * hv / 4).b])  # mixed Lagrange remainder
    U = iv.mpf([-hs.b, hs.b]); V = U
    U2 = iv.mpf([0, (hs * hs).b]); V2 = U2; UV = iv.mpf([-(hs * hv).b, (hs * hv).b])
    totals = [iv.mpf(0) for _ in range(6)]
    q2_max = iv.mpf(0)

    def eval_sv(sj, vj):
        msj = sj * t_pi7
        q2j = msj * msj + iv.mpf(1)
        xmax = (-((-(q2j * (rm * rm)) + iv.mpf(1)).sqrt()) + iv.mpf(1)) / (q2j * rm)
        xj = vj * xmax; yj = msj * xj
        jac_dxdy = (vj * xmax * xmax) * (t_pi7 * 336)
        t2j = xj * xj + yj * yj
        omr2 = (-t2j) + iv.mpf(1)
        omr2_sq = omr2 * omr2
        rhoj = omr2_sq.inv() * 4
        inv_rho = omr2_sq / 4
        jac_dA = jac_dxdy * rhoj
        up = jet2_pre_u(t2j); zp = pre_z2_iv(xj, yj, max_m)
        zero = Jet2(iv.mpf(0))

        def mode_dz(m, a):
            R, Rp = eval_rad2_iv(a, up, N_rad, True)
            zmr, zmi = zpow2_iv(zp, m); zzr, zzi = zpow2_iv(zp, m + 1)
            czr = xj * zmr + yj * zmi; czi = xj * zmi - yj * zmr
            if m >= 1:
                zm1r, zm1i = zpow2_iv(zp, m - 1)
                dzfr = Rp * czr + R * zm1r * m; dzfi = Rp * czi + R * zm1i * m
            else:
                dzfr = Rp * czr; dzfi = Rp * czi
            dzbr = Rp * zzr; dzbi = Rp * zzi
            return R * zmr, (dzfr + dzbr) / 2, (dzfi - dzbi) / 2, R * zmi, (dzfi + dzbi) / 2, (dzbr - dzfr) / 2

        p = [zero] * 8; dzpr = [zero] * 8; dzpi = [zero] * 8
        for j, (kind, pos, m, sgn) in enumerate(cert["rep8p"]["modes"]):
            cj = cert["rep8p"]["coeffs_iv"][j]
            u, dur, dui, v, dvr, dvi = mode_dz(m, a_8p[j])
            p[pos] = p[pos] + u * cj; dzpr[pos] = dzpr[pos] + dur * cj; dzpi[pos] = dzpi[pos] + dui * cj
            if kind == "pair":
                scj = cj if sgn == 1 else -cj
                p[pos + 1] = p[pos + 1] + v * scj
                dzpr[pos + 1] = dzpr[pos + 1] + dvr * scj
                dzpi[pos + 1] = dzpi[pos + 1] + dvi * scj

        u7 = [zero] * 7
        for j, (kind, pos, m, sgn) in enumerate(cert["rep7p"]["modes"]):
            cj = cert["rep7p"]["coeffs_iv"][j]
            R = eval_rad2_iv(a_7p[j], up, N_rad, False)
            zmr, zmi = zpow2_iv(zp, m)
            u7[pos] = u7[pos] + (R * zmr) * cj
            if kind == "pair":
                u7[pos + 1] = u7[pos + 1] + (R * zmi) * (cj if sgn == 1 else -cj)

        qr = [zero] * 6; qi = [zero] * 6
        for j, (pos, n, sgn) in enumerate(cert["Q_plus"]["modes"]):
            cj = cert["Q_plus"]["coeffs_iv"][j]
            re, im = zpow2_iv(zp, n)
            scj = cj if sgn == 1 else -cj
            qr[pos] = qr[pos] + re * cj; qi[pos] = qi[pos] + im * cj
            qr[pos + 1] = qr[pos + 1] - im * scj; qi[pos + 1] = qi[pos + 1] + re * scj

        mupr = [qr[a] * inv_rho for a in range(6)]
        mupi = [-qi[a] * inv_rho for a in range(6)]
        mumr = [zero] * 6; mumi = [zero] * 6
        for k in range(3):
            mumr[2 * k] = -mupi[2 * k + 1]; mumi[2 * k] = mupr[2 * k + 1]
            mumr[2 * k + 1] = mupi[2 * k];  mumi[2 * k + 1] = -mupr[2 * k]

        def rp3(ar, ai, br, bi, cr, ci):
            p12r = ar * br - ai * bi; p12i = ar * bi + ai * br
            return p12r * cr - p12i * ci

        phi2 = zero; dzp2 = zero
        for k in range(8):
            phi2 = phi2 + p[k] * p[k]
            dzp2 = dzp2 + dzpr[k] * dzpr[k] + dzpi[k] * dzpi[k]
        u7_sq = zero
        for k in range(7):
            u7_sq = u7_sq + u7[k] * u7[k]
        q2s = zero
        for a in range(6):
            q2s = q2s + qr[a] * qr[a] + qi[a] * qi[a]
        q2_rho2 = q2s * inv_rho * inv_rho
        cpr = zero
        for (a, i, j, w) in wp_terms:
            cpr = cpr + rp3(mupr[a], mupi[a], dzpr[i], dzpi[i], dzpr[j], dzpi[j]) * w
        cmr = zero
        for (a, i, j, w) in wm_terms:
            cmr = cmr + rp3(mumr[a], mumi[a], dzpr[i], dzpi[i], dzpr[j], dzpi[j]) * w
        return [
            phi2 * jac_dA, (dzp2 * 4) * jac_dxdy, u7_sq * jac_dA,
            (q2s * inv_rho) * jac_dxdy, (cpr * (-8)) * jac_dxdy, (cmr * (-8)) * jac_dxdy
        ], q2_rho2

    for i in range(N_quad):
        s0 = (iv.mpf(i) + iv.mpf("0.5")) / N_quad
        sb = iv.mpf([i, i + 1]) / N_quad
        for j in range(N_quad):
            v0 = (iv.mpf(j) + iv.mpf("0.5")) / N_quad
            vb = iv.mpf([j, j + 1]) / N_quad
            im, qm = eval_sv(Jet2(s0, iv.mpf(1), iv.mpf(0)), Jet2(v0, iv.mpf(0), iv.mpf(1)))
            ib, qb = eval_sv(Jet2(sb, iv.mpf(1), iv.mpf(0)), Jet2(vb, iv.mpf(0), iv.mpf(1)))
            for k in range(6):
                totals[k] += area_box * (im[k].c00 + err_s * ib[k].c20 + err_v * ib[k].c02 + err_uv * ib[k].c11)
            qe = qm.c00 + qm.c10 * U + qm.c01 * V + qb.c20 * U2 + qb.c11 * UV + qb.c02 * V2
            if qe.b > q2_max.b:
                q2_max = iv.mpf(qe.b)
    for k in range(6):
        ck = c99_data[f"tot_{k}"]
        pk = totals[k]
        assert ck.a <= pk.b and pk.a <= ck.b, f"C99 vs mpmath.iv mismatch on tot_{k}: C99={ck} vs py={pk}"
    if c99_same_grid is not None:
        # Version 2: the C certifier is also run on the SAME N_quad x N_quad grid. Both programs apply the same cell rule
        # (including the mixed-term enclosure), so their enclosures must agree to within arithmetic rounding.
        # An overlap test alone would not detect a missing mixed term (its effect is below the width of the coarse grid).
        for k in range(6):
            ck = c99_same_grid[f"tot_{k}"]
            pk = totals[k]
            tol = MIXED_TERM_CHECK_TOL * (pk.b - pk.a).b
            assert abs(ck.a - pk.a).b < tol and abs(ck.b - pk.b).b < tol, \
                f"mixed-term cross-check failed on tot_{k}: C99 (same grid)={ck} vs py={pk}"
    assert c99_data["Q2_rho2_max"].b > 0 and c99_data["Q2_rho2_max"].b <= q2_max.b * 1.1


# =============================================================================
# 5. Certificate Loader (Strict Mod-7 D_7 Congruences) & C99 Driver
# =============================================================================

def load_cert_iv(cert_path, mutate=None):
    with open(cert_path) as f:
        cert = json.load(f)
    if mutate == "corrupt_D7_mode":
        cert["rep8p"]["modes"][0][2] = 1
    elif mutate == "corrupt_lam1":
        cert["rep8p"]["lam"] = "2.69"
    elif mutate == "corrupt_lam2":
        cert["rep7p"]["lam"] = "6.64"
    elif mutate == "corrupt_8p_coeff":
        cert["rep8p"]["coeffs"][1] = "0.5"
    elif mutate == "corrupt_Q_coeff":
        cert["Q_plus"]["coeffs"][0] = "0.035"

    M_ang = int(cert["M_ang"])
    N_Q = int(cert["N_Q"])
    # Strict mod-7 D_7-equivariance congruence assertions on ALL untrusted witness modes:
    assert len(cert["rep8p"]["modes"]) == len(cert["rep8p"]["coeffs"]) > 0
    for kind, pos, m, sgn in cert["rep8p"]["modes"]:
        assert isinstance(m, int) and 0 <= m <= M_ang
        if kind == "cos0":
            assert pos in (0, 1) and m % 7 == 0 and sgn == 1, f"D7 congruence failed: rep8p.cos0 ({pos},{m},{sgn})"
        elif kind == "pair":
            assert pos in (2, 4, 6), f"D7 pos failed: rep8p.pair ({pos})"
            k = pos // 2
            assert m >= 1 and ((m % 7 == k and sgn == 1) or (m % 7 == 7 - k and sgn == -1)), "D7 congruence failed: rep8p.pair"
        else:
            raise AssertionError(f"Invalid mode kind: {kind}")

    assert len(cert["rep7p"]["modes"]) == len(cert["rep7p"]["coeffs"]) > 0
    for kind, pos, m, sgn in cert["rep7p"]["modes"]:
        assert isinstance(m, int) and 0 <= m <= M_ang
        if kind == "cos0":
            assert pos == 0 and m % 7 == 0 and sgn == 1, f"D7 congruence failed: rep7p.cos0 ({pos},{m},{sgn})"
        elif kind == "pair":
            assert pos in (1, 3, 5), f"D7 pos failed: rep7p.pair ({pos})"
            k = (pos + 1) // 2
            assert m >= 1 and ((m % 7 == k and sgn == 1) or (m % 7 == 7 - k and sgn == -1)), "D7 congruence failed: rep7p.pair"
        else:
            raise AssertionError(f"Invalid mode kind: {kind}")

    assert len(cert["Q_plus"]["modes"]) == len(cert["Q_plus"]["coeffs"]) > 0
    for pos, n, sgn in cert["Q_plus"]["modes"]:
        assert isinstance(n, int) and 0 <= n <= N_Q and pos in (0, 2, 4)
        k = pos // 2 + 1
        r = (n + 2) % 7
        assert (r == k and sgn == -1) or (r == 7 - k and sgn == 1), f"D7 congruence failed: Q_plus ({pos},{n},{sgn})"

    cert_raw = json.loads(json.dumps(cert))
    cert["rep8p"]["lam_iv"] = iv_from_str(cert["rep8p"]["lam"])
    cert["rep8p"]["coeffs_iv"] = [iv_from_str(s) for s in cert["rep8p"]["coeffs"]]
    cert["rep7p"]["lam_iv"] = iv_from_str(cert["rep7p"]["lam"])
    cert["rep7p"]["coeffs_iv"] = [iv_from_str(s) for s in cert["rep7p"]["coeffs"]]
    cert["Q_plus"]["coeffs_iv"] = [iv_from_str(s) for s in cert["Q_plus"]["coeffs"]]
    cert["tau_in_iv"] = iv_from_str(cert["tau_in"])
    cert["tau_out_iv"] = iv_from_str(cert["tau_out"])
    return cert, cert_raw


def tensor_to_symmetric_terms(W):
    """Pack ALL 216 (a, i <= j) entries of symmetric W[a][i][j] with weight (1 if i==j else 2)*W[a][i][j] (ZERO entries dropped!)."""
    terms = []
    for a in range(6):
        for i in range(8):
            for j in range(i, 8):
                w = W[a][i][j] if i == j else (2 * W[a][i][j])
                terms.append((a, i, j, w))
    return terms


def write_cert_txt(cert_raw, wp_terms, wm_terms, txt_path):
    lines = [f"{cert_raw['M_ang']} {cert_raw['N_rad']} {cert_raw['N_Q']} {cert_raw['tau_in']} {cert_raw['tau_out']}"]
    for key in ("rep8p", "rep7p"):
        modes = cert_raw[key]["modes"]
        coeffs = cert_raw[key]["coeffs"]
        lines.append(f"{cert_raw[key]['lam']} {len(modes)}")
        for (kind, pos, m, sgn), c in zip(modes, coeffs):
            k_id = 0 if kind == "cos0" else 1
            lines.append(f"{k_id} {pos} {m} {sgn} {c}")
    q_modes = cert_raw["Q_plus"]["modes"]
    q_coeffs = cert_raw["Q_plus"]["coeffs"]
    lines.append(str(len(q_modes)))
    for (pos, n, sgn), c in zip(q_modes, q_coeffs):
        lines.append(f"{pos} {n} {sgn} {c}")
    for tlist in (wp_terms, wm_terms):
        lines.append(str(len(tlist)))
        for (a, i, j, w) in tlist:
            lo, hi = iv_to_i128_bounds(w, shift=56)
            lines.append(f"{a} {i} {j} {lo} {hi}")
    with open(txt_path, "w") as f:
        f.write("\n".join(lines) + "\n")


def build_mutant_binary_no_mixed_term(tmpdir):
    """Version 2 mutation test: compile a copy of the C certifier with the mixed-term enclosure set to [0,0]."""
    here = os.path.dirname(os.path.abspath(__file__))
    src = open(os.path.join(here, "certify_klein_core.c")).read()
    old = "Iv err_uv = iv_make(-err_uv_half.hi, err_uv_half.hi);"
    assert src.count(old) == 1, "mixed-term line not found in certify_klein_core.c"
    mpath = os.path.join(tmpdir, "mutant.c")
    with open(mpath, "w") as f:
        f.write(src.replace(old, "Iv err_uv = iv_make(0, 0);"))
    bpath = os.path.join(tmpdir, "mutant_bin")
    subprocess.check_call(["clang", "-O3", "-std=c99", "-Wall", "-Wextra", "-Werror", "-Wno-unused-variable", mpath, "-o", bpath])
    return bpath


def run_c99_core(cert_raw, wp_terms, wm_terms, N_pou, N_ov_x, N_ov_y, N_quad, bin_override=None):
    here = os.path.dirname(os.path.abspath(__file__))
    bin_path = os.path.join(here, "certify_klein_core")
    src_path = os.path.join(here, "certify_klein_core.c")
    if bin_override is not None:
        bin_path = bin_override
    elif not os.path.exists(bin_path) or os.path.getmtime(src_path) > os.path.getmtime(bin_path):
        subprocess.check_call(["clang", "-O3", "-std=c99", "-Wall", "-Wextra", "-Werror", src_path, "-o", bin_path])
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as tf:
        txt_path = tf.name
    try:
        write_cert_txt(cert_raw, wp_terms, wm_terms, txt_path)
        out = subprocess.check_output(
            [bin_path, txt_path, str(N_pou), str(N_ov_x), str(N_ov_y), str(N_quad)],
            text=True,
        )
    finally:
        if os.path.exists(txt_path):
            os.remove(txt_path)
    data = json.loads(out)
    S = iv.mpf(1 << int(data["shift"]))
    parsed = {"ov_box_count": int(data["ov_box_count"])}
    for k, v in data.items():
        if isinstance(v, list) and len(v) == 2:
            lo = iv.mpf(int(v[0])) / S
            hi = iv.mpf(int(v[1])) / S
            parsed[k] = iv.mpf([lo.a, hi.b])
    return parsed


# =============================================================================
# 6. Full Verification Pipeline (Theorems 1 through 5)
# =============================================================================

def run_full_verification(cert_path, thm1=None, N_pou=80, N_ov_x=140, N_ov_y=170, N_quad=36, N_I=4000,
                          mutate=None, do_spot_check=True, cached_c99=None, verbose=True):
    t_start = time.time()
    if thm1 is None:
        thm1 = verify_theorem1_exact_algebra()

    cert, cert_raw = load_cert_iv(cert_path, mutate=mutate)
    N_rad = cert["N_rad"]
    tau_in = cert["tau_in_iv"]
    tau_out = cert["tau_out_iv"]
    t_max = iv.sqrt(tau_out)
    geom = thm1["geom"]

    # Analytic covering radii & 7-gon 1-ring isolation checks in mpmath.iv:
    c_pi7, s_pi7, t_pi7 = geom["c_pi7"], geom["s_pi7"], geom["t_pi7"]
    a_hyp = iv_acosh(1 / (2 * s_pi7))
    c_cov = iv_acosh(1 / (t_pi7 * iv.sqrt(3)))
    b_half = iv_acosh((2 * c_pi7) / iv.sqrt(3))
    d_v1 = c_cov + 2 * b_half
    ch_v2 = iv_cosh(d_v1) * iv_cosh(2 * b_half) + iv.mpf("0.5") * iv_sinh(d_v1) * iv_sinh(2 * b_half)
    d_v2 = iv_acosh(ch_v2)
    th_m24 = (iv_sinh(d_v2) / iv_cosh(d_v2)) * c_pi7
    d_m24 = iv.log((1 + th_m24) / (1 - th_m24)) / 2
    r_out = iv.log((1 + t_max) / (1 - t_max))
    r_inj = iv_acosh(thm1["t_sys"] / 2)
    r0_cmv = iv.mpf(3) / 20
    assert r_out.b < r_inj.a, "R_out must be < inj(X_3)!"
    assert (d_v1 + a_hyp).a > (2 * r_out).b, "7-gon 1-ring isolation (edges 1-2, 4-5) failed!"
    assert (d_m24 + a_hyp).a > (2 * r_out).b, "7-gon 1-ring isolation (edges 2-3, 3-4) failed!"
    assert (c_cov + r0_cmv).b < r_out.a, "B(x, 3/20) must stay inside B(0, R_out)!"

    wp_terms = tensor_to_symmetric_terms(thm1["W_plus"])
    wm_terms = tensor_to_symmetric_terms(thm1["W_minus"])
    a_8p = [radial_poly_iv(cert["rep8p"]["lam_iv"], md[2], N_rad) for md in cert["rep8p"]["modes"]]
    a_7p = [radial_poly_iv(cert["rep7p"]["lam_iv"], md[2], N_rad) for md in cert["rep7p"]["modes"]]

    # --- Run Pure-Integer C99 Core ---
    t1 = time.time()
    if cached_c99 is not None:
        c99 = dict(cached_c99)
        dt_c99 = 0.0
    else:
        c99 = run_c99_core(cert_raw, wp_terms, wm_terms, N_pou=N_pou, N_ov_x=N_ov_x, N_ov_y=N_ov_y, N_quad=N_quad)
        dt_c99 = time.time() - t1

    # Confirm C99's bisected eta agrees with Python's:
    assert c99["eta"].a <= thm1["eta1"].b and thm1["eta1"].a <= c99["eta"].b
    assert c99["max_tau0"].b < tau_in.a, f"Covering failed: max tau0 = {fmt_hi(c99['max_tau0'])} >= {fmt_lo(tau_in)}"
    assert c99["min_tau_other"].a > tau_out.b, f"3-chart isolation failed: min tau_other = {fmt_lo(c99['min_tau_other'])} <= {fmt_hi(tau_out)}"

    if do_spot_check or mutate == "mixed_term_removed":
        ts = time.time()
        # Version 2: also run the C certifier on the 6x6 grid used by the Python cross-check (same cell rule, same grid).
        with tempfile.TemporaryDirectory() as td:
            mbin = build_mutant_binary_no_mixed_term(td) if mutate == "mixed_term_removed" else None
            c99_n6 = run_c99_core(cert_raw, wp_terms, wm_terms, N_pou=N_pou, N_ov_x=N_ov_x, N_ov_y=N_ov_y, N_quad=6, bin_override=mbin)
            cross_check_c99_vs_mpmath(cert, geom, a_8p, a_7p, wp_terms, wm_terms, c99, N_quad=6, c99_same_grid=c99_n6)
        if verbose:
            print(f"\n[Cross-Check] Independent Python mpmath.iv Jet2 check matched C99 6/6 integrals + Q2_rho2_max (overlap on the 36x36 grid, agreement of the endpoints to {MIXED_TERM_CHECK_TOL:g} of the interval width on the same 6x6 grid) ({time.time()-ts:.2f}s)!")

    grad_chi_sum = c99["grad_chi_sum"]
    lap_chi_sum = c99["lap_chi_sum"]
    dD1, dgD1 = c99["dD1"], c99["dgD1"]
    dD2, dgD2 = c99["dD2"], c99["dgD2"]
    dmu_ov = c99["dmu_ov"]
    totals = [c99[f"tot_{k}"] for k in range(6)]
    if mutate == "zero_cp":
        totals[4] = iv.mpf(0)
    elif mutate == "zero_cm":
        totals[5] = iv.mpf(0)
    q2_rho2_max = c99["Q2_rho2_max"]

    if verbose:
        print(f"\n=== THEOREM 2: Quasimodes & Zero-Enumeration Heat-Kernel Completeness (C99 i128 + mpmath.iv) ===")
        print(f"  [7-gon 1-Ring Isolation] R_out <= {fmt_hi(r_out, 7)} < r_inj >= {fmt_lo(r_inj, 7)}, "
              f"2*R_out <= {fmt_hi(2 * r_out, 7)} < min(d_v1+a={fmt_lo(d_v1 + a_hyp, 7)}, d_m24+a={fmt_lo(d_m24 + a_hyp, 7)}), "
              f"c_cov+3/20 <= {fmt_hi(c_cov + r0_cmv, 7)} < R_out")
        print(f"  [C99 Integer-Only Core ({dt_c99:.2f}s): N_pou={N_pou}, L_+={c99['ov_box_count']} boxes, N_quad={N_quad}x{N_quad}]")
        print(f"    max tau(T,0) <= {fmt_hi(c99['max_tau0'], 7)} < {fmt_lo(tau_in, 4)}, "
              f"min tau(T,other) >= {fmt_lo(c99['min_tau_other'], 7)} > {fmt_hi(tau_out, 4)}")
        print(f"    ||grad chi1||+||grad chi2|| <= {fmt_hi(grad_chi_sum, 6)}, "
              f"||Delta chi1||+||Delta chi2|| <= {fmt_hi(lap_chi_sum, 6)}")
        print(f"    rep8p: ||D||_inf <= {fmt_hi(dD1, 5)}, ||grad D||_inf <= {fmt_hi(dgD1, 5)}")
        print(f"    rep7p: ||D||_inf <= {fmt_hi(dD2, 5)}, ||grad D||_inf <= {fmt_hi(dgD2, 5)}")
        print(f"    Q_+:   ||mu_ov||_inf <= {fmt_hi(dmu_ov, 5)}")

    # Exact 2-monomial polynomial Laplacian residuals on B(0, sqrt(tau_out)):
    dpoly1 = poly_laplacian_residual_bound(cert["rep8p"]["modes"], cert["rep8p"]["coeffs_iv"], a_8p, N_rad, t_max, 8)
    dpoly2 = poly_laplacian_residual_bound(cert["rep7p"]["modes"], cert["rep7p"]["coeffs_iv"], a_7p, N_rad, t_max, 7)

    # Per-component L^2 norms of local polynomials (Area(X_3) = 8*pi!):
    norm_phi0 = iv.sqrt(totals[0] / 8)
    dir_phi0 = totals[1] / 8
    norm_u70 = iv.sqrt(totals[2] / 7)
    norm_Q0 = iv.sqrt(totals[3] / 6)

    def quasimode_eps(dpoly, dD, dgD, norm0, dim_d):
        dn = iv.sqrt(8 * iv.pi / dim_d) * dD
        norm_tilde_lo = iv.mpf((norm0 - dn).a)
        assert norm_tilde_lo > 0, "Glued norm lower bound nonpositive!"
        dres_inf = dpoly + lap_chi_sum * dD + 2 * grad_chi_sum * dgD
        eps = iv.mpf((iv.sqrt(8 * iv.pi / dim_d) * dres_inf / norm_tilde_lo).b)
        return eps, norm_tilde_lo

    eps1, n1_lo = quasimode_eps(dpoly1, dD1, dgD1, norm_phi0, 8)
    eps2, n2_lo = quasimode_eps(dpoly2, dD2, dgD2, norm_u70, 7)

    lam1_encl = iv.mpf([(cert["rep8p"]["lam_iv"] - eps1).a, (cert["rep8p"]["lam_iv"] + eps1).b])
    lam2_encl = iv.mpf([(cert["rep7p"]["lam_iv"] - eps2).a, (cert["rep7p"]["lam_iv"] + eps2).b])
    assert eps1.b < 1e-2, f"rep8p quasimode residual too large: {fmt_hi(eps1, 6)}"
    assert eps2.b < 1e-2, f"rep7p quasimode residual too large: {fmt_hi(eps2, 6)}"

    # Zero-enumeration ball-packing heat-kernel trace at t = 9/20 = 0.45:
    r_inj_use = iv.mpf("1.35") if mutate == "weaken_systole" else r_inj
    ht = certify_heat_trace_completeness_klein(iv.mpf(lam1_encl.b), iv.mpf(lam2_encl.b), r_inj_use, N_I=N_I)
    assert ht["lam_other_lo"].a > lam1_encl.b + iv.mpf("1.5"), (
        f"Heat trace failed to isolate lam1: {fmt_lo(ht['lam_other_lo'], 6)} <= {fmt_hi(lam1_encl, 6)} + 1.5"
    )

    # Certified spectral gap separating lambda_1 from ALL of sigma(Delta) \ {0, lambda_1}:
    lam_next_lo = iv.mpf(min(lam2_encl.a, ht["lam_other_lo"].a))
    d_gap = iv.mpf((lam_next_lo - cert["rep8p"]["lam_iv"].b))
    assert d_gap.a > 1.5, f"Spectral gap too small: {fmt_lo(d_gap, 6)}"

    # Certified L^2 and H^1 eigenfunction errors ||phi_i - Phi_{0,i}^norm||:
    s_proj = iv.mpf((eps1 / d_gap).b)
    err_phi_L2_spec = iv.mpf((iv.sqrt(2) * s_proj).b)
    err_phi_H1_spec = iv.mpf(iv.sqrt(lam1_encl.b * (s_proj**4) + (lam_next_lo / (d_gap * d_gap)) * (eps1 * eps1)).b)
    dn1 = iv.sqrt(8 * iv.pi / 8) * dD1
    dgrad_glue1 = grad_chi_sum * dD1 + dgD1
    norm_grad_phi0_norm = iv.sqrt(dir_phi0) / norm_phi0
    err_phi_L2_glue = iv.mpf((2 * dn1 / n1_lo).b)
    err_phi_H1_glue = iv.mpf(((iv.sqrt(8 * iv.pi / 8) * dgrad_glue1 + dn1 * norm_grad_phi0_norm) / n1_lo).b)
    Delta0_phi = iv.mpf((err_phi_L2_spec + err_phi_L2_glue).b)
    Delta1_phi = iv.mpf((err_phi_H1_spec + err_phi_H1_glue).b)

    if verbose:
        print(f"  [Quasimodes] eps1 <= {fmt_hi(eps1, 5)}, eps2 <= {fmt_hi(eps2, 5)}")
        print(f"  [Heat Trace t=0.45] tr <= {fmt_hi(ht['tr_upper'], 8)}, known(1+8+7) >= {fmt_lo(ht['known_lo'], 8)}, "
              f"lam_other > {fmt_lo(ht['lam_other_lo'], 6)} >> lam1!")
        print(f"  [THEOREM 2 PASSED] Exact m1 = 8 (8+), lam1 in [{fmt_lo(lam1_encl, 9)}, {fmt_hi(lam1_encl, 9)}], "
              f"lam2(7+) in [{fmt_lo(lam2_encl, 9)}, {fmt_hi(lam2_encl, 9)}], "
              f"lam_next >= {fmt_lo(lam_next_lo, 7)}, Delta0_phi <= {fmt_hi(Delta0_phi, 5)}, Delta1_phi <= {fmt_hi(Delta1_phi, 5)}")

    # --- THEOREM 3: Certified O(6)-Invariant L^infty(X_3; C^6) Holomorphic Quadratic Differentials Q_+ & Q_- ---
    eps_dbar = iv.mpf((iv.sqrt(8 * iv.pi) / 2 * grad_chi_sum * dmu_ov).b)
    err_q_L2_bochner = iv.mpf((iv.sqrt(2) * eps_dbar).b)
    R0 = (iv.exp(r0_cmv) - 1) / (iv.exp(r0_cmv) + 1)
    area_r0 = 2 * iv.pi * (iv_cosh(r0_cmv) - 1)
    C_cmv = 1 / (2 * iv.sqrt(iv.pi) * R0 * (1 - R0 * R0))
    err_mu_unnorm = iv.mpf((C_cmv * (iv.sqrt(area_r0) * dmu_ov + err_q_L2_bochner)).b)
    dnorm_Q = iv.mpf(((err_q_L2_bochner + iv.sqrt(8 * iv.pi) * dmu_ov) / iv.sqrt(6)).b)
    norm_Q_exact = iv.mpf([(norm_Q0 - dnorm_Q).a, (norm_Q0 + dnorm_Q).b])
    assert norm_Q_exact.a > 0, "Exact Q_+ norm lower bound nonpositive!"
    mu0_max_unnorm = iv.sqrt(iv.mpf(q2_rho2_max.b))
    Delta_mu = iv.mpf(((err_mu_unnorm + mu0_max_unnorm * dnorm_Q / norm_Q0.a) / norm_Q_exact.a).b)
    mu_exact_max = iv.mpf((mu0_max_unnorm / norm_Q0.a + Delta_mu).b)
    assert Delta_mu.b < 1e-2, f"Holomorphic Q_+ L^inf error too large: {fmt_hi(Delta_mu, 6)}"
    if verbose:
        print(f"\n=== THEOREM 3: Certified L^infty(X_3; C^6) Holomorphic Quadratic Differentials Q_+ (6+) & Q_- (6-) ===")
        print(f"  ||L_2 q_hat||_{{K^1(C^6)}} <= {fmt_hi(eps_dbar, 5)}, ||q_hat - q^+||_{{K^2(C^6)}} <= {fmt_hi(err_q_L2_bochner, 5)}")
        print(f"  [THEOREM 3 PASSED] ||mu_exact - mu_poly||_{{L^inf(X_3\\d; C^6)}} <= {fmt_hi(Delta_mu, 5)}, ||mu_exact||_{{L^inf(X_3; C^6)}} <= {fmt_hi(mu_exact_max, 6)}")

    # --- THEOREM 4: Certified Full 12D First-Order Conical Splitting c_+^AB != 0 AND c_-^AB != 0 ---
    grad_phi_exact_hi = iv.sqrt(iv.mpf(lam1_encl.b))
    grad_phi0_hi = iv.mpf((iv.sqrt(dir_phi0) / norm_phi0).b)
    mu0_norm_inf = iv.mpf((mu0_max_unnorm / norm_Q0.a).b)
    E_entry = iv.mpf((2 * Delta_mu * (grad_phi_exact_hi ** 2)
                      + 2 * mu0_norm_inf * Delta1_phi * (grad_phi_exact_hi + grad_phi0_hi)).b)

    denom_int = norm_Q0 * norm_phi0 * norm_phi0
    Ip_poly = totals[4] / denom_int
    Im_poly = totals[5] / denom_int
    err_Ip = iv.mpf((thm1["l1_wp"] * E_entry).b)
    err_Im = iv.mpf((thm1["l1_wm"] * E_entry).b)
    Ip_exact = iv.mpf([(Ip_poly - err_Ip).a, (Ip_poly + err_Ip).b])
    Im_exact = iv.mpf([(Im_poly - err_Im).a, (Im_poly + err_Im).b])

    # |c_sigma^AB| = |<M^sigma, W^sigma>_F| / (sqrt(6) * ||W^sigma||_F)!
    cp_signed = Ip_exact / (iv.sqrt(6) * thm1["norm_wp"])
    cm_signed = Im_exact / (iv.sqrt(6) * thm1["norm_wm"])
    cp_abs_lo = iv.mpf(max(iv.mpf(0).a, cp_signed.a, (-cp_signed).a))
    cp_abs_hi = iv_abs_max(cp_signed)
    cm_abs_lo = iv.mpf(max(iv.mpf(0).a, cm_signed.a, (-cm_signed).a))
    cm_abs_hi = iv_abs_max(cm_signed)

    assert cp_abs_lo.a > 0.80, f"THEOREM 4 FAILED (Q_+): |c_+^AB| in [{fmt_lo(cp_abs_lo, 6)}, {fmt_hi(cp_abs_hi, 6)}] not > 0.80!"
    assert cm_abs_lo.a > 1.90, f"THEOREM 4 FAILED (Q_-): |c_-^AB| in [{fmt_lo(cm_abs_lo, 6)}, {fmt_hi(cm_abs_hi, 6)}] not > 1.90!"
    c_cone_lo = iv.mpf((min(cp_abs_lo.a, cm_abs_lo.a) / iv.sqrt(56)).a)
    assert c_cone_lo.a > 0.10, f"THEOREM 5 FAILED: conical slope {fmt_lo(c_cone_lo, 6)} not > 0.10!"

    if verbose:
        print(f"\n=== THEOREM 4: Certified Full 12D First-Order Conical Splitting (c_+^AB != 0 AND c_-^AB != 0) ===")
        print(f"  E_entry <= {fmt_hi(E_entry, 5)}")
        print(f"  |c_+^AB| (Q_+ ~= 6+) in [{fmt_lo(cp_abs_lo, 9)}, {fmt_hi(cp_abs_hi, 9)}] > 0.80 > 0!")
        print(f"  |c_-^AB| (Q_- ~= 6-) in [{fmt_lo(cm_abs_lo, 9)}, {fmt_hi(cm_abs_hi, 9)}] > 1.90 > 0!")
        print(f"  [THEOREM 4 PASSED] Conical linear drop slope: lambda_min(M(v,w)) <= -{fmt_lo(c_cone_lo, 8)} * ||(v,w)|| < 0!")
        print(f"\n==========================================================================")
        print(f"THEOREM 5 (MAIN THEOREM — ALL ASSERTIONS PASSED in {time.time() - t_start:.2f}s):")
        print(f"  The Klein quartic X_3 is a STRICT FIRST-ORDER CONICAL LOCAL MAXIMUM of lambda_1 in 12D T_3!")
        print(f"  * Exact multiplicity m_1(X_3) = 8 (E_{{lambda_1}} ~= 8+)")
        print(f"  * lambda_1(X_3) in [{fmt_lo(lam1_encl, 9)}, {fmt_hi(lam1_encl, 9)}], lambda_next >= {fmt_lo(lam_next_lo, 7)}")
        print(f"  * 6+ first-order splitting: |c_+^AB| in [{fmt_lo(cp_abs_lo, 9)}, {fmt_hi(cp_abs_hi, 9)}] > 0")
        print(f"  * 6- first-order splitting: |c_-^AB| in [{fmt_lo(cm_abs_lo, 9)}, {fmt_hi(cm_abs_hi, 9)}] > 0")
        print(f"  * Strict 12D linear cone:   lambda_1(X(v,w)) <= lambda_1(X_3) - {fmt_lo(c_cone_lo, 7)}*||(v,w)|| + O(||(v,w)||^2)")
        print(f"==========================================================================")

    return {"thm1": thm1, "c99": c99, "lam1": lam1_encl, "lam2": lam2_encl,
            "cp": (cp_abs_lo, cp_abs_hi), "cm": (cm_abs_lo, cm_abs_hi), "c_cone_lo": c_cone_lo}


def run_mutation_tests(cert_path, thm1, clean_c99):
    print("\n=== RUNNING 9 ADVERSARIAL MUTATION TESTS (EACH HITTING ITS TARGET THEOREM) ===")
    mutations = [
        ("corrupt_D7_mode",  "Injected non-D7 mode m=1 in rep8p.cos0", True,  "D7 congruence failed"),
        ("corrupt_lam1",     "Corrupted lambda_1 = 2.69",              False, "rep8p quasimode residual"),
        ("corrupt_lam2",     "Corrupted lambda_2 = 6.64",              False, "rep7p quasimode residual"),
        ("corrupt_8p_coeff", "Corrupted rep8p polynomial coefficient", False, "rep8p quasimode residual"),
        ("corrupt_Q_coeff",  "Corrupted Q_+ leading coeff (+0.0008)",  False, "Holomorphic Q_+"),
        ("weaken_systole",   "Weakened systole r_inj = 1.35",          True,  "Heat trace failed"),
        ("zero_cp",          "Zeroed 6+ splitting integral",           True,  "THEOREM 4 FAILED (Q_+)"),
        ("zero_cm",          "Zeroed 6- splitting integral",           True,  "THEOREM 4 FAILED (Q_-)"),
        ("mixed_term_removed", "C certifier without the mixed-term enclosure", True, "mixed-term cross-check failed"),
    ]
    for mut_key, desc, reuse_c99, expected_substr in mutations:
        caught = False
        reason = ""
        try:
            run_full_verification(
                cert_path, thm1=thm1, N_pou=80, N_ov_x=140, N_ov_y=170, N_quad=20, N_I=1500,
                mutate=mut_key, do_spot_check=False,
                cached_c99=(clean_c99 if reuse_c99 else None), verbose=False
            )
        except AssertionError as e:
            caught = True
            reason = str(e)
        assert caught, f"MUTATION TEST FAILED: {mut_key} ({desc}) was NOT caught!"
        assert expected_substr in reason, f"Mutation {mut_key} caught wrong assertion: expected '{expected_substr}', got '{reason}'"
        print(f"  [PASS] {mut_key:18s} ({desc}) -> CAUGHT: {reason}")
    print(f"ALL {len(mutations)}/{len(mutations)} TARGETED MUTATION TESTS PASSED!")


def main():
    parser = argparse.ArgumentParser(description="Rigorous interval verifier for Klein quartic strict local maximality in T_3.")
    parser.add_argument("--mutation-test", action="store_true", help="Also run 9 targeted adversarial mutation tests.")
    parser.add_argument("--cert", default=os.path.join(os.path.dirname(__file__), "klein_certificates.json"))
    args = parser.parse_args()

    res = run_full_verification(args.cert, verbose=True)
    if args.mutation_test:
        run_mutation_tests(args.cert, res["thm1"], res["c99"])


if __name__ == "__main__":
    main()
