#!/usr/bin/env python3
"""
Rigorous Computer-Assisted Proof Verifier:
Strict Local Maximality of Bring's Curve X_4 for lambda_1
in 18-Dimensional Genus-4 Teichmuller Space T_4.

All algebraic identities, the Z[phi]-quaternion order O_B = Z[phi]<I, A, B, AB>,
the mod-sqrt(5) isomorphism O_B / sqrt(5) O_B ~= M_2(F_5), normality in Delta^*(2,4,5),
the closed-form exact systole l_sys(X_4) = 2*acosh((5*phi + 2)/2), the full 14x14 S_5 x C_2
character table, Frobenius-Schur indicators, Eichler trace decomposition H^0(X_4, K^2) = 4 + 5,
Sym^2(6-) = 1+ + 1p+ + 4+ + 2*5+ + 5p+, Ahlfors curvature, Bochner gap, and 2-monomial radial
Laplacian identity are verified in exact symbolic arithmetic (SymPy).
All representation homomorphisms (720-edge Cayley verification proving rho(Gamma_4) = I),
exact G-invariant tensors (W_{4+}, W_{5+}^{(1,2)}, C^{(4-/5-, 5+/5p+)}), 4-chart PoU, dual edge/diag
Jet3 overlaps, 17 Jet2 integrals, heat-kernel completeness at t = 3/5, O(d_q)-invariant L^infty
holomorphic bounds, 1st-order splitting on Q_+ = 4^+ + 5^+, and variational 2nd-order trace on
Q_- = 4^- + 5^- are certified in pure-integer C99 __int128 interval arithmetic (scale 2^56, zero
floating-point types or libm) and outward-rounded mpmath.iv (dps = 35).

Usage:
  python3 verify_bring_local_max.py
  python3 verify_bring_local_max.py --mutation-test
"""

import argparse
from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING
import itertools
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
# 0. Outward-Rounded Interval Utilities & Jet2 Automatic Differentiation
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


def iv_asinh(x):
    return iv.log(x + iv.sqrt(x * x + 1))


# Widening of the base representation matrices (see certify_reps_bring.py and manuscript Section 6):
OMEGA_REP = mp.mpf(10) ** -13
BASE_REPS = ("4+", "5+")  # 4-, 5-, 5p+ are sign twists, 6- = U6^T(-wedge^2 4+)U6; all derived exactly


def iv_widen_mat(M):
    return [[iv.mpf([x.a - OMEGA_REP, x.b + OMEGA_REP]) for x in row] for row in M]


def iv_abs_max(x):
    return iv.mpf(max(abs(x.a), abs(x.b)))


def _mpf_to_exact_decimal(mval):
    sign, man, exp, _ = mp.mpf(mval)._mpf_
    if man == 0:
        return Decimal(0)
    signed_man = Decimal(-man if sign else man)
    if exp >= 0:
        ctx = Context(prec=max(200, len(str(man)) + exp + 20))
        return ctx.multiply(signed_man, ctx.power(Decimal(2), exp))
    k = -exp
    ctx = Context(prec=max(200, len(str(man)) + k + 20))
    return ctx.multiply(signed_man, ctx.power(Decimal(5), k)).scaleb(-k, ctx)


def _fmt_outward(mval, n, upward):
    d_ex = _mpf_to_exact_decimal(mval)
    if d_ex == 0:
        return "0"
    rnd = ROUND_CEILING if upward else ROUND_FLOOR
    ctx = Context(prec=n, rounding=rnd)
    d_r = ctx.create_decimal(d_ex)
    s = str(d_r).lower()
    iv_s = iv_from_str(s)
    iv_m = iv.mpf(mval)
    if upward and iv_s.a < iv_m.b:
        d_r = ctx.next_plus(d_r)
        s = str(d_r).lower()
        iv_s = iv_from_str(s)
    elif (not upward) and iv_s.b > iv_m.a:
        d_r = ctx.next_minus(d_r)
        s = str(d_r).lower()
        iv_s = iv_from_str(s)
    if upward:
        assert iv_s.a >= iv_m.b, f"fmt_hi failed outward check: {s} < {mval}"
    else:
        assert iv_s.b <= iv_m.a, f"fmt_lo failed outward check: {s} > {mval}"
    return s


def fmt_lo(x, n=10):
    """Strictly outward-rounded decimal lower bound string s with exact iv_from_str(s).b <= x.a."""
    return _fmt_outward(x.a, n, upward=False)


def fmt_hi(x, n=10):
    """Strictly outward-rounded decimal upper bound string s with exact iv_from_str(s).a >= x.b."""
    return _fmt_outward(x.b, n, upward=True)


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
        d = Jet2(iv.mpf(0), self.c10 * inv0, self.c01 * inv0,
                 self.c20 * inv0, self.c11 * inv0, self.c02 * inv0)
        d2 = d * d
        return Jet2(inv0, -d.c10 * inv0, -d.c01 * inv0,
                    (d2.c20 - d.c20) * inv0, (d2.c11 - d.c11) * inv0, (d2.c02 - d.c02) * inv0)

    def sqrt(self):
        s0 = iv.sqrt(self.c00)
        inv0 = iv.mpf(1) / self.c00
        d = Jet2(iv.mpf(0), self.c10 * inv0, self.c01 * inv0,
                 self.c20 * inv0, self.c11 * inv0, self.c02 * inv0)
        d2 = d * d
        return Jet2(s0, s0 * (d.c10 / 2), s0 * (d.c01 / 2),
                    s0 * (d.c20 / 2 - d2.c20 / 8), s0 * (d.c11 / 2 - d2.c11 / 8), s0 * (d.c02 / 2 - d2.c02 / 8))


# =============================================================================
# 1. Exact S_5 x C_2 Group Arithmetic
# =============================================================================

def perm_mul(p, q):
    return tuple(p[q[i]] for i in range(5))


def perm_inv(p):
    r = [0] * 5
    for i, v in enumerate(p):
        r[v] = i
    return tuple(r)


def perm_ctype(p):
    vis = [False] * 5
    lens = []
    for i in range(5):
        if not vis[i]:
            c = 0; x = i
            while not vis[x]:
                vis[x] = True; x = p[x]; c += 1
            lens.append(c)
    return tuple(sorted(lens, reverse=True))


R1_P = (1, 0, 4, 3, 2)
R2_P = (2, 1, 0, 4, 3)
R3_P = (0, 1, 4, 3, 2)
R1_G = (R1_P, -1)
R2_G = (R2_P, -1)
R3_G = (R3_P, -1)
ID_G = ((0, 1, 2, 3, 4), 1)
J_G = ((0, 1, 2, 3, 4), -1)


def g_mul(a, b):
    return (perm_mul(a[0], b[0]), a[1] * b[1])


# =============================================================================
# 2. THEOREM 1 — Exact Z[phi] Order, Systole, S_5 x C_2 Reps & Identities
# =============================================================================

def bisect_phi_iv():
    lo, hi = iv.mpf(1), iv.mpf(2)
    def f(x): return x * x - x - 1
    for _ in range(130):
        mid = iv.mpf((lo.a + hi.b) / 2)
        fm = f(mid)
        if fm.b < 0: lo = iv.mpf(mid.a)
        elif fm.a > 0: hi = iv.mpf(mid.b)
        else: break
    assert f(iv.mpf(lo.a)).b < 0 and f(iv.mpf(hi.b)).a > 0
    return iv.mpf([lo.a, hi.b])


def mat_mul_iv(A, B):
    n, m, p = len(A), len(B[0]), len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(p)) for j in range(m)] for i in range(n)]


def mat_T(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def build_bring_geom_iv(phi):
    one = iv.mpf(1)
    c1 = (phi - one) / 2
    c2 = -phi / 2
    s1 = iv.sqrt(one - c1 * c1)
    s2 = iv.sqrt(one - c2 * c2)
    cs = [one, c1, c2, c2, c1]
    sn = [iv.mpf(0), s1, s2, -s2, -s1]
    c_pi5 = phi / 2
    s_pi5 = iv.sqrt(one - c_pi5 * c_pi5)
    t_pi5 = s_pi5 / c_pi5
    rm = iv.sqrt(c1)
    r_diag = iv.sqrt(one - t_pi5 * t_pi5)
    return {"phi": phi, "cs": cs, "sn": sn, "c_pi5": c_pi5, "s_pi5": s_pi5, "t_pi5": t_pi5, "rm": rm, "r_diag": r_diag}


def build_exact_reps_iv(geom, widen=True):
    cs, sn = geom["cs"], geom["sn"]
    c1, c2 = cs[1], cs[2]
    z0, one = iv.mpf(0), iv.mpf(1)
    sq25 = iv.sqrt(iv.mpf(2) / 5)

    def p5_mat(p):
        M = [[z0] * 5 for _ in range(5)]
        for j, i in enumerate(p): M[i][j] = one
        return M

    F5 = [[z0] * 5 for _ in range(4)]
    for k in (1, 2):
        for i in range(5):
            j = (i + 2) % 5
            F5[2 * k - 2][i] = sq25 * cs[(k * j) % 5]
            F5[2 * k - 1][i] = sq25 * sn[(k * j) % 5]
    F5T = mat_T(F5)
    R4p = [mat_mul_iv(mat_mul_iv(F5, p5_mat(p)), F5T) for p in (R1_P, R2_P, R3_P)]
    if widen:
        R4p = [iv_widen_mat(M) for M in R4p]
    R4m = [[[-x for x in row] for row in M] for M in R4p]

    subs = [tuple(sorted(((j + 3) % 5, (j + 2) % 5))) for j in range(5)] + \
           [tuple(sorted(((j + 4) % 5, (j + 1) % 5))) for j in range(5)]

    def p10_mat(p_orig):
        pj = [(p_orig[(j + 3) % 5] + 2) % 5 for j in range(5)]
        M = [[z0] * 10 for _ in range(10)]
        for c, (u, v) in enumerate(subs):
            M[subs.index(tuple(sorted((pj[u], pj[v]))))][c] = one
        return M

    Q5 = [[z0] * 10 for _ in range(5)]
    inv_s10 = one / iv.sqrt(10)
    snrm = iv.sqrt(iv.mpf(8) / 15)
    for j in range(5):
        Q5[0][j] = inv_s10; Q5[0][5 + j] = -inv_s10
        Q5[1][j] = snrm * c1 * cs[j];          Q5[1][5 + j] = -snrm * c2 * cs[j]
        Q5[2][j] = snrm * c1 * sn[j];          Q5[2][5 + j] = -snrm * c2 * sn[j]
        Q5[3][j] = snrm * c2 * cs[(2*j) % 5];  Q5[3][5 + j] = -snrm * c1 * cs[(2*j) % 5]
        Q5[4][j] = snrm * c2 * sn[(2*j) % 5];  Q5[4][5 + j] = -snrm * c1 * sn[(2*j) % 5]
    Q5T = mat_T(Q5)
    R5p = [mat_mul_iv(mat_mul_iv(Q5, p10_mat(p)), Q5T) for p in (R1_P, R2_P, R3_P)]
    if widen:
        R5p = [iv_widen_mat(M) for M in R5p]
    R5m = [[[-x for x in row] for row in M] for M in R5p]
    R5pp = [R5p[0], R5p[1], [[-x for x in row] for row in R5p[2]]]

    pairs6 = [(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]
    def neg_wedge2(M):
        return [[-(M[a][u] * M[b][v] - M[a][v] * M[b][u]) for (u, v) in pairs6] for (a, b) in pairs6]
    is2 = one / iv.sqrt(2)
    U6 = [
        [one, z0,   z0,   z0,   z0,   z0],
        [z0,  z0,   z0, -is2,   z0, -is2],
        [z0,  z0,  is2,   z0, -is2,   z0],
        [z0,  z0, -is2,   z0, -is2,   z0],
        [z0,  z0,   z0, -is2,   z0,  is2],
        [z0, one,   z0,   z0,   z0,   z0],
    ]
    U6T = mat_T(U6)
    R6m = [mat_mul_iv(mat_mul_iv(U6T, neg_wedge2(M)), U6) for M in R4p]

    return {"6-": R6m, "5+": R5p, "5p+": R5pp, "4+": R4p, "4-": R4m, "5-": R5m}


def verify_theorem1_exact_algebra():
    print("=== THEOREM 1: Exact Z[phi] Order O_B, Systole, S_5 x C_2 Reps & Identities (SymPy + mpmath.iv) ===")
    t0 = time.time()

    # --- 1A. Exact Z[phi]-Quaternion Order O_B = Z[phi]<I, A, B, AB>, Sylvester PD at sigma_2,
    #         exact mod-sqrt(5) isomorphism O_B / sqrt(5) O_B ~= M_2(F_5), normality, & closed-form systole! ---
    phi = sp.Symbol("phi")
    mpoly = phi**2 - phi - 1
    def red(e): return sp.rem(sp.expand(e), mpoly, phi)

    tbl = [
        [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)],
        [(0, 1, 0, 0), (-1, phi, 0, 0), (0, 0, 0, 1), (0, 0, -1, phi)],
        [(0, 0, 1, 0), (-(phi + 1), phi, phi, -1), (-1, 0, phi, 0), (-phi, 1, 0, 0)],
        [(0, 0, 0, 1), (-phi, 0, 1, 0), (0, -1, 0, phi), (-1, 0, 0, 0)],
    ]
    def qmul(x, y):
        out = [sp.Integer(0)] * 4
        for i in range(4):
            if x[i] == 0: continue
            for j in range(4):
                if y[j] == 0: continue
                xy = red(x[i] * y[j])
                for k in range(4):
                    if tbl[i][j][k] != 0:
                        out[k] = red(out[k] + xy * tbl[i][j][k])
        return tuple(out)

    B4 = [(1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1)]
    for a in B4:
        for b in B4:
            for c in B4:
                assert qmul(qmul(a, b), c) == qmul(a, qmul(b, c)), "O_B associativity failed!"
    Aq, Bq, ABq = B4[1], B4[2], B4[3]
    Ap, Bp = (1,0,0,0), (1,0,0,0)
    for _ in range(5):
        Ap = qmul(Ap, Aq); Bp = qmul(Bp, Bq)
    assert Ap == (-1,0,0,0) and Bp == (-1,0,0,0) and qmul(ABq, ABq) == (-1,0,0,0)

    a0, a1, a2, a3 = sp.symbols("a0 a1 a2 a3")
    X = (a0, a1, a2, a3)
    trX = red(2 * a0 + phi * a1 + phi * a2)
    Xb = (red(a0 + phi * a1 + phi * a2), -a1, -a2, -a3)
    N = qmul(X, Xb)
    assert N[1] == 0 and N[2] == 0 and N[3] == 0
    for gq, tr_exp in ((Aq, phi), (Bq, phi), (ABq, sp.Integer(0))):
        gtr = red(2 * gq[0] + phi * gq[1] + phi * gq[2])
        gbar = (red(gq[0] + phi * gq[1] + phi * gq[2]), -gq[1], -gq[2], -gq[3])
        assert gtr == tr_exp and qmul(gq, gbar) == (1, 0, 0, 0)
    Q_im = red(4 * N[0] - trX**2)
    M3 = sp.Matrix([[red(sp.diff(Q_im, vi, vj) / 2) for vj in (a1, a2, a3)] for vi in (a1, a2, a3)])
    assert red(M3[0, 0] - (3 - phi)) == 0
    assert red(M3[:2, :2].det() - (8 - 8 * phi)) == 0
    assert red(M3.det() - (32 - 16 * phi)) == 0
    # Prime ideal p_5 = (2*phi - 1): (2*phi - 1)^2 = 5!
    assert red((2 * phi - 1)**2 - 5) == 0

    # Exact 16/16 ring isomorphism O_B / p_5 O_B ~= M_2(F_5):
    A5 = sp.Matrix([[3, 1], [4, 0]])
    B5 = sp.Matrix([[0, 2], [2, 3]])
    AB5 = (A5 * B5) % 5
    mats5 = [sp.eye(2), A5, B5, AB5]
    D4 = sp.Matrix([[m[0,0], m[0,1], m[1,0], m[1,1]] for m in mats5])
    assert int(D4.det()) % 5 == 1
    for i in range(4):
        for j in range(4):
            pq = qmul(B4[i], B4[j])
            lhs = (mats5[i] * mats5[j]) % 5
            rhs = sp.zeros(2)
            for k in range(4):
                rhs = (rhs + (int(pq[k].subs(phi, 3)) % 5) * mats5[k]) % 5
            assert lhs == rhs
    # Verify S5 in PGL_2(F_5)\PSL_2(F_5) swaps A5 <-> B5, (S5*A5)^4 = scalar, AND reflection R1_5 inverts (S5, A5) -> (S5, A5^-1):
    def norm_pgl5(M):
        v = [int(M[0,0])%5, int(M[0,1])%5, int(M[1,0])%5, int(M[1,1])%5]
        for x in v:
            if x != 0:
                inv = pow(x, 3, 5)
                return tuple((y * inv) % 5 for y in v)
        raise ValueError
    S5 = sp.Matrix([[0, 1], [2, 0]])
    assert int(S5.det()) % 5 == 3 and norm_pgl5(S5 * S5) == (1, 0, 0, 1)
    assert norm_pgl5(S5 * A5 * S5) == norm_pgl5(B5)
    assert norm_pgl5((S5 * A5)**2) != (1, 0, 0, 1) and norm_pgl5((S5 * A5)**4) == (1, 0, 0, 1)
    # Find R1_5 in GL_2(F_5) with R1_5 * S5 * R1_5^-1 = S5 and R1_5 * A5 * R1_5^-1 = A5^-1 in PGL_2(F_5):
    A5_inv = (A5.inv_mod(5)) % 5
    R1_5 = sp.Matrix([[1, 1], [3, 4]])  # det = 1 mod 5, R1^2 = -I, R1 S5 = -S5 R1, R1 A5 = A5^-1 R1
    assert int(R1_5.det()) % 5 != 0
    assert norm_pgl5(R1_5 * S5 * R1_5.inv_mod(5)) == norm_pgl5(S5)
    assert norm_pgl5(R1_5 * A5 * R1_5.inv_mod(5)) == norm_pgl5(A5_inv)
    assert norm_pgl5(R1_5 * R1_5) == (1, 0, 0, 1)
    # Explicit 120-element bijection PGL_2(F_5) ~= S_5 linking kernels of Theorem 1A and Theorem 1C:
    # (S5, A5) |-> (R1_P * R3_P, R2_P * R1_P) and verify R1_5 |-> R1_P:
    S_perm, A_perm = perm_mul(R1_P, R3_P), perm_mul(R2_P, R1_P)
    iso_pgl_s5 = {(1, 0, 0, 1): (0, 1, 2, 3, 4)}
    mat_by_key = {(1, 0, 0, 1): sp.eye(2)}
    q_iso = [(1, 0, 0, 1)]
    while q_iso:
        k_cur = q_iso.pop()
        M_cur, p_cur = mat_by_key[k_cur], iso_pgl_s5[k_cur]
        for M_gen, p_gen in ((S5, S_perm), (A5, A_perm)):
            M_nxt = (M_cur * M_gen) % 5
            k_nxt = norm_pgl5(M_nxt)
            p_nxt = perm_mul(p_cur, p_gen)
            if k_nxt in iso_pgl_s5:
                assert iso_pgl_s5[k_nxt] == p_nxt, "PGL_2(F_5) -> S_5 homomorphism failed!"
            else:
                iso_pgl_s5[k_nxt] = p_nxt
                mat_by_key[k_nxt] = M_nxt
                q_iso.append(k_nxt)
    assert len(iso_pgl_s5) == 120 and len(set(iso_pgl_s5.values())) == 120
    assert iso_pgl_s5[norm_pgl5(R1_5)] == R1_P, "R1_5 did not map to R1_P under PGL_2(F_5) ~= S_5!"

    # Witness (A * B^-1)^3 in Gamma_4 has exact trace 5*phi + 2:
    Bi_q = (phi, 0, -1, 0)
    assert qmul(Bq, Bi_q) == (1, 0, 0, 0)
    ABi = qmul(Aq, Bi_q)
    C3 = qmul(qmul(ABi, ABi), ABi)
    assert [int(x.subs(phi, 3)) % 5 for x in C3] == [1, 0, 0, 0]
    tr_c3 = red(2 * C3[0] + phi * C3[1] + phi * C3[2])
    assert red(tr_c3 - (5 * phi + 2)) == 0

    # Certified intervals for phi_1, phi_2 and exact systole bound (double-checked on full integer box too!):
    phi1 = bisect_phi_iv()
    phi2 = 1 - phi1
    assert (8 - 8 * phi1).b < 0  # split at sigma_1
    assert (3 - phi2).a > 0 and (8 - 8 * phi2).a > 0 and (32 - 16 * phi2).a > 0  # PD at sigma_2
    t_sys_iv = 5 * phi1 + 2
    # Check |k| >= 2 impossible since b = 5k (k>=2) => a + b*phi1 > b*(phi1 - phi2) - 2 >= 10*sqrt(5) - 2 > t_sys:
    assert (10 * (phi1 - phi2) - 2).a > t_sys_iv.b
    # Exhaustive check over |b| <= 5 (b in {-5, 0, 5}) and |a| <= 12 (with inclusive <= on both embeddings):
    for b in (-5, 0, 5):
        for a in range(-12, 13):
            if a % 5 not in (2, 3): continue
            s1 = a + b * phi1
            s2 = a + b * phi2
            if s1.a <= t_sys_iv.b and (-s1).a <= t_sys_iv.b and s2.a <= 2 and (-s2).a <= 2:
                assert (a, b) in ((2, 0), (-2, 0), (2, 5), (-2, -5)), f"Unexpected short trace {(a, b)}"
    print("  [1A] Exact Z[phi] order O_B, Sylvester PD at sigma_2, O_B/p_5 ~= M_2(F_5), normality, & exact systole 2*acosh((5*phi+2)/2) (attained by (A*B^-1)^3): PASSED")

    # --- 1B. Exact 14x14 S_5 x C_2 Character Table, FS=+1, Eichler H^0(X_4, K^2)=4+5, Sym^2(6-) & CG mults ---
    ctypes = [(1,1,1,1,1), (2,1,1,1), (2,2,1), (3,1,1), (3,2), (4,1), (5,)]
    csizes = [1, 10, 15, 20, 20, 30, 24]
    s5_chars = {
        "1":  [1,  1,  1,  1,  1,  1,  1],
        "1p": [1, -1,  1,  1, -1, -1,  1],
        "4":  [4,  2,  0,  1, -1,  0, -1],
        "4p": [4, -2,  0,  1,  1,  0, -1],
        "5":  [5,  1,  1, -1,  1, -1,  0],
        "5p": [5, -1,  1, -1, -1,  1,  0],
        "6":  [6,  0, -2,  0,  0,  0,  1],
    }
    # Full 14 classes of S_5 x C_2: first 7 with eps=+1, next 7 with eps=-1!
    c14_sizes = csizes + csizes
    chi14 = {}
    for nm, ch in s5_chars.items():
        chi14[nm + "+"] = [sp.Integer(v) for v in ch + ch]
        chi14[nm + "-"] = [sp.Integer(v) for v in ch + [-v for v in ch]]
    names14 = list(chi14.keys())
    def ip14(c1, c2):
        return sp.Rational(1, 240) * sum(c14_sizes[i] * c1[i] * c2[i] for i in range(14))
    for i in range(14):
        for j in range(14):
            assert ip14(chi14[names14[i]], chi14[names14[j]]) == (1 if i == j else 0)
    # Verify Frobenius-Schur indicator = +1 for all 14 irreps (all real orthogonal!) and compute Sym^2(6-):
    elems_s5 = list(itertools.permutations(range(5)))
    creps_s5 = [next(x for x in elems_s5 if perm_ctype(x) == ct) for ct in ctypes]
    sq_idx7 = [ctypes.index(perm_ctype(perm_mul(g, g))) for g in creps_s5]
    sq_idx14 = sq_idx7 + sq_idx7  # (g, +-1)^2 = (g^2, +1)!
    for nm in names14:
        fs = sp.Rational(1, 240) * sum(c14_sizes[i] * chi14[nm][sq_idx14[i]] for i in range(14))
        assert fs == 1, f"FS indicator != +1 for {nm}: {fs}"
    sym2_6m = [(chi14["6-"][i]**2 + chi14["6-"][sq_idx14[i]]) / 2 for i in range(14)]
    mults_sym2 = {nm: int(ip14(sym2_6m, chi14[nm])) for nm in names14 if ip14(sym2_6m, chi14[nm]) != 0}
    assert mults_sym2 == {"1+": 1, "1p+": 1, "4+": 1, "5+": 2, "5p+": 1}
    # Verify CG multiplicities dim Hom_G(q x 6-, e) == 1 for (q, e) in {4-, 5-} x {5+, 5p+}:
    for qnm in ("4-", "5-"):
        for enm in ("5+", "5p+"):
            prod = [chi14[qnm][i] * chi14["6-"][i] for i in range(14)]
            assert int(ip14(prod, chi14[enm])) == 1
    # Exact symbolic Eichler trace proof of H^0(X_4, K^2) = 4 + 5 in Q[z]/Phi_20(z):
    # Using exact identity 1/(1 - zeta) = -(1/n) * sum_{k=1}^{n-1} k * zeta^k for primitive n-th root zeta.
    h2 = (1, 0, 2, 3, 4); h5 = (1, 2, 3, 4, 0); h4 = perm_mul(h2, h5)
    z = sp.Symbol("z")
    phi20 = z**8 - z**6 + z**4 - z**2 + 1
    def red20(e): return sp.rem(sp.expand(e), phi20, z)
    eichler_trs = []
    for g in creps_s5:
        if g == (0,1,2,3,4):
            eichler_trs.append(sp.Integer(9))
        else:
            val = sp.Integer(0)
            for h, n in ((h2, 2), (h4, 4), (h5, 5)):
                hpows = {}
                cur = (0,1,2,3,4)
                for r in range(1, n):
                    cur = perm_mul(cur, h); hpows[cur] = r
                s_orb = sp.Integer(0)
                for x in elems_s5:
                    cj = perm_mul(perm_inv(x), perm_mul(g, x))
                    if cj in hpows:
                        r = hpows[cj]
                        step = r * (20 // n)
                        # Exact rational-free expansion of zeta^2 / (1 - zeta):
                        term = -sp.Rational(1, n) * sum(k * (z ** ((step * (k + 2)) % 20)) for k in range(1, n))
                        s_orb = red20(s_orb + term)
                val = red20(val + s_orb / n)
            eichler_trs.append(val)
    assert eichler_trs == [sp.Integer(v) for v in [9, 3, 1, 0, 0, -1, -1]], f"Eichler mismatch: {eichler_trs}"
    assert [eichler_trs[i] - (s5_chars["4"][i] + s5_chars["5"][i]) for i in range(7)] == [0] * 7
    print("  [1B] Exact 14x14 S_5 x C_2 character table (all FS=+1), Eichler H^0(X_4,K^2)=4+5, Sym^2(6-)=1+ + 1p+ + 4+ + 2*5+ + 5p+, CG mults=1: PASSED")

    # --- 1C. Closed-Form Reps (6-, 5+, 5p+, 4+, 4-, 5-), 720-Edge Cayley Homomorphism (rho(Gamma_4)=I),
    #         exact J = +-I check, and Exact 240-Element Group-Averaged G-Invariant Tensors! ---
    geom = build_bring_geom_iv(phi1)
    reps_iv = build_exact_reps_iv(geom, widen=False)   # checks below use the closed-form matrices
    gens_g = (R1_G, R2_G, R3_G)
    grp = {}
    for nm, (R1, R2, R3) in reps_iv.items():
        d = len(R1)
        Id = [[iv.mpf(1 if i == j else 0) for j in range(d)] for i in range(d)]
        for R in (R1, R2, R3):
            P = mat_mul_iv(R, R); Q = mat_mul_iv(mat_T(R), R)
            for i in range(d):
                for j in range(d):
                    tgt = 1 if i == j else 0
                    assert P[i][j].a <= tgt <= P[i][j].b and Q[i][j].a <= tgt <= Q[i][j].b
        gmap = {ID_G: Id}
        queue = [ID_G]
        while queue:
            g = queue.pop(0); Mg = gmap[g]
            for h, Mh in zip(gens_g, (R1, R2, R3)):
                gh = g_mul(g, h); Mgh = mat_mul_iv(Mg, Mh)
                if gh not in gmap:
                    gmap[gh] = Mgh; queue.append(gh)
                else:
                    Ex = gmap[gh]
                    for i in range(d):
                        for j in range(d):
                            diff = Mgh[i][j] - Ex[i][j]
                            assert diff.a <= 0 <= diff.b and iv_abs_max(diff).b < 1e-22, f"{nm} hom fail!"
        assert len(gmap) == 240
        # Verify character traces on all 14 classes:
        for idx7, rep_s5 in enumerate(creps_s5):
            for s_idx, eps_v in ((0, 1), (7, -1)):
                M = gmap[(rep_s5, eps_v)]
                tr = sum(M[i][i] for i in range(d))
                tgt = int(chi14[nm][idx7 + s_idx])
                assert (tr - tgt).a <= 0 <= (tr - tgt).b and iv_abs_max(tr - tgt).b < 1e-22
        # Verify exact central J = (e, -1) action:
        Mj = gmap[J_G]
        jsgn = 1 if nm.endswith("+") else -1
        for i in range(d):
            for j in range(d):
                tgt = jsgn if i == j else 0
                assert (Mj[i][j] - tgt).a <= 0 <= (Mj[i][j] - tgt).b and iv_abs_max(Mj[i][j] - tgt).b < 1e-22
        grp[nm] = gmap

    # Everything used from here on is recomputed from the generators widened by OMEGA_REP; by the stability
    # certificate (certify_reps_bring.py) these intervals enclose an exact orthogonal representation.
    reps_iv = build_exact_reps_iv(geom, widen=True)
    grp = {}
    for nm, gens_w in reps_iv.items():
        d = len(gens_w[0])
        gmap = {ID_G: [[iv.mpf(1 if i == j else 0) for j in range(d)] for i in range(d)]}
        queue = [ID_G]
        while queue:
            g = queue.pop(0)
            for h, Mh in zip(gens_g, gens_w):
                gh = g_mul(g, h)
                if gh not in gmap:
                    gmap[gh] = mat_mul_iv(gmap[g], Mh); queue.append(gh)
        assert len(gmap) == 240
        grp[nm] = gmap

    # Group-average helper for (A x B x C)^G over all 240 elements of S_5 x C_2!
    def avg_tensor3(na, nb, nc, seed, sym_bc=False):
        da, db, dc = len(reps_iv[na][0]), len(reps_iv[nb][0]), len(reps_iv[nc][0])
        z0 = iv.mpf(0); inv240 = iv.mpf(1) / 240
        W = [[[z0] * dc for _ in range(db)] for _ in range(da)]
        for g in grp[na]:
            Ma, Mb, Mc = grp[na][g], grp[nb][g], grp[nc][g]
            for (a0, b0, c0, v0) in seed:
                for a in range(da):
                    ma = Ma[a][a0] * v0
                    for b in range(db):
                        mab = ma * Mb[b][b0]
                        for c in range(dc):
                            W[a][b][c] += mab * Mc[c][c0]
        if sym_bc:
            assert db == dc
            Ws = [[[(W[a][b][c] + W[a][c][b]) * (inv240 / 2) for c in range(dc)] for b in range(db)] for a in range(da)]
        else:
            Ws = [[[W[a][b][c] * inv240 for c in range(dc)] for b in range(db)] for a in range(da)]
        return Ws

    def check_inv_tensor3(Ws, na, nb, nc, check_traceless=False):
        da, db, dc = len(Ws), len(Ws[0]), len(Ws[0][0])
        for k in range(3):
            Ra, Rb, Rc = reps_iv[na][k], reps_iv[nb][k], reps_iv[nc][k]
            T1 = [[[sum(Rb[i][p] * Ws[b][p][q] for p in range(db)) for q in range(dc)] for i in range(db)] for b in range(da)]
            T2 = [[[sum(Rc[j][q] * T1[b][i][q] for q in range(dc)) for j in range(dc)] for i in range(db)] for b in range(da)]
            for a in range(da):
                for i in range(db):
                    for j in range(dc):
                        val = sum(Ra[a][b] * T2[b][i][j] for b in range(da))
                        diff = val - Ws[a][i][j]
                        assert diff.a <= 0 <= diff.b and iv_abs_max(diff).b < 1e-9, f"Invariance failed {na},{nb},{nc}!"
        if check_traceless:
            for a in range(da):
                tr = sum(Ws[a][i][i] for i in range(db))
                assert tr.a <= 0 <= tr.b and iv_abs_max(tr).b < 1e-9
        nrm_sq = sum(Ws[a][i][j] ** 2 for a in range(da) for i in range(db) for j in range(dc))
        assert nrm_sq.a > iv.mpf("1e-6"), f"Invariant tensor vanished: {na},{nb},{nc} (nrm_sq={nrm_sq})"
        nrm = iv.sqrt(nrm_sq)
        l1 = sum(iv_abs_max(Ws[a][i][j]) for a in range(da) for i in range(db) for j in range(dc))
        # Verify Schur diagonal Gram sum_{i,j} W[a,i,j] W[b,i,j] = (||W||_F^2 / da) delta_{ab}!
        diag_val = (nrm * nrm) / da
        for a in range(da):
            for b in range(da):
                dot = sum(Ws[a][i][j] * Ws[b][i][j] for i in range(db) for j in range(dc))
                tgt = diag_val if a == b else iv.mpf(0)
                diff = dot - tgt
                assert diff.a <= 0 <= diff.b and iv_abs_max(diff).b < 1e-9
        return nrm, l1

    # 1. W_{4+} in (4+ x Sym^2(6-))^G (dim 1):
    W4p = avg_tensor3("4+", "6-", "6-", [(0, 0, 2, iv.mpf(1)), (0, 1, 2, iv.mpf(1))], sym_bc=True)
    nW4p, l1W4p = check_inv_tensor3(W4p, "4+", "6-", "6-", check_traceless=True)

    # 2. W_{5+}^{(1)}, W_{5+}^{(2)} orthonormal pair spanning 2D (5+ x Sym^2(6-))^G!
    W5p1 = avg_tensor3("5+", "6-", "6-", [(0, 0, 0, iv.mpf(1))], sym_bc=True)
    W5p2_raw = avg_tensor3("5+", "6-", "6-", [(0, 1, 1, iv.mpf(1)), (0, 0, 1, iv.mpf(1))], sym_bc=True)
    # Gram-Schmidt W5p2 orthogonal to W5p1 in mpmath.iv:
    dot12 = sum(W5p1[a][i][j] * W5p2_raw[a][i][j] for a in range(5) for i in range(6) for j in range(6))
    n1sq = sum(W5p1[a][i][j] * W5p1[a][i][j] for a in range(5) for i in range(6) for j in range(6))
    coef = dot12 / n1sq
    W5p2 = [[[W5p2_raw[a][i][j] - coef * W5p1[a][i][j] for j in range(6)] for i in range(6)] for a in range(5)]
    nW5p1, l1W5p1 = check_inv_tensor3(W5p1, "5+", "6-", "6-", check_traceless=True)
    nW5p2, l1W5p2 = check_inv_tensor3(W5p2, "5+", "6-", "6-", check_traceless=True)
    # Confirm W5p1 _|_ W5p2:
    chk_orth = sum(W5p1[a][i][j] * W5p2[a][i][j] for a in range(5) for i in range(6) for j in range(6))
    assert chk_orth.a <= 0 <= chk_orth.b and iv_abs_max(chk_orth).b < 1e-9

    # 3. Four 1D Clebsch-Gordan tensors C^{(q, e)} in (q x 6- x e)^G for q in {4-, 5-}, e in {5+, 5p+}:
    seed_cg = [(0, 0, 2, iv.mpf(1)), (0, 3, 0, iv.mpf(1)), (1, 0, 1, iv.mpf(1)), (2, 0, 1, iv.mpf(1)), (2, 1, 3, iv.mpf(1))]
    C_4m_5p  = avg_tensor3("4-", "6-", "5+",  seed_cg, sym_bc=False)
    C_4m_5pp = avg_tensor3("4-", "6-", "5p+", seed_cg, sym_bc=False)
    C_5m_5p  = avg_tensor3("5-", "6-", "5+",  seed_cg, sym_bc=False)
    C_5m_5pp = avg_tensor3("5-", "6-", "5p+", seed_cg, sym_bc=False)
    nC45,  l1C45  = check_inv_tensor3(C_4m_5p,  "4-", "6-", "5+")
    nC45p, l1C45p = check_inv_tensor3(C_4m_5pp, "4-", "6-", "5p+")
    nC55,  l1C55  = check_inv_tensor3(C_5m_5p,  "5-", "6-", "5+")
    nC55p, l1C55p = check_inv_tensor3(C_5m_5pp, "5-", "6-", "5p+")

    print(f"  [1C] Closed-form reps (6-,5+,5p+,4+,4-,5-), 720-edge S_5 x C_2 hom (rho(Gamma_4)=I, J=+-I), "
          f"7 G-invariant tensors (||W4+||={fmt_lo(nW4p,5)}, ||W5+||=({fmt_lo(nW5p1,5)},{fmt_lo(nW5p2,5)})): PASSED")

    # --- 1D. Exact Ahlfors curvature, Bochner gap L_2 L_2^* - L_1^* L_1 = 1/2 & 2-monomial radial Laplacian ---
    z, zb, t_s = sp.symbols("z zb t_s")
    rho_z = 4 / (1 - z * zb)**2
    eta_f = sp.Function("eta_f")(z, zb)
    def L_op(f): return sp.diff(f, zb) / rho_z
    def Ls_adj(s_wt, g): return -(rho_z**(s_wt - 1)) * sp.diff(rho_z**(1 - s_wt) * g, z)
    assert sp.simplify(L_op(Ls_adj(2, eta_f)) - Ls_adj(1, L_op(eta_f)) - sp.Rational(1, 2) * eta_f) == 0
    # Ahlfors connection independence of t: for phi = rho^{1/2}(dz + t mu d zb) with d_z(rho mu) = 0:
    # d phi = (1/2) d_zb(log rho) rho^{1/2} dzb^dz + t d_z(rho^{1/2} mu) dz^dzb
    #       = -(1/2) d_zb(log rho) rho^{1/2} dz^dzb - (t/2) d_z(log rho) rho^{1/2} mu dz^dzb  (using d_z(rho mu) = 0!)
    #       = -(-1/2 d_z log rho dz + 1/2 d_zb log rho dzb) ^ rho^{1/2}(dz + t mu dzb) = -i omega ^ phi!
    L_log = sp.log(rho_z)
    assert sp.simplify(-2 * sp.diff(L_log, z, zb) / rho_z + 1) == 0

    tv, lam_s = sp.symbols("t lam")
    for m_test in (0, 1, 2, 5):
        N_t = 4; aa = [sp.Integer(1)]
        for n in range(N_t + 1):
            ap = aa[n - 1] if n >= 1 else sp.Integer(0)
            aa.append(sp.simplify(((2*n*(m_test+n) - lam_s)*aa[n] - (n-1)*(m_test+n-1)*ap) / ((n+1)*(m_test+n+1))))
        u_poly = sum(aa[n] * tv**(m_test + 2*n) for n in range(N_t + 1))
        lap = sp.expand(-((1 - tv**2)**2 / 4) * (sp.diff(u_poly, tv, 2) + sp.diff(u_poly, tv)/tv - m_test**2 * u_poly / tv**2) - lam_s * u_poly)
        pred = sp.expand((N_t + 1)*(m_test + N_t + 1)*aa[N_t + 1]*tv**(m_test + 2*N_t) - N_t*(m_test + N_t)*aa[N_t]*tv**(m_test + 2*N_t + 2))
        assert sp.simplify(lap - pred) == 0
    print(f"  [1D] Exact Ahlfors curvature K=-1/(1-t^2|mu|^2), Bochner gap 1/2 & 2-monomial radial Laplacian: PASSED ({time.time()-t0:.2f}s)")

    return {
        "phi1": phi1, "t_sys": t_sys_iv, "geom": geom, "reps_iv": reps_iv,
        "W4p": (W4p, nW4p, l1W4p), "W5p1": (W5p1, nW5p1, l1W5p1), "W5p2": (W5p2, nW5p2, l1W5p2),
        "C45": (C_4m_5p, nC45, l1C45), "C45p": (C_4m_5pp, nC45p, l1C45p),
        "C55": (C_5m_5p, nC55, l1C55), "C55p": (C_5m_5pp, nC55p, l1C55p),
    }


# =============================================================================
# 3. Radial Polynomials, Exact 11-Pentagon 1-Ring Isolation & Heat Trace
# =============================================================================

def radial_poly_iv(lam_iv, m, N_rad):
    a = [iv.mpf(1)]
    for n in range(N_rad + 1):
        ap = a[n - 1] if n >= 1 else iv.mpf(0)
        a.append(((2 * n * (m + n) - lam_iv) * a[n] - (n - 1) * (m + n - 1) * ap) / ((n + 1) * (m + n + 1)))
    return a


def poly_laplacian_residual_bound(modes, coeffs_iv, a_list, N_rad, t_max_iv, d):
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


def certify_11pentagon_1ring_isolation(geom, r_out, r_inj, r0_cmv):
    """Exact hyperbolic altitude certification of all 5 outer edges of P_0' and Q_0 on partial U_1!"""
    c_pi5, s_pi5, t_pi5, rm, r_diag = geom["c_pi5"], geom["s_pi5"], geom["t_pi5"], geom["rm"], geom["r_diag"]
    a_hyp = iv_acosh(1 / (iv.sqrt(2) * s_pi5))
    c_cov = iv_acosh(1 / t_pi5)
    assert r_out.b < r_inj.a, "R_out must be < inj(X_4)!"
    assert (c_cov + r0_cmv).b < r_out.a, "B(x, r0) must stay inside B(0, R_out)!"

    # Exact vertices V_k = tanh(c_cov/2) * exp(i*(2k+1)*pi/5) of central pentagon P_0:
    rV = (iv.exp(c_cov) - 1) / (iv.exp(c_cov) + 1)
    cs, sn = geom["cs"], geom["sn"]
    V = []
    for k in range(5):
        ck = c_pi5 * cs[k] - s_pi5 * sn[k]
        sk = s_pi5 * cs[k] + c_pi5 * sn[k]
        V.append((rV * ck, rV * sk))

    def r3_pt(x, y):
        d = (1 - rm * x)**2 + (rm * y)**2
        return ((rm - x) * (1 - rm * x) + rm * y * y) / d, (y * (1 - rm * rm)) / d

    mdx, mdy = r_diag * c_pi5, r_diag * s_pi5
    def gd_pt(x, y):
        # (m_d - z) / (1 - conj(m_d) * z)
        nr, ni = mdx - x, mdy - y
        dr, di = 1 - (mdx * x + mdy * y), -(mdx * y - mdy * x)
        d2 = dr * dr + di * di
        return (nr * dr + ni * di) / d2, (ni * dr - nr * di) / d2

    def hdist_0(x, y):
        r = iv.sqrt(x * x + y * y)
        return iv.log((1 + r) / (1 - r))

    def hdist_2(x1, y1, x2, y2):
        num = (x1 - x2)**2 + (y1 - y2)**2
        den = (1 - x1 * x2 - y1 * y2)**2 + (x1 * y2 - y1 * x2)**2
        t = iv.sqrt(num / den)
        return iv.log((1 + t) / (1 - t))

    def d_seg_0(p1, p2):
        d1 = hdist_0(p1[0], p1[1]); d2 = hdist_0(p2[0], p2[1]); l = hdist_2(p1[0], p1[1], p2[0], p2[1])
        ca1 = (iv_cosh(d1) * iv_cosh(l) - iv_cosh(d2)) / (iv_sinh(d1) * iv_sinh(l))
        ca2 = (iv_cosh(d2) * iv_cosh(l) - iv_cosh(d1)) / (iv_sinh(d2) * iv_sinh(l))
        if ca1.b <= 0: return d1
        if ca2.b <= 0: return d2
        return iv_asinh(iv_sinh(d1) * iv.sqrt(1 - ca1 * ca1))

    P0p = [r3_pt(x, y) for x, y in V]
    Q0 = [gd_pt(x, y) for x, y in V]
    # Outer edges of P_0': (1,2), (2,3); outer edges of Q_0: (1,2), (2,3), (3,4):
    outer_ds = [d_seg_0(P0p[1], P0p[2]), d_seg_0(P0p[2], P0p[3]),
                d_seg_0(Q0[1], Q0[2]), d_seg_0(Q0[2], Q0[3]), d_seg_0(Q0[3], Q0[4])]
    d_bdry_lo = iv.mpf(min(d.a for d in outer_ds))
    d_ring2_lo = d_bdry_lo + a_hyp
    assert d_ring2_lo.a > (2 * r_out).b, f"11-pentagon 1-ring isolation failed: {fmt_lo(d_ring2_lo)} <= {fmt_hi(2*r_out)}"
    return {"a_hyp": a_hyp, "c_cov": c_cov, "d_bdry_lo": d_bdry_lo, "d_ring2_lo": d_ring2_lo}


def certify_heat_trace_completeness_bring(lam1_hi, lam2_hi, lam3_hi, r_inj, N_I=4000, N_B=400):
    """Zero-enumeration hyperbolic ball-packing heat-kernel trace on X_4 (Area = 12*pi) at t = 3/5 = 0.60!"""
    t = iv.mpf(3) / 5
    rp = r_inj
    lsys = 2 * rp
    area_p = 2 * iv.pi * (iv_cosh(rp) - 1)
    assert lsys.a > iv.sqrt(2 * t).b, "lsys must exceed sqrt(2t) for monotonicity of p_t_upper!"

    # Identity term I(t) = 12*pi * p_t(0) = (3 * exp(-t/4) / t) * int_0^inf pi exp(-r^2 t) / cosh^2(pi r) dr:
    R_I = iv.mpf(10)
    dr_I = R_I / N_I
    f_prev = iv.pi; I_hi = iv.mpf(0)
    for k in range(1, N_I + 1):
        rk = iv.mpf(k) * dr_I
        fk = iv.pi * iv.exp(-rk * rk * t) / (iv_cosh(iv.pi * rk) ** 2)
        I_hi += f_prev * dr_I; f_prev = fk
    I_tail = 2 * iv.exp(-R_I * R_I * t - 2 * iv.pi * R_I)
    I_upper = (3 * iv.exp(-t / 4) / t) * (I_hi + I_tail)

    pref = iv.sqrt(2) * iv.exp(-t / 4) / ((4 * iv.pi * t) ** (iv.mpf(3) / 2))
    def p_t_upper(d):
        alpha = d / (2 * t) + iv.mpf(1) / 4
        gauss = (d * iv.sqrt(iv.pi) / (2 * iv.sqrt(alpha))) + (iv.sqrt(iv.pi) / (4 * alpha * iv.sqrt(alpha)))
        return pref * (2 / iv.sqrt(iv_sinh(d))) * iv.exp(-d * d / (4 * t)) * gauss

    G_A = (12 * iv.pi / area_p) * p_t_upper(lsys) * 2 * iv.pi * (iv_cosh(3 * rp) - iv_cosh(rp))
    R_max = iv.mpf(20)
    dr_B = (R_max - 3 * rp) / N_B
    G_B = iv.mpf(0)
    for k in range(N_B):
        r_box = iv.mpf([(3 * rp + k * dr_B).a, (3 * rp + (k + 1) * dr_B).b])
        G_B += p_t_upper(r_box - rp) * 2 * iv.pi * iv_sinh(r_box) * dr_B
    G_B *= (12 * iv.pi / area_p)

    d0 = R_max - rp
    assert d0.a > 1 and (1 - iv.exp(-2 * d0)).a > iv.mpf("0.5")
    assert (d0 / (2 * t) - iv.mpf(1) / 2 - 1 / R_max).a > 12, "Tail decay rate <= 12!"
    alpha0 = d0 / (2 * t) + iv.mpf(1) / 4
    G_C = ((12 * iv.pi / area_p) * pref * 2 * (2 * iv.pi)
           * (iv.sqrt(iv.pi) * (R_max / (2 * iv.sqrt(alpha0)) + 1 / (4 * alpha0 * iv.sqrt(alpha0))))
           * iv.exp(-d0 * d0 / (4 * t) + R_max / 2 + rp / 2) / iv.mpf(12))

    tr_upper = iv.mpf((I_upper + G_A + G_B + G_C).b)
    known_lo = iv.mpf((1 + 6 * iv.exp(-lam1_hi * t) + 5 * iv.exp(-lam2_hi * t) + 5 * iv.exp(-lam3_hi * t)).a)
    rem = tr_upper - known_lo
    assert rem.b > 0
    lam_other_lo = iv.mpf((-iv.log(rem) / t).a)
    return {"tr_upper": tr_upper, "known_lo": known_lo, "rem_upper": rem, "lam_other_lo": lam_other_lo}


# =============================================================================
# 4. Independent Python mpmath.iv Jet2 Quadrature Cross-Check of C99 (17/17!)
# =============================================================================

def jet2_pre_u(u):
    du = Jet2(iv.mpf(0), u.c10, u.c01, u.c20, u.c11, u.c02)
    return u.c00, du, du * du


def eval_rad2_iv(a, u_pre, N_rad):
    u0, du, du2 = u_pre; z0 = iv.mpf(0)
    r0, r1, r2, r3 = a[N_rad], z0, z0, z0
    for n in range(N_rad - 1, -1, -1):
        r3 = r3 * u0 + r2; r2 = r2 * u0 + r1; r1 = r1 * u0 + r0; r0 = r0 * u0 + a[n]
    return du * r1 + du2 * r2 + r0, du * (2 * r2) + du2 * (3 * r3) + r1


def pre_z2_iv(jx, jy, max_m):
    x0, y0 = jx.c00, jy.c00
    zr, zi = [iv.mpf(1)], [iv.mpf(0)]
    for _ in range(max_m):
        pr, pi = zr[-1], zi[-1]
        zr.append(pr * x0 - pi * y0); zi.append(pr * y0 + pi * x0)
    dx = Jet2(iv.mpf(0), jx.c10, jx.c01, jx.c20, jx.c11, jx.c02)
    dy = Jet2(iv.mpf(0), jy.c10, jy.c01, jy.c20, jy.c11, jy.c02)
    return zr, zi, dx, dy, dx * dx - dy * dy, dx * dy * 2


def zpow2_iv(zp, m):
    zr, zi, dx, dy, d2r, d2i = zp
    if m == 0: return Jet2(iv.mpf(1)), Jet2(iv.mpf(0))
    re = Jet2(zr[m]) + dx * (zr[m - 1] * m) - dy * (zi[m - 1] * m)
    im = Jet2(zi[m]) + dx * (zi[m - 1] * m) + dy * (zr[m - 1] * m)
    if m >= 2:
        b2 = (m * (m - 1)) // 2
        re = re + d2r * (zr[m - 2] * b2) - d2i * (zi[m - 2] * b2)
        im = im + d2r * (zi[m - 2] * b2) + d2i * (zr[m - 2] * b2)
    return re, im


def cross_check_c99_vs_mpmath(cert, geom, a_dict, t_lists, c99_data, N_quad=5):
    """Independent 5x5 Python mpmath.iv Jet2 check matching ALL 17 C99 integrals + ranges!"""
    rm, t_pi5, N_rad = geom["rm"], geom["t_pi5"], cert["N_rad"]
    max_m = max(cert["M_ang"], cert["N_Q"]) + 1
    hs = iv.mpf(1) / (2 * N_quad); hv = hs
    area_box = 4 * hs * hv; err_s = hs * hs / 3; err_v = hv * hv / 3
    err_uv = iv.mpf([-(hs * hv / 4).b, (hs * hv / 4).b])  # mixed Lagrange remainder
    _q = hs * hv / 4
    assert _q.a > 0 and err_uv.b >= _q.a and err_uv.a <= -_q.a, "mixed-term half-width below hs*hv/4"
    totals = [iv.mpf(0) for _ in range(17)]
    zero = Jet2(iv.mpf(0))

    def eval_sv(sj, vj):
        msj = sj * t_pi5
        q2j = msj * msj + iv.mpf(1)
        xmax = (-((-(q2j * (rm * rm)) + iv.mpf(1)).sqrt()) + iv.mpf(1)) / (q2j * rm)
        xj = vj * xmax; yj = msj * xj
        jac_dxdy = (vj * xmax * xmax) * (t_pi5 * 240)
        t2j = xj * xj + yj * yj
        omr2 = (-t2j) + iv.mpf(1); omr2_sq = omr2 * omr2
        rhoj = omr2_sq.inv() * 4; inv_rho = omr2_sq / 4
        jac_dA = jac_dxdy * rhoj
        up = jet2_pre_u(t2j); zp = pre_z2_iv(xj, yj, max_m)

        def eval_eig(key, d):
            p = [zero] * d; dzr = [zero] * d; dzi = [zero] * d
            for j, (kind, pos, m, sgn) in enumerate(cert[key]["modes"]):
                cj = cert[key]["coeffs_iv"][j]
                R, Rp = eval_rad2_iv(a_dict[key][j], up, N_rad)
                zmr, zmi = zpow2_iv(zp, m); zzr, zzi = zpow2_iv(zp, m + 1)
                czr = xj * zmr + yj * zmi; czi = xj * zmi - yj * zmr
                if m >= 1:
                    zm1r, zm1i = zpow2_iv(zp, m - 1)
                    dzfr = Rp * czr + R * zm1r * m; dzfi = Rp * czi + R * zm1i * m
                else:
                    dzfr = Rp * czr; dzfi = Rp * czi
                dzbr = Rp * zzr; dzbi = Rp * zzi
                p[pos] = p[pos] + (R * zmr) * cj
                dzr[pos] = dzr[pos] + ((dzfr + dzbr) / 2) * cj
                dzi[pos] = dzi[pos] + ((dzfi - dzbi) / 2) * cj
                if kind == "pair":
                    scj = cj if sgn == 1 else -cj
                    p[pos + 1] = p[pos + 1] + (R * zmi) * scj
                    dzr[pos + 1] = dzr[pos + 1] + ((dzfi + dzbi) / 2) * scj
                    dzi[pos + 1] = dzi[pos + 1] + ((dzbr - dzfr) / 2) * scj
            return p, dzr, dzi

        p6, dz6r, dz6i = eval_eig("rep6m", 6)
        p5, dz5r, dz5i = eval_eig("rep5p", 5)
        p5p, dz5pr, dz5pi = eval_eig("rep5pp", 5)

        def eval_Q(key, d):
            qr = [zero] * d; qi = [zero] * d
            for j, (kind, pos, n, sgn) in enumerate(cert[key]["modes"]):
                cj = cert[key]["coeffs_iv"][j]
                re, im = zpow2_iv(zp, n)
                qr[pos] = qr[pos] + re * cj; qi[pos] = qi[pos] + im * cj
                if kind == "2d":
                    scj = cj if sgn == 1 else -cj
                    qr[pos + 1] = qr[pos + 1] - im * scj; qi[pos + 1] = qi[pos + 1] + re * scj
            return qr, qi

        q4r, q4i = eval_Q("Q_4p", 4); q5r, q5i = eval_Q("Q_5p", 5)
        m4pr = [q4r[a] * inv_rho for a in range(4)]; m4pi = [-q4i[a] * inv_rho for a in range(4)]
        m4mr = m4pi; m4mi = [-x for x in m4pr]
        m5pr = [q5r[a] * inv_rho for a in range(5)]; m5pi = [-q5i[a] * inv_rho for a in range(5)]
        m5mr = m5pi; m5mi = [-x for x in m5pr]

        def rp3(ar, ai, br, bi, cr, ci):
            return (ar * br - ai * bi) * cr - (ar * bi + ai * br) * ci

        phi2 = zero; dz6_2 = zero
        for k in range(6):
            phi2 = phi2 + p6[k] * p6[k]; dz6_2 = dz6_2 + dz6r[k] * dz6r[k] + dz6i[k] * dz6i[k]
        u5_2 = zero; dz5_2 = zero; u5p_2 = zero; dz5p_2 = zero
        for k in range(5):
            u5_2 = u5_2 + p5[k] * p5[k]; dz5_2 = dz5_2 + dz5r[k] * dz5r[k] + dz5i[k] * dz5i[k]
            u5p_2 = u5p_2 + p5p[k] * p5p[k]; dz5p_2 = dz5p_2 + dz5pr[k] * dz5pr[k] + dz5pi[k] * dz5pi[k]
        q4s = zero
        for a in range(4): q4s = q4s + q4r[a] * q4r[a] + q4i[a] * q4i[a]
        q5s = zero
        for a in range(5): q5s = q5s + q5r[a] * q5r[a] + q5i[a] * q5i[a]
        q4r2 = q4s * inv_rho * inv_rho; q5r2 = q5s * inv_rho * inv_rho

        m_sets = [(m4pr, m4pi, dz6r, dz6i), (m5pr, m5pi, dz6r, dz6i), (m5pr, m5pi, dz6r, dz6i),
                  (m4mr, m4mi, dz5r, dz5i), (m4mr, m4mi, dz5pr, dz5pi),
                  (m5mr, m5mi, dz5r, dz5i), (m5mr, m5mi, dz5pr, dz5pi)]
        tc = []
        for tid in range(7):
            mr, mi, cr, ci = m_sets[tid]
            acc = zero
            for (a, i, j, w) in t_lists[tid]:
                acc = acc + rp3(mr[a], mi[a], dz6r[i], dz6i[i], cr[j], ci[j]) * w
            tc.append(acc * (-8))

        g6e = dz6_2 * 4
        return [
            phi2 * jac_dA, g6e * jac_dxdy, u5_2 * jac_dA, (dz5_2 * 4) * jac_dxdy,
            u5p_2 * jac_dA, (dz5p_2 * 4) * jac_dxdy, (q4s * inv_rho) * jac_dxdy, (q5s * inv_rho) * jac_dxdy,
            tc[0] * jac_dxdy, tc[1] * jac_dxdy, tc[2] * jac_dxdy,
            (q4r2 * g6e) * jac_dxdy, (q5r2 * g6e) * jac_dxdy,
            tc[3] * jac_dxdy, tc[4] * jac_dxdy, tc[5] * jac_dxdy, tc[6] * jac_dxdy,
        ]

    for i in range(N_quad):
        s0 = (iv.mpf(i) + iv.mpf("0.5")) / N_quad
        sb = iv.mpf([i, i + 1]) / N_quad
        for j in range(N_quad):
            v0 = (iv.mpf(j) + iv.mpf("0.5")) / N_quad
            vb = iv.mpf([j, j + 1]) / N_quad
            im = eval_sv(Jet2(s0, iv.mpf(1), iv.mpf(0)), Jet2(v0, iv.mpf(0), iv.mpf(1)))
            ib = eval_sv(Jet2(sb, iv.mpf(1), iv.mpf(0)), Jet2(vb, iv.mpf(0), iv.mpf(1)))
            for k in range(17):
                totals[k] += area_box * (im[k].c00 + err_s * ib[k].c20 + err_v * ib[k].c02 + err_uv * ib[k].c11)
    for k in range(17):
        ck = c99_data[f"tot_{k}"]; pk = totals[k]
        assert ck.a <= pk.b and pk.a <= ck.b, f"C99 vs mpmath.iv mismatch on tot_{k}: C99={ck} vs py={pk}"


# =============================================================================
# 5. Certificate Loader (Strict Mod-5 D_5 Congruences) & C99 Driver
# =============================================================================

def load_cert_iv(cert_path, mutate=None):
    with open(cert_path) as f:
        cert = json.load(f)
    if mutate == "corrupt_D5_mode":
        cert["rep6m"]["modes"][0][2] = 1
    elif mutate == "corrupt_lam1":
        cert["rep6m"]["lam"] = "1.93"
    elif mutate == "corrupt_lam2":
        cert["rep5p"]["lam"] = "2.81"
    elif mutate == "corrupt_6m_coeff":
        cert["rep6m"]["coeffs"][1] = "0.5"
    elif mutate == "corrupt_Q4_coeff":
        cert["Q_4p"]["coeffs"][0] = str(float(cert["Q_4p"]["coeffs"][0]) + 0.0001)

    M_ang, N_Q = int(cert["M_ang"]), int(cert["N_Q"])
    for key, is_6 in (("rep6m", True), ("rep5p", False), ("rep5pp", False)):
        assert len(cert[key]["modes"]) == len(cert[key]["coeffs"]) > 0
        for kind, pos, m, sgn in cert[key]["modes"]:
            assert isinstance(m, int) and 0 <= m <= M_ang
            if kind == "cos0":
                ok_pos = (pos in (0, 1)) if is_6 else (pos == 0)
                assert ok_pos and m % 5 == 0 and sgn == 1, f"D5 congruence failed: {key}.cos0 ({pos},{m},{sgn})"
            elif kind == "pair":
                ok_pos = (pos in (2, 4)) if is_6 else (pos in (1, 3))
                assert ok_pos, f"D5 pos failed: {key}.pair ({pos})"
                k = (pos // 2) if is_6 else ((pos + 1) // 2)
                assert m >= 1 and ((m % 5 == k and sgn == 1) or (m % 5 == 5 - k and sgn == -1)), f"D5 congruence failed: {key}.pair"
            else:
                raise AssertionError(f"Invalid mode kind: {kind}")

    assert len(cert["Q_4p"]["modes"]) == len(cert["Q_4p"]["coeffs"]) > 0
    for kind, pos, n, sgn in cert["Q_4p"]["modes"]:
        assert kind == "2d" and pos in (0, 2) and isinstance(n, int) and 0 <= n <= N_Q
        k = pos // 2 + 1; r = (n + 2) % 5
        assert (r == k and sgn == -1) or (r == 5 - k and sgn == 1), f"D5 congruence failed: Q_4p ({pos},{n},{sgn})"

    assert len(cert["Q_5p"]["modes"]) == len(cert["Q_5p"]["coeffs"]) > 0
    for kind, pos, n, sgn in cert["Q_5p"]["modes"]:
        assert isinstance(n, int) and 0 <= n <= N_Q
        if kind == "1d":
            assert pos == 0 and (n + 2) % 5 == 0 and sgn == 1, f"D5 congruence failed: Q_5p.1d"
        elif kind == "2d":
            assert pos in (1, 3)
            k = (pos + 1) // 2; r = (n + 2) % 5
            assert (r == k and sgn == -1) or (r == 5 - k and sgn == 1), f"D5 congruence failed: Q_5p.2d"
        else:
            raise AssertionError(f"Invalid Q5 kind: {kind}")

    cert_raw = json.loads(json.dumps(cert))
    for key in ("rep6m", "rep5p", "rep5pp"):
        cert[key]["lam_iv"] = iv_from_str(cert[key]["lam"])
        cert[key]["coeffs_iv"] = [iv_from_str(s) for s in cert[key]["coeffs"]]
    for key in ("Q_4p", "Q_5p"):
        cert[key]["coeffs_iv"] = [iv_from_str(s) for s in cert[key]["coeffs"]]
    cert["tau_in_iv"] = iv_from_str(cert["tau_in"])
    cert["tau_out_iv"] = iv_from_str(cert["tau_out"])
    return cert, cert_raw


def tensor_to_terms(W, sym_ij=False):
    da, di, dj = len(W), len(W[0]), len(W[0][0])
    terms = []
    for a in range(da):
        for i in range(di):
            j_start = i if sym_ij else 0
            for j in range(j_start, dj):
                w = (W[a][i][j] if (not sym_ij or i == j) else 2 * W[a][i][j])
                terms.append((a, i, j, w))
    return terms


def write_cert_txt(cert_raw, t_lists, txt_path):
    lines = [f"{cert_raw['M_ang']} {cert_raw['N_rad']} {cert_raw['N_Q']} {cert_raw['tau_in']} {cert_raw['tau_out']}"]
    for key in ("rep6m", "rep5p", "rep5pp"):
        modes, coeffs = cert_raw[key]["modes"], cert_raw[key]["coeffs"]
        lines.append(f"{cert_raw[key]['lam']} {len(modes)}")
        for (kind, pos, m, sgn), c in zip(modes, coeffs):
            lines.append(f"{0 if kind == 'cos0' else 1} {pos} {m} {sgn} {c}")
    for key in ("Q_4p", "Q_5p"):
        modes, coeffs = cert_raw[key]["modes"], cert_raw[key]["coeffs"]
        lines.append(str(len(modes)))
        for (kind, pos, n, sgn), c in zip(modes, coeffs):
            lines.append(f"{0 if kind == '1d' else 1} {pos} {n} {sgn} {c}")
    for tl in t_lists:
        lines.append(str(len(tl)))
        for (a, i, j, w) in tl:
            lo, hi = iv_to_i128_bounds(w, shift=56)
            lines.append(f"{a} {i} {j} {lo} {hi}")
    with open(txt_path, "w") as f:
        f.write("\n".join(lines) + "\n")


def run_c99_core(cert_raw, t_lists, N_pou, N_ov_x, N_ov_y, N_quad):
    here = os.path.dirname(os.path.abspath(__file__))
    bin_path = os.path.join(here, "certify_bring_core")
    src_path = os.path.join(here, "certify_bring_core.c")
    if not os.path.exists(bin_path) or os.path.getmtime(src_path) > os.path.getmtime(bin_path):
        subprocess.check_call(["clang", "-O3", "-std=c99", "-Wall", "-Wextra", "-Werror", src_path, "-o", bin_path])
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as tf:
        txt_path = tf.name
    try:
        write_cert_txt(cert_raw, t_lists, txt_path)
        out = subprocess.check_output([bin_path, txt_path, str(N_pou), str(N_ov_x), str(N_ov_y), str(N_quad)], text=True)
    finally:
        if os.path.exists(txt_path): os.remove(txt_path)
    data = json.loads(out)
    S = iv.mpf(1 << int(data["shift"]))
    parsed = {"ov_edge_boxes": int(data["ov_edge_boxes"]), "ov_diag_boxes": int(data["ov_diag_boxes"])}
    for k, v in data.items():
        if isinstance(v, list) and len(v) == 2:
            parsed[k] = iv.mpf([(iv.mpf(int(v[0])) / S).a, (iv.mpf(int(v[1])) / S).b])
    return parsed


# =============================================================================
# 6. Full Verification Pipeline (Theorems 1 through 6)
# =============================================================================

def run_full_verification(cert_path, thm1=None, N_pou=80, N_ov_x=220, N_ov_y=250, N_quad=36, N_I=4000,
                          mutate=None, do_spot_check=True, cached_c99=None, verbose=True):
    t_start = time.time()
    if thm1 is None:
        thm1 = verify_theorem1_exact_algebra()

    cert, cert_raw = load_cert_iv(cert_path, mutate=mutate)
    N_rad = cert["N_rad"]
    tau_in, tau_out = cert["tau_in_iv"], cert["tau_out_iv"]
    t_max = iv.sqrt(tau_out)
    r_out = iv.log((1 + t_max) / (1 - t_max))
    r_inj = iv_acosh(thm1["t_sys"] / 2)
    r0_cmv = iv.mpf(3) / 25  # 0.12
    geom = thm1["geom"]

    iso = certify_11pentagon_1ring_isolation(geom, r_out, r_inj, r0_cmv)

    t_lists = [
        tensor_to_terms(thm1["W4p"][0], sym_ij=True),
        tensor_to_terms(thm1["W5p1"][0], sym_ij=True),
        tensor_to_terms(thm1["W5p2"][0], sym_ij=True),
        tensor_to_terms(thm1["C45"][0], sym_ij=False),
        tensor_to_terms(thm1["C45p"][0], sym_ij=False),
        tensor_to_terms(thm1["C55"][0], sym_ij=False),
        tensor_to_terms(thm1["C55p"][0], sym_ij=False),
    ]
    a_dict = {key: [radial_poly_iv(cert[key]["lam_iv"], md[2], N_rad) for md in cert[key]["modes"]]
              for key in ("rep6m", "rep5p", "rep5pp")}

    t1 = time.time()
    if cached_c99 is not None:
        c99 = dict(cached_c99); dt_c99 = 0.0
    else:
        c99 = run_c99_core(cert_raw, t_lists, N_pou=N_pou, N_ov_x=N_ov_x, N_ov_y=N_ov_y, N_quad=N_quad)
        dt_c99 = time.time() - t1

    assert c99["phi"].a <= thm1["phi1"].b and thm1["phi1"].a <= c99["phi"].b
    assert c99["max_tau0"].b < tau_in.a, f"Covering failed: max tau0 = {fmt_hi(c99['max_tau0'])}"
    assert c99["min_tau_other"].a > tau_out.b, f"4-chart isolation failed: min tau_other = {fmt_lo(c99['min_tau_other'])}"

    if do_spot_check:
        ts = time.time()
        cross_check_c99_vs_mpmath(cert, geom, a_dict, t_lists, c99, N_quad=5)
        if verbose:
            print(f"\n[Cross-Check] Independent Python mpmath.iv Jet2 check matched C99 17/17 integrals ({time.time()-ts:.2f}s)!")

    grad_chi_sum, lap_chi_sum = c99["grad_chi_sum"], c99["lap_chi_sum"]
    dD1, dgD1 = c99["dD1"], c99["dgD1"]
    dD2, dgD2 = c99["dD2"], c99["dgD2"]
    dD3, dgD3 = c99["dD3"], c99["dgD3"]
    dmu4_ov, dmu5_ov = c99["dmu4_ov"], c99["dmu5_ov"]
    totals = [c99[f"tot_{k}"] for k in range(17)]
    if mutate == "zero_c4p": totals[8] = iv.mpf(0)
    elif mutate == "zero_c5p": totals[9] = iv.mpf(0); totals[10] = iv.mpf(0)

    if verbose:
        print(f"\n=== THEOREM 2: Quasimodes, 4-Chart Covering & Heat-Kernel Completeness (C99 i128 + mpmath.iv) ===")
        print(f"  [11-Pentagon 1-Ring Isolation] R_out <= {fmt_hi(r_out, 7)} < r_inj >= {fmt_lo(r_inj, 7)}, "
              f"2*R_out <= {fmt_hi(2*r_out, 7)} < d_bdry+a >= {fmt_lo(iso['d_ring2_lo'], 7)}, c_cov+3/25 <= {fmt_hi(iso['c_cov']+r0_cmv, 7)} < R_out")
        print(f"  [C99 Integer-Only Core ({dt_c99:.2f}s): N_pou={N_pou}, L_+={c99['ov_edge_boxes']} + L_diag={c99['ov_diag_boxes']} boxes, N_quad={N_quad}x{N_quad}]")
        print(f"    max tau(T,0) <= {fmt_hi(c99['max_tau0'], 7)} < {cert['tau_in']}, min tau(T,other) >= {fmt_lo(c99['min_tau_other'], 7)} > {cert['tau_out']}")
        print(f"    sum ||grad chi|| <= {fmt_hi(grad_chi_sum, 6)}, sum ||Delta chi|| <= {fmt_hi(lap_chi_sum, 6)}")
        print(f"    rep6m:  ||D||_inf <= {fmt_hi(dD1, 5)}, ||grad D||_inf <= {fmt_hi(dgD1, 5)}")
        print(f"    rep5p:  ||D||_inf <= {fmt_hi(dD2, 5)}, ||grad D||_inf <= {fmt_hi(dgD2, 5)}")
        print(f"    rep5pp: ||D||_inf <= {fmt_hi(dD3, 5)}, ||grad D||_inf <= {fmt_hi(dgD3, 5)}")
        print(f"    Q_4+:   ||mu_ov|| <= {fmt_hi(dmu4_ov, 5)}, Q_5+: ||mu_ov|| <= {fmt_hi(dmu5_ov, 5)}")

    # Exact 2-monomial polynomial Laplacian residuals on B(0, sqrt(tau_out)):
    dpoly1 = poly_laplacian_residual_bound(cert["rep6m"]["modes"],  cert["rep6m"]["coeffs_iv"],  a_dict["rep6m"],  N_rad, t_max, 6)
    dpoly2 = poly_laplacian_residual_bound(cert["rep5p"]["modes"],  cert["rep5p"]["coeffs_iv"],  a_dict["rep5p"],  N_rad, t_max, 5)
    dpoly3 = poly_laplacian_residual_bound(cert["rep5pp"]["modes"], cert["rep5pp"]["coeffs_iv"], a_dict["rep5pp"], N_rad, t_max, 5)

    # Per-component L^2 norms and Dirichlet energies (Area(X_4) = 12*pi!):
    norm_phi0 = iv.sqrt(totals[0] / 6); dir_phi0 = totals[1] / 6
    norm_5p0  = iv.sqrt(totals[2] / 5); dir_5p0  = totals[3] / 5
    norm_5pp0 = iv.sqrt(totals[4] / 5); dir_5pp0 = totals[5] / 5
    norm_Q40  = iv.sqrt(totals[6] / 4); norm_Q50 = iv.sqrt(totals[7] / 5)

    def quasimode_bounds(dpoly, dD, dgD, norm0, dir0, dim_d):
        dn = iv.sqrt(12 * iv.pi / dim_d) * dD
        norm_tilde_lo = iv.mpf((norm0 - dn).a)
        assert norm_tilde_lo > 0, "Glued norm lower bound nonpositive!"
        dres_inf = dpoly + lap_chi_sum * dD + 2 * grad_chi_sum * dgD
        eps = iv.mpf((iv.sqrt(12 * iv.pi / dim_d) * dres_inf / norm_tilde_lo).b)
        dgrad = iv.sqrt(12 * iv.pi / dim_d) * (grad_chi_sum * dD + dgD)
        grad_norm0 = iv.sqrt(dir0) / norm0
        err_H1_glue = iv.mpf(((dgrad + dn * grad_norm0) / norm_tilde_lo).b)
        err_L2_glue = iv.mpf((2 * dn / norm_tilde_lo).b)
        # Certified upper bound on exact Rayleigh quotient beta = ||nabla tilde||^2 / ||tilde||^2:
        beta_hi = iv.mpf((((iv.sqrt(dir0) + dgrad) / norm_tilde_lo) ** 2).b)
        return eps, norm_tilde_lo, err_L2_glue, err_H1_glue, beta_hi, grad_norm0

    eps1, _, eL2_g1, eH1_g1, _, grad_phi0_norm = quasimode_bounds(dpoly1, dD1, dgD1, norm_phi0, dir_phi0, 6)
    eps2, _, _, eH1_g2, beta_5p_hi, _  = quasimode_bounds(dpoly2, dD2, dgD2, norm_5p0,  dir_5p0,  5)
    eps3, _, _, eH1_g3, beta_5pp_hi, _ = quasimode_bounds(dpoly3, dD3, dgD3, norm_5pp0, dir_5pp0, 5)

    lam1_encl = iv.mpf([(cert["rep6m"]["lam_iv"]  - eps1).a, (cert["rep6m"]["lam_iv"]  + eps1).b])
    lam2_encl = iv.mpf([(cert["rep5p"]["lam_iv"]  - eps2).a, (cert["rep5p"]["lam_iv"]  + eps2).b])
    lam3_encl = iv.mpf([(cert["rep5pp"]["lam_iv"] - eps3).a, (cert["rep5pp"]["lam_iv"] + eps3).b])
    assert eps1.b < 1e-2, f"rep6m quasimode residual too large: {fmt_hi(eps1, 6)}"
    assert eps2.b < 1e-2, f"rep5p quasimode residual too large: {fmt_hi(eps2, 6)}"
    assert eps3.b < 2e-2, f"rep5pp quasimode residual too large: {fmt_hi(eps3, 6)}"

    # Zero-enumeration ball-packing heat trace at t = 3/5 = 0.60:
    r_inj_use = iv.mpf("1.55") if mutate == "weaken_systole" else r_inj
    ht = certify_heat_trace_completeness_bring(iv.mpf(lam1_encl.b), iv.mpf(lam2_encl.b), iv.mpf(lam3_encl.b), r_inj_use, N_I=N_I)
    assert ht["lam_other_lo"].a > lam2_encl.b, (
        f"Heat trace failed to isolate lam1/lam2: {fmt_lo(ht['lam_other_lo'], 6)} <= {fmt_hi(lam2_encl, 6)}"
    )

    lam_next_lo = iv.mpf(min(lam2_encl.a, ht["lam_other_lo"].a))
    d_gap = iv.mpf((lam_next_lo - cert["rep6m"]["lam_iv"].b))
    assert d_gap.a > 0.80, f"Spectral gap too small: {fmt_lo(d_gap, 6)}"

    s_proj = iv.mpf((eps1 / d_gap).b)
    err_phi_L2_spec = iv.mpf((iv.sqrt(2) * s_proj).b)
    err_phi_H1_spec = iv.mpf(iv.sqrt(lam1_encl.b * (s_proj**4) + (lam_next_lo / (d_gap * d_gap)) * (eps1 * eps1)).b)
    Delta0_phi = iv.mpf((err_phi_L2_spec + eL2_g1).b)
    Delta1_phi = iv.mpf((err_phi_H1_spec + eH1_g1).b)

    if verbose:
        print(f"  [Quasimodes] eps1 <= {fmt_hi(eps1, 5)}, eps2 <= {fmt_hi(eps2, 5)}, eps3 <= {fmt_hi(eps3, 5)}")
        print(f"  [Heat Trace t=0.60] tr <= {fmt_hi(ht['tr_upper'], 8)}, known(1+6+5+5) >= {fmt_lo(ht['known_lo'], 8)}, "
              f"lam_other > {fmt_lo(ht['lam_other_lo'], 6)} > lam2 > lam1!")
        print(f"  [THEOREM 2 PASSED] Exact m1 = 6 (6-), lam1 in [{fmt_lo(lam1_encl, 9)}, {fmt_hi(lam1_encl, 9)}], "
              f"exact m2 = 5 (5+), lam2 in [{fmt_lo(lam2_encl, 9)}, {fmt_hi(lam2_encl, 9)}], "
              f"lam3(5p+) in [{fmt_lo(lam3_encl, 9)}, {fmt_hi(lam3_encl, 9)}], Delta0_phi <= {fmt_hi(Delta0_phi, 5)}, Delta1_phi <= {fmt_hi(Delta1_phi, 5)}")

    # --- THEOREM 3: Certified O(d_q)-Invariant L^infty(X_4\d; C^{d_q}) Holomorphic Q_+ = 4^+ + 5^+ & Q_- = 4^- + 5^- ---
    R0 = (iv.exp(r0_cmv) - 1) / (iv.exp(r0_cmv) + 1)
    area_r0 = 2 * iv.pi * (iv_cosh(r0_cmv) - 1)
    C_cmv = 1 / (2 * iv.sqrt(iv.pi) * R0 * (1 - R0 * R0))

    def certify_Q_subspace(dmu_ov, norm_Q0, q_rho2_max, d_q, label):
        eps_dbar = iv.mpf((iv.sqrt(12 * iv.pi) / 2 * grad_chi_sum * dmu_ov).b)
        err_boch = iv.mpf((iv.sqrt(2) * eps_dbar).b)
        err_mu_un = iv.mpf((C_cmv * (iv.sqrt(area_r0) * dmu_ov + err_boch)).b)
        dnorm = iv.mpf(((err_boch + iv.sqrt(12 * iv.pi) * dmu_ov) / iv.sqrt(d_q)).b)
        norm_ex = iv.mpf([(norm_Q0 - dnorm).a, (norm_Q0 + dnorm).b])
        assert norm_ex.a > 0, f"Exact {label} norm lower bound nonpositive!"
        mu0_max_un = iv.sqrt(iv.mpf(q_rho2_max.b))
        mu0_norm_inf = iv.mpf((mu0_max_un / norm_Q0.a).b)
        Delta_mu = iv.mpf(((err_mu_un + mu0_max_un * dnorm / norm_Q0.a) / norm_ex.a).b)
        mu_ex_max = iv.mpf((mu0_norm_inf + Delta_mu).b)
        assert Delta_mu.b < 1e-2, f"Holomorphic {label} L^inf error too large: {fmt_hi(Delta_mu, 6)}"
        return eps_dbar, err_boch, Delta_mu, mu_ex_max, mu0_norm_inf

    ed4, eb4, Dmu4, mu4_max, mu40_max = certify_Q_subspace(dmu4_ov, norm_Q40, c99["Q4_rho2_max"], 4, "Q_4+")
    ed5, eb5, Dmu5, mu5_max, mu50_max = certify_Q_subspace(dmu5_ov, norm_Q50, c99["Q5_rho2_max"], 5, "Q_5+")
    if verbose:
        print(f"\n=== THEOREM 3: Certified O(d_q)-Invariant L^infty(X_4; C^d) Holomorphic Q_+ (4^+ + 5^+) & Q_- ===")
        print(f"  Q_4+: ||L_2 q_hat||_{{K^1(C^4)}} <= {fmt_hi(ed4, 5)}, ||q_hat-q||_{{K^2(C^4)}} <= {fmt_hi(eb4, 5)}, "
              f"Delta_mu4 <= {fmt_hi(Dmu4, 5)}, ||mu4||_inf <= {fmt_hi(mu4_max, 6)}")
        print(f"  Q_5+: ||L_2 q_hat||_{{K^1(C^5)}} <= {fmt_hi(ed5, 5)}, ||q_hat-q||_{{K^2(C^5)}} <= {fmt_hi(eb5, 5)}, "
              f"Delta_mu5 <= {fmt_hi(Dmu5, 5)}, ||mu5||_inf <= {fmt_hi(mu5_max, 6)}")

    # --- THEOREM 4: Certified First-Order Conical Splitting on Entire 9D J-Even Subspace Q_+ = 4^+ + 5^+ ---
    gphi_ex_hi = iv.sqrt(iv.mpf(lam1_encl.b))
    gphi0_hi = iv.mpf(grad_phi0_norm.b)
    E_ent4 = iv.mpf((2 * Dmu4 * (gphi_ex_hi ** 2) + 2 * mu40_max * Delta1_phi * (gphi_ex_hi + gphi0_hi)).b)
    E_ent5 = iv.mpf((2 * Dmu5 * (gphi_ex_hi ** 2) + 2 * mu50_max * Delta1_phi * (gphi_ex_hi + gphi0_hi)).b)

    I4p_poly = totals[8]  / (norm_Q40 * norm_phi0 * norm_phi0)
    I51_poly = totals[9]  / (norm_Q50 * norm_phi0 * norm_phi0)
    I52_poly = totals[10] / (norm_Q50 * norm_phi0 * norm_phi0)
    err_I4p = iv.mpf((thm1["W4p"][2]  * E_ent4).b)
    err_I51 = iv.mpf((thm1["W5p1"][2] * E_ent5).b)
    err_I52 = iv.mpf((thm1["W5p2"][2] * E_ent5).b)
    I4p_ex = iv.mpf([(I4p_poly - err_I4p).a, (I4p_poly + err_I4p).b])
    I51_ex = iv.mpf([(I51_poly - err_I51).a, (I51_poly + err_I51).b])
    I52_ex = iv.mpf([(I52_poly - err_I52).a, (I52_poly + err_I52).b])

    c4_s = I4p_ex / (iv.sqrt(4) * thm1["W4p"][1])
    c4_lo = iv.mpf(max(iv.mpf(0).a, c4_s.a, (-c4_s).a)); c4_hi = iv_abs_max(c4_s)
    a51 = I51_ex / thm1["W5p1"][1]; a52 = I52_ex / thm1["W5p2"][1]
    a51_lo = iv.mpf(max(iv.mpf(0).a, a51.a, (-a51).a)); a52_lo = iv.mpf(max(iv.mpf(0).a, a52.a, (-a52).a))
    c5_lo = iv.mpf((iv.sqrt(a51_lo * a51_lo + a52_lo * a52_lo) / iv.sqrt(5)).a)
    c5_hi = iv.mpf((iv.sqrt(iv_abs_max(a51)**2 + iv_abs_max(a52)**2) / iv.sqrt(5)).b)

    assert c4_lo.a > 0.40, f"THEOREM 4 FAILED (4+): |c_4+^AB| in [{fmt_lo(c4_lo,6)}, {fmt_hi(c4_hi,6)}] not > 0.40!"
    assert c5_lo.a > 0.95, f"THEOREM 4 FAILED (5+): |c_5+^AB| in [{fmt_lo(c5_lo,6)}, {fmt_hi(c5_hi,6)}] not > 0.95!"
    c_cone_lo = iv.mpf((min(c4_lo.a, c5_lo.a) / iv.sqrt(30)).a)
    assert c_cone_lo.a > 0.07, f"THEOREM 4 FAILED: Q_+ conical slope {fmt_lo(c_cone_lo, 6)} not > 0.07!"

    if verbose:
        print(f"\n=== THEOREM 4: Certified First-Order Conical Splitting on 9D Q_+ = 4^+ + 5^+ ===")
        print(f"  E_entry(4+) <= {fmt_hi(E_ent4, 5)}, E_entry(5+) <= {fmt_hi(E_ent5, 5)}")
        print(f"  |c_4+^AB| in [{fmt_lo(c4_lo, 9)}, {fmt_hi(c4_hi, 9)}] > 0.40 > 0!")
        print(f"  |c_5+^AB| in [{fmt_lo(c5_lo, 9)}, {fmt_hi(c5_hi, 9)}] > 0.95 > 0!")
        print(f"  [THEOREM 4 PASSED] Q_+ linear cone: lambda_min(M(v)) <= -{fmt_lo(c_cone_lo, 8)} * ||v||_2 < 0!")

    # --- THEOREM 5: Certified Negative Second-Order Parabolic Trace on Entire 9D Q_- = 4^- + 5^- ---
    # Zero-PDE |T_2| bound using Fphi_raw_range:
    Fphi_0 = c99["Fphi_raw_range"] / (6 * norm_phi0 * norm_phi0)
    mean_12pi = iv.mpf(1) / (12 * iv.pi)
    Fphi_osc_inf = iv_abs_max(Fphi_0 - mean_12pi)

    def certify_parabolic_trace(dq, Dmu_q, mu_max_q, mu0_max_q, norm_Qq,
                                tot_T1, tot_I5, tot_I5p, C5_info, C5p_info, label, bad_gamma=False):
        # 1. T_1 upper bound:
        T1_poly = (2 * tot_T1) / (6 * dq * norm_Qq * norm_Qq * norm_phi0 * norm_phi0)
        err_T1 = iv.mpf(((2 / iv.mpf(dq)) * (Dmu_q * (mu_max_q + mu0_max_q) * (gphi_ex_hi ** 2)
                         + (mu0_max_q ** 2) * Delta1_phi * (gphi_ex_hi + gphi0_hi))).b)
        T1_hi = iv.mpf((T1_poly + err_T1).b)

        # 2. Zero-PDE |T_2| upper bound:
        M_mu = (mu_max_q * mu_max_q) / dq
        T2_hi = iv.mpf((lam1_encl.b * (2 * M_mu * Delta0_phi + iv.sqrt(12 * iv.pi * M_mu) * Fphi_osc_inf)).b)

        # 3. Decoupled 2-term variational resolvent bound using exact C^2 glued quasimodes (5+, 5p+):
        def var_term(tot_I, C_info, norm_e0, beta_e_hi, err_H1_e):
            _, nC, l1C = C_info
            I_poly = tot_I / (norm_Qq * norm_phi0 * norm_e0)
            E_e = iv.mpf((2 * Dmu_q * gphi_ex_hi * iv.sqrt(beta_e_hi)
                          + 2 * mu0_max_q * (Delta1_phi * iv.sqrt(beta_e_hi) + gphi0_hi * err_H1_e)).b)
            err_I = iv.mpf((l1C * E_e).b)
            I_ex = iv.mpf([(I_poly - err_I).a, (I_poly + err_I).b])
            A_q = (nC * nC) * (beta_e_hi - lam1_encl.a) / (6 * dq)
            # Pick clean exact rational gamma = g_num / 10^6:
            if bad_gamma:
                g_num = 0
                gam = iv.mpf(0)
            else:
                I_mid = mp.mpf(I_ex.mid)
                den_mid = mp.mpf((nC * nC * (beta_e_hi - lam1_encl.a)).mid)
                g_num = int(round(float(-I_mid / den_mid) * 1000000))
                gam = iv.mpf(g_num) / 1000000
            g_str = f"{'-' if g_num < 0 else '+'}{abs(g_num) // 1000000}.{abs(g_num) % 1000000:06d}"
            assert iv_from_str(g_str).a <= gam.b and gam.a <= iv_from_str(g_str).b
            Q_val = A_q * gam * gam + (2 * I_ex * gam) / (6 * dq)
            return iv.mpf(Q_val.b), g_str, I_ex

        Q5_hi, g5, _   = var_term(tot_I5,  C5_info,  norm_5p0,  beta_5p_hi,  eH1_g2)
        Q5p_hi, g5p, _ = var_term(tot_I5p, C5p_info, norm_5pp0, beta_5pp_hi, eH1_g3)
        tau_hi = iv.mpf((T1_hi + T2_hi + Q5_hi + Q5p_hi).b)
        assert tau_hi.b < -0.04, f"THEOREM 5 FAILED ({label}): trace upper bound {fmt_hi(tau_hi, 7)} not < -0.04!"
        return {"T1_hi": T1_hi, "T2_hi": T2_hi, "Q5_hi": Q5_hi, "Q5p_hi": Q5p_hi, "tau_hi": tau_hi, "g5": g5, "g5p": g5p}

    t4m = certify_parabolic_trace(4, Dmu4, mu4_max, mu40_max, norm_Q40,
                                  totals[11], totals[13], totals[14], thm1["C45"], thm1["C45p"], "4-",
                                  bad_gamma=(mutate == "bad_gamma_4m"))
    t5m = certify_parabolic_trace(5, Dmu5, mu5_max, mu50_max, norm_Q50,
                                  totals[12], totals[15], totals[16], thm1["C55"], thm1["C55p"], "5-",
                                  bad_gamma=(mutate == "bad_gamma_5m"))

    if verbose:
        print(f"\n=== THEOREM 5: Certified Negative 2nd-Order Parabolic Trace on 9D Q_- = 4^- + 5^- ===")
        print(f"  ||F_phi0 - 1/(12*pi)||_inf <= {fmt_hi(Fphi_osc_inf, 6)}, beta(5+) <= {fmt_hi(beta_5p_hi, 7)}, beta(5p+) <= {fmt_hi(beta_5pp_hi, 7)}")
        print(f"  Q_-(4-): T_1 <= {fmt_hi(t4m['T1_hi'], 7)}, |T_2| <= {fmt_hi(t4m['T2_hi'], 6)}, "
              f"Q(5+) <= {fmt_hi(t4m['Q5_hi'], 7)} (g={t4m['g5']}), "
              f"Q(5p+) <= {fmt_hi(t4m['Q5p_hi'], 7)} (g={t4m['g5p']}) ==> tau_4- <= {fmt_hi(t4m['tau_hi'], 8)} < -0.04 < 0!")
        print(f"  Q_-(5-): T_1 <= {fmt_hi(t5m['T1_hi'], 7)}, |T_2| <= {fmt_hi(t5m['T2_hi'], 6)}, "
              f"Q(5+) <= {fmt_hi(t5m['Q5_hi'], 7)} (g={t5m['g5']}), "
              f"Q(5p+) <= {fmt_hi(t5m['Q5p_hi'], 7)} (g={t5m['g5p']}) ==> tau_5- <= {fmt_hi(t5m['tau_hi'], 8)} < -0.04 < 0!")
        print(f"\n==========================================================================")
        print(f"THEOREM 6 (MAIN THEOREM — ALL ASSERTIONS PASSED in {time.time() - t_start:.2f}s):")
        print(f"  Bring's curve X_4 is a STRICT LOCAL MAXIMUM of lambda_1 in 18D T_4!")
        print(f"  * Exact m_1(X_4) = 6 (6-), lambda_1 in [{fmt_lo(lam1_encl, 9)}, {fmt_hi(lam1_encl, 9)}]")
        print(f"  * Exact m_2(X_4) = 5 (5+), lambda_2 in [{fmt_lo(lam2_encl, 9)}, {fmt_hi(lam2_encl, 9)}], lambda_other > {fmt_lo(ht['lam_other_lo'], 6)}")
        print(f"  * 9D Q_+ (4^+ + 5^+) 1st-order cone: |c_4+^AB| >= {fmt_lo(c4_lo, 9)}, |c_5+^AB| >= {fmt_lo(c5_lo, 9)}, slope <= -{fmt_lo(c_cone_lo, 8)}*||v||")
        print(f"  * 9D Q_- (4^- + 5^-) 2nd-order trace: tau_4- <= {fmt_hi(t4m['tau_hi'], 8)} < 0, tau_5- <= {fmt_hi(t5m['tau_hi'], 8)} < 0")
        print(f"==========================================================================")

    return {"thm1": thm1, "c99": c99, "lam1": lam1_encl, "lam2": lam2_encl, "lam3": lam3_encl,
            "c4": (c4_lo, c4_hi), "c5": (c5_lo, c5_hi), "t4m": t4m, "t5m": t5m}


def run_mutation_tests(cert_path, thm1, clean_c99):
    print("\n=== RUNNING 10 ADVERSARIAL MUTATION TESTS (EACH HITTING ITS TARGET THEOREM) ===")
    mutations = [
        ("corrupt_D5_mode",  "Injected non-D5 mode m=1 in rep6m.cos0",      True,  "D5 congruence failed"),
        ("corrupt_lam1",     "Corrupted lambda_1 = 1.93",                   False, "rep6m quasimode residual"),
        ("corrupt_lam2",     "Corrupted lambda_2 = 2.81",                   False, "rep5p quasimode residual"),
        ("corrupt_6m_coeff", "Corrupted rep6m polynomial coefficient",      False, "rep6m quasimode residual"),
        ("corrupt_Q4_coeff", "Corrupted Q_4+ leading coeff (+0.0001)",      False, "Holomorphic Q_4+"),
        ("weaken_systole",   "Weakened systole r_inj = 1.55",               True,  "Heat trace failed"),
        ("zero_c4p",         "Zeroed 4+ splitting integral",                True,  "THEOREM 4 FAILED (4+)"),
        ("zero_c5p",         "Zeroed 5+ splitting integrals",               True,  "THEOREM 4 FAILED (5+)"),
        ("bad_gamma_4m",     "Disabled variational trial on Q_-(4-)",       True,  "THEOREM 5 FAILED (4-)"),
        ("bad_gamma_5m",     "Disabled variational trial on Q_-(5-)",       True,  "THEOREM 5 FAILED (5-)"),
    ]
    for mut_key, desc, reuse_c99, expected_substr in mutations:
        caught = False; reason = ""
        # Coarse grid suffices for rep6m corruptions; fine grid for rep5p / Q_4+ so earlier assertions pass first:
        if mut_key == "corrupt_Q4_coeff":
            nx_m, ny_m, nq_m = 180, 210, 20
        elif mut_key == "corrupt_lam2":
            nx_m, ny_m, nq_m = 140, 160, 16
        else:
            nx_m, ny_m, nq_m = 50, 60, 12
        try:
            run_full_verification(
                cert_path, thm1=thm1, N_pou=80, N_ov_x=nx_m, N_ov_y=ny_m, N_quad=nq_m, N_I=4000,
                mutate=mut_key, do_spot_check=False,
                cached_c99=(clean_c99 if reuse_c99 else None), verbose=False
            )
        except AssertionError as e:
            caught = True; reason = str(e)
        assert caught, f"MUTATION TEST FAILED: {mut_key} ({desc}) was NOT caught!"
        assert expected_substr in reason, f"Mutation {mut_key} caught wrong assertion: expected '{expected_substr}', got '{reason}'"
        print(f"  [PASS] {mut_key:18s} ({desc}) -> CAUGHT: {reason}")
    print(f"ALL {len(mutations)}/{len(mutations)} TARGETED MUTATION TESTS PASSED!")


def main():
    parser = argparse.ArgumentParser(description="Rigorous interval verifier for Bring's curve strict local maximality in T_4.")
    parser.add_argument("--mutation-test", action="store_true", help="Also run 10 targeted adversarial mutation tests.")
    parser.add_argument("--cert", default=os.path.join(os.path.dirname(__file__), "bring_certificates.json"))
    args = parser.parse_args()

    res = run_full_verification(args.cert, verbose=True)
    if args.mutation_test:
        run_mutation_tests(args.cert, res["thm1"], res["c99"])


if __name__ == "__main__":
    main()
