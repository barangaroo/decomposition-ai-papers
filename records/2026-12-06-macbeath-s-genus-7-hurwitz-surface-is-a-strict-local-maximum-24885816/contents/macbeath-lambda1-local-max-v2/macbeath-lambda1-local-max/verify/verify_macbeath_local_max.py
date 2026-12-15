#!/usr/bin/env python3
"""
Rigorous Computer-Assisted Proof Verifier:
Strict Local Maximality of Macbeath's Genus-7 Hurwitz Surface X_7 for lambda_1
in 36-Dimensional Genus-7 Teichmuller Space T_7.

All algebraic identities, the Hurwitz quaternion order O_H = Z[eta]<I, S, T, ST>,
Sylvester positive-definiteness at sigma_2, sigma_3, the mod-2 isomorphism
O_H / 2 O_H ~= M_2(F_8), normality in Delta^*(2,3,7) with quotient PSL_2(F_8) x C_2,
the closed-form exact systole l_sys(X_7) = 2*acosh(1 + 4*eta + 2*eta^2) (attained by
S*T^2*S*T^4*S*T^3*S*T^5*S*T^3*S*T^4 in Gamma_7), the full 18x18 PSL_2(F_8) x C_2
character table in Q[eta, y]/(p_7(eta), p_9(y)), Frobenius-Schur indicators (+1),
exact cyclotomic Eichler trace H^0(X_7, K^2) = 9_2 + 9_3, Sym^2(7_1-) = 1+ + 9_1+ + 9_2+ + 9_3+,
Ahlfors curvature, Bochner gap, and 2-monomial radial Laplacian identity are verified
in exact symbolic arithmetic (SymPy).

All closed-form real orthogonal representations (7_1-, 9_1+, 9_2+, 9_3+, 9_2-, 9_3-),
exact 3,024-edge BFS Cayley homomorphisms proving rho(Gamma_7) = I_d and J = +-I_d,
exact 1,008-element group-averaged G-invariant tensors (W_{9_2+}, W_{9_3+}, and the
four Clebsch-Gordan tensors C^{(9_2-/9_3-, 9_1+/9_2+)}), 3-chart PoU, single half-lens
L_+ Jet3 overlaps, 16 Jet2 integrals, heat-kernel completeness at t = 9/10,
O(9)-invariant L^infty holomorphic bounds, 1st-order conical splitting on 18D
Q_+ = 9_2^+ + 9_3^+, and variational 2nd-order parabolic trace on 18D Q_- = 9_2^- + 9_3^-
are certified in pure-integer C99 __int128 interval arithmetic (scale 2^56, zero
floating-point types or libm) and outward-rounded mpmath.iv (dps = 35).

Usage:
  python3 verify_macbeath_local_max.py
  python3 verify_macbeath_local_max.py --mutation-test
"""

import argparse
from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING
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


# Widening of the base representation matrices (see certify_reps_macbeath.py and manuscript Section 6):
OMEGA_REP = mp.mpf(10) ** -13
BASE_REPS = ("7_1-", "9_1+", "9_2+", "9_3+")  # 9_2-, 9_3- are orientation sign twists (derived exactly)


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
# 1. Exact F_8 / F_64 and PSL_2(F_8) x C_2 Group Arithmetic
# =============================================================================

def f8_add(x, y):
    return x ^ y


def f8_mul(x, y):
    r = 0
    for i in range(3):
        if (y >> i) & 1:
            r ^= (x << i)
    for bit in (4, 3):
        if (r >> bit) & 1:
            r ^= (0b1101 << (bit - 3))  # F_2[a] / (a^3 + a^2 + 1)
    return r


def f8_inv(x):
    for y in range(1, 8):
        if f8_mul(x, y) == 1:
            return y
    raise ValueError("f8_inv(0)")


def f8_tr(x):
    x2 = f8_mul(x, x)
    x4 = f8_mul(x2, x2)
    return x ^ x2 ^ x4


def f8_sqrt(x):
    x2 = f8_mul(x, x)
    return f8_mul(x2, x2)


def m2_mul(A, B):
    return (
        f8_add(f8_mul(A[0], B[0]), f8_mul(A[1], B[2])),
        f8_add(f8_mul(A[0], B[1]), f8_mul(A[1], B[3])),
        f8_add(f8_mul(A[2], B[0]), f8_mul(A[3], B[2])),
        f8_add(f8_mul(A[2], B[1]), f8_mul(A[3], B[3])),
    )


def m2_add(A, B):
    return tuple(f8_add(A[i], B[i]) for i in range(4))


def m2_sc(c, A):
    return tuple(f8_mul(c, A[i]) for i in range(4))


def m2_det(A):
    return f8_add(f8_mul(A[0], A[3]), f8_mul(A[1], A[2]))


def m2_inv(A):
    return (A[3], A[1], A[2], A[0])


def m2_ord(A):
    I = (1, 0, 0, 1)
    c = A
    for k in range(1, 20):
        if c == I:
            return k
        c = m2_mul(c, A)
    return -1


I_G = (1, 0, 0, 1)
W0_F8 = 3
T_STD = (3, 0, 0, 4)
R1_STD = (0, 1, 1, 0)
S_STD = (5, 4, 4, 5)
R2_STD = m2_mul(T_STD, R1_STD)  # (0, 3, 4, 0)
R3_STD = m2_mul(R1_STD, S_STD)  # (4, 5, 5, 4)
ST_STD = m2_mul(S_STD, T_STD)   # (2, 7, 1, 3)

ID_G2 = (I_G, 1)
J_G2 = (I_G, -1)
R1_G2 = (R1_STD, -1)
R2_G2 = (R2_STD, -1)
R3_G2 = (R3_STD, -1)


def g2_mul(x, y):
    return (m2_mul(x[0], y[0]), x[1] * y[1])


# =============================================================================
# 2. THEOREM 1 — Exact O_H Order, Systole, PSL_2(F_8) x C_2 Reps & Identities
# =============================================================================

def bisect_root_iv(poly, lo_v, hi_v):
    lo, hi = iv.mpf(lo_v), iv.mpf(hi_v)
    flo = poly(lo)
    for _ in range(140):
        mid = iv.mpf((lo.a + hi.b) / 2)
        fm = poly(mid)
        if (flo.b < 0 and fm.b < 0) or (flo.a > 0 and fm.a > 0):
            lo = iv.mpf(mid.a)
        elif (flo.b < 0 and fm.a > 0) or (flo.a > 0 and fm.b < 0):
            hi = iv.mpf(mid.b)
        else:
            break
    assert (poly(iv.mpf(lo.a)).b < 0 and poly(iv.mpf(hi.b)).a > 0) or \
           (poly(iv.mpf(lo.a)).a > 0 and poly(iv.mpf(hi.b)).b < 0)
    return iv.mpf([lo.a, hi.b])


def mat_mul_iv(A, B):
    n, m, p = len(A), len(B[0]), len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(p)) for j in range(m)] for i in range(n)]


def mat_T(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def cmm_iv(A, B):
    z0 = iv.mpf(0)
    n, m, p = len(A), len(B[0]), len(B)
    out = [[(z0, z0)] * m for _ in range(n)]
    for i in range(n):
        for j in range(m):
            sr, si = z0, z0
            for k in range(p):
                ar, ai = A[i][k]
                br, bi = B[k][j]
                sr += ar * br - ai * bi
                si += ar * bi + ai * br
            out[i][j] = (sr, si)
    return out


def cmH_iv(A):
    return [[(A[j][i][0], -A[j][i][1]) for j in range(len(A))] for i in range(len(A[0]))]


def build_macbeath_geom_iv():
    one, z0 = iv.mpf(1), iv.mpf(0)
    eta1 = bisect_root_iv(lambda x: x**3 + x**2 - 2 * x - 1, 1, 2)
    eta2 = eta1 * eta1 - 2
    eta3 = -eta1 * eta1 - eta1 + 1
    y9_1 = bisect_root_iv(lambda y: y**3 - 3 * y + 1, 1, 2)
    y9_2 = y9_1 * y9_1 - 2
    y9_4 = -(y9_1 + y9_2)

    c1, c2, c3 = eta1 / 2, eta2 / 2, eta3 / 2
    s1 = iv.sqrt(one - c1 * c1)
    s2 = 2 * s1 * c1
    s3 = iv.sqrt(one - c3 * c3)
    cs7 = [one, c1, c2, c3, c3, c2, c1]
    sn7 = [z0, s1, s2, s3, -s3, -s2, -s1]

    c_pi7 = (eta1 * eta1 + eta1 - 1) / 2
    s_pi7 = iv.sqrt(one - c_pi7 * c_pi7)
    t_pi7 = s_pi7 / c_pi7
    rm = iv.sqrt(one - 4 * s_pi7 * s_pi7)

    c9_1, c9_2, c9_4 = y9_1 / 2, y9_2 / 2, y9_4 / 2
    cs9 = [one, c9_1, c9_2, -one / 2, c9_4, c9_4, -one / 2, c9_2, c9_1]

    return {
        "eta1": eta1, "eta2": eta2, "eta3": eta3,
        "y9_1": y9_1, "y9_2": y9_2, "y9_4": y9_4,
        "cs7": cs7, "sn7": sn7, "cs9": cs9,
        "c_pi7": c_pi7, "s_pi7": s_pi7, "t_pi7": t_pi7, "rm": rm,
    }


def build_exact_reps_iv(geom, widen=True):
    """Pure-algebraic closed-form real orthogonal canonical D_7 reps (ZERO eigh/svd!)."""
    one, z0 = iv.mpf(1), iv.mpf(0)
    cs7, sn7, cs9 = geom["cs7"], geom["sn7"], geom["cs9"]

    is7 = one / iv.sqrt(7)
    s27 = iv.sqrt(iv.mpf(2) / 7)
    F7 = [[z0] * 7 for _ in range(7)]
    for j in range(7):
        F7[0][j] = is7
        for k in (1, 2, 3):
            F7[2 * k - 1][j] = s27 * cs7[(k * j) % 7]
            F7[2 * k][j] = s27 * sn7[(k * j) % 7]
    F7T = mat_T(F7)

    # 1. Closed-form 7_1- (b_idx=1, j_sign=-1) over Q(eta, y_9):
    c0 = next(x for x in range(1, 8) if f8_tr(x) == 1)

    def f64_mul(u, v):
        p11 = f8_mul(u[1], v[1])
        return (f8_add(f8_mul(u[0], v[0]), f8_mul(p11, c0)),
                f8_add(f8_add(f8_mul(u[0], v[1]), f8_mul(u[1], v[0])), p11))

    def f64_norm(u):
        return f64_mul(u, (f8_add(u[0], u[1]), u[1]))[0]

    norm1 = [(x, y) for x in range(8) for y in range(8) if (x or y) and f64_norm((x, y)) == 1]
    zeta9 = next(u for u in norm1 if u != (1, 0) and f64_mul(f64_mul(u, u), u) != (1, 0))
    pows_z9 = [(1, 0)]
    for _ in range(8):
        pows_z9.append(f64_mul(pows_z9[-1], zeta9))
    u_orb = [1, 7, 2, 3, 4, 6, 5]
    u_idx = {u: j for j, u in enumerate(u_orb)}

    def d_m(t):
        ti2 = f8_inv(f8_mul(t, t))
        M = [[z0] * 7 for _ in range(7)]
        for j, u in enumerate(u_orb):
            M[u_idx[f8_mul(ti2, u)]][j] = one
        return M

    def n_m(x):
        M = [[z0] * 7 for _ in range(7)]
        for j, u in enumerate(u_orb):
            M[j][j] = -one if f8_tr(f8_mul(x, u)) else one
        return M

    W7 = [[z0] * 7 for _ in range(7)]
    for i, u in enumerate(u_orb):
        for j, v in enumerate(u_orb):
            sv = f8_sqrt(f8_mul(u, v))
            acc = z0
            for k, zk in enumerate(pows_z9):
                acc += (-one if f8_tr(f8_mul(sv, zk[1])) else one) * cs9[k]
            W7[i][j] = -acc / 8

    def ev7(g):
        a, b, c, d = g
        if c == 0:
            return mat_mul_iv(n_m(f8_mul(b, a)), d_m(a))
        ci = f8_inv(c)
        return mat_mul_iv(mat_mul_iv(mat_mul_iv(n_m(f8_mul(a, ci)), d_m(ci)), W7), n_m(f8_mul(d, ci)))

    R1_f = [[-x for x in r] for r in mat_mul_iv(mat_mul_iv(F7, W7), F7T)]
    R2_f = [[-x for x in r] for r in mat_mul_iv(mat_mul_iv(F7, ev7(R2_STD)), F7T)]
    R3_f = [[-x for x in r] for r in mat_mul_iv(mat_mul_iv(F7, ev7(R3_STD)), F7T)]

    Q7 = [[z0] * 7 for _ in range(7)]
    Q7[0][0] = one
    for k in (1, 2, 3):
        p = 2 * k - 1
        a, b = R1_f[p][p], R1_f[p][p + 1]
        if (1 + a).a > (1 - a).a:
            c = iv.sqrt((1 + a) / 2); s = b / (2 * c)
        else:
            s = iv.sqrt((1 - a) / 2); c = b / (2 * s)
        Q7[p][p] = c; Q7[p][p + 1] = -s; Q7[p + 1][p] = s; Q7[p + 1][p + 1] = c
    Q7T = mat_T(Q7)
    R_71m = (
        mat_mul_iv(mat_mul_iv(Q7T, R1_f), Q7),
        mat_mul_iv(mat_mul_iv(Q7T, R2_f), Q7),
        mat_mul_iv(mat_mul_iv(Q7T, R3_f), Q7),
    )

    # 2. Closed-form 9_1+, 9_2+, 9_3+ (and J-odd 9_2-, 9_3-) via exact Takagi unitary U = V0 * W_a:
    g1_rep = (1, 1, 1, 0)
    creps9 = [I_G, R1_STD]
    cT = I_G
    for _ in range(7):
        creps9.append(m2_mul(cT, g1_rep))
        cT = m2_mul(cT, T_STD)

    def act_p1(g, pt):
        a, b, c, d = g
        if pt == 8:
            return 8 if c == 0 else f8_mul(a, f8_inv(c))
        den = f8_add(f8_mul(c, pt), d)
        return 8 if den == 0 else f8_mul(f8_add(f8_mul(a, pt), b), f8_inv(den))

    pts9 = [act_p1(gr, 8) for gr in creps9]
    pt_to_i9 = {pt: i for i, pt in enumerate(pts9)}
    pows_w0 = [1]
    for _ in range(6):
        pows_w0.append(f8_mul(pows_w0[-1], W0_F8))
    log_w0 = {v: k for k, v in enumerate(pows_w0)}

    al_t = one / (2 * iv.sqrt(2))
    cc_t = iv.sqrt((one + al_t) / 2)
    ss_t = iv.sqrt((one - al_t) / 2)
    al_5 = iv.mpf(5) / (4 * iv.sqrt(2))
    c5_t = iv.sqrt((one + al_5) / 2)
    s5_t = iv.sqrt((one - al_5) / 2)
    is2 = one / iv.sqrt(2)

    V0_iv = [[(z0, z0)] * 9 for _ in range(9)]
    V0_iv[0][0] = (is2, z0); V0_iv[1][0] = (is2, z0)
    V0_iv[0][1] = (z0, -is2); V0_iv[1][1] = (z0, is2)
    for j in range(7):
        V0_iv[2 + j][2] = (is7, z0)
        for k in (1, 2, 3):
            V0_iv[2 + j][2 + 2 * k - 1] = (s27 * cs7[(k * j) % 7], z0)
            V0_iv[2 + j][2 + 2 * k] = (s27 * sn7[(k * j) % 7], z0)

    def build_9(a_idx):
        W = [[(z0, z0)] * 9 for _ in range(9)]
        p = 2 * a_idx + 1
        W[0][0] = (cc_t, z0); W[0][p] = (z0, -ss_t)
        W[p][0] = (ss_t, z0); W[p][p] = (z0, cc_t)
        W[1][1] = (cc_t, z0); W[1][p + 1] = (z0, ss_t)
        W[p + 1][1] = (-ss_t, z0); W[p + 1][p + 1] = (z0, cc_t)
        z1m = (ss_t, cc_t); z1p = (ss_t, -cc_t)
        z2m = (c5_t, s5_t); z2p = (c5_t, -s5_t)
        if a_idx == 1:
            W[2][2] = z1m; W[5][5] = z2m; W[6][6] = z2m; W[7][7] = z1p; W[8][8] = z1p
        elif a_idx == 2:
            W[2][2] = z1m; W[3][3] = z1p; W[4][4] = z1p; W[7][7] = z2m; W[8][8] = z2m
        else:
            W[2][2] = z1p; W[3][3] = z2p; W[4][4] = z2p; W[5][5] = z1m; W[6][6] = z1m
        U = cmm_iv(V0_iv, W)
        UH = cmH_iv(U)

        def rep9_c(g):
            M = [[(z0, z0)] * 9 for _ in range(9)]
            for j in range(9):
                i = pt_to_i9[act_p1(g, pts9[j])]
                b = m2_mul(m2_inv(creps9[i]), m2_mul(g, creps9[j]))
                k = (a_idx * log_w0[b[0]]) % 7
                M[i][j] = (cs7[k], sn7[k])
            return M

        Rs = []
        for g in (R1_STD, R2_STD, R3_STD):
            Mc = cmm_iv(cmm_iv(UH, rep9_c(g)), U)
            Mr = [[z0] * 9 for _ in range(9)]
            for i in range(9):
                for j in range(9):
                    im = Mc[i][j][1]
                    assert im.a <= 0 <= im.b and iv_abs_max(im).b < 1e-22, f"Nonzero imag in 9_{a_idx}!"
                    Mr[i][j] = Mc[i][j][0]
            Rs.append(Mr)
        R1r, R2r, R3r = Rs
        Tr = mat_mul_iv(R2r, R1r)
        pairs_info = sorted([(a_idx, 0, 1), (1, 3, 4), (2, 5, 6), (3, 7, 8)], key=lambda t: (t[0], t[1]))
        perm_cols = [(2, one)]
        for k, i0, i1 in pairs_info:
            assert (R1r[i0][i0] - 1).a <= 0 <= (R1r[i0][i0] - 1).b
            assert (R1r[i1][i1] + 1).a <= 0 <= (R1r[i1][i1] + 1).b
            sg = one if (Tr[i1][i0] - sn7[k]).a <= 0 <= (Tr[i1][i0] - sn7[k]).b else -one
            assert (sg * Tr[i1][i0] - sn7[k]).a <= 0 <= (sg * Tr[i1][i0] - sn7[k]).b
            perm_cols.append((i0, one))
            perm_cols.append((i1, sg))
        P = [[z0] * 9 for _ in range(9)]
        for nj, (oi, sg) in enumerate(perm_cols):
            P[oi][nj] = sg
        PT = mat_T(P)
        return (
            mat_mul_iv(mat_mul_iv(PT, R1r), P),
            mat_mul_iv(mat_mul_iv(PT, R2r), P),
            mat_mul_iv(mat_mul_iv(PT, R3r), P),
        )

    R_91p = build_9(1)
    R_92p = build_9(2)
    R_93p = build_9(3)
    if widen:
        R_71m = tuple(iv_widen_mat(M) for M in R_71m)
        R_91p = tuple(iv_widen_mat(M) for M in R_91p)
        R_92p = tuple(iv_widen_mat(M) for M in R_92p)
        R_93p = tuple(iv_widen_mat(M) for M in R_93p)
    R_92m = tuple([[[-x for x in r] for r in M] for M in R_92p])
    R_93m = tuple([[[-x for x in r] for r in M] for M in R_93p])
    return {
        "7_1-": R_71m, "9_1+": R_91p, "9_2+": R_92p, "9_3+": R_93p,
        "9_2-": R_92m, "9_3-": R_93m,
    }


def verify_theorem1_exact_algebra():
    print("=== THEOREM 1: Exact Hurwitz Order O_H, Systole, PSL_2(F_8) x C_2 Reps & Identities (SymPy + mpmath.iv) ===")
    t0 = time.time()

    # --- 1A. Exact Hurwitz Order O_H = Z[eta]<I, S, T, ST>, Sylvester PD at sigma_2, sigma_3,
    #         exact mod-2 isomorphism O_H / 2 O_H ~= M_2(F_8), normality in Delta^*(2,3,7),
    #         torsion-freeness, & closed-form exact systole 2*acosh(1 + 4*eta + 2*eta^2)! ---
    eta = sp.Symbol("eta")
    p_eta = eta**3 + eta**2 - 2 * eta - 1
    def red_eta(e): return sp.rem(sp.expand(e), p_eta, eta)
    xi_e = eta**2 + eta - 1  # = 2*cos(pi/7)

    tbl_H = [
        [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)],
        [(0, 1, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 1), (0, 0, -1, 0)],
        [(0, 0, 1, 0), (1, xi_e, 0, -1), (-1, 0, xi_e, 0), (0, 1, 1, 0)],
        [(0, 0, 0, 1), (-xi_e, 1, 1, 0), (0, -1, 0, xi_e), (-1, 0, 0, 1)],
    ]

    def qmul_H(x, y):
        out = [sp.Integer(0)] * 4
        for i in range(4):
            if x[i] == 0:
                continue
            for j in range(4):
                if y[j] == 0:
                    continue
                xy = red_eta(x[i] * y[j])
                for k in range(4):
                    if tbl_H[i][j][k] != 0:
                        out[k] = red_eta(out[k] + xy * tbl_H[i][j][k])
        return tuple(out)

    B4 = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    for a in B4:
        for b in B4:
            for c in B4:
                assert qmul_H(qmul_H(a, b), c) == qmul_H(a, qmul_H(b, c)), "O_H associativity failed!"

    Sq, Tq, STq = B4[1], B4[2], B4[3]
    assert qmul_H(Sq, Sq) == (-1, 0, 0, 0)
    Tpow = (1, 0, 0, 0)
    for _ in range(7):
        Tpow = qmul_H(Tpow, Tq)
    assert Tpow == (-1, 0, 0, 0)
    assert qmul_H(qmul_H(STq, STq), STq) == (-1, 0, 0, 0)

    a0, a1, a2, a3 = sp.symbols("a0 a1 a2 a3")
    X = (a0, a1, a2, a3)
    trX = red_eta(2 * a0 + xi_e * a2 + a3)
    Xb = (red_eta(a0 + xi_e * a2 + a3), -a1, -a2, -a3)
    N = qmul_H(X, Xb)
    assert N[1] == 0 and N[2] == 0 and N[3] == 0
    for gq, tr_exp in ((Sq, sp.Integer(0)), (Tq, xi_e), (STq, sp.Integer(1))):
        gtr = red_eta(2 * gq[0] + xi_e * gq[2] + gq[3])
        gbar = (red_eta(gq[0] + xi_e * gq[2] + gq[3]), -gq[1], -gq[2], -gq[3])
        assert gtr == tr_exp and qmul_H(gq, gbar) == (1, 0, 0, 0)

    # Sylvester leading minors of pure-imaginary norm form Q_im = 4*N - trX^2:
    Q_im = red_eta(4 * N[0] - trX**2)
    M3 = sp.Matrix([[red_eta(sp.diff(Q_im, vi, vj) / 2) for vj in (a1, a2, a3)] for vi in (a1, a2, a3)])
    assert red_eta(M3[0, 0] - 4) == 0
    assert red_eta(M3[:2, :2].det() - (4 - 4 * eta)) == 0
    assert red_eta(M3.det() - 4 * (eta - 1)**2) == 0

    # Exact 16/16 ring isomorphism O_H / 2 O_H ~= M_2(F_8) via (I, S_STD, T_STD, ST_STD):
    basis_f8 = (I_G, S_STD, T_STD, ST_STD)

    def poly_to_f8(c):
        poly = sp.Poly(c, eta).all_coeffs()
        poly = [0] * (3 - len(poly)) + [int(v) % 2 for v in poly]
        return (poly[0] << 2) | (poly[1] << 1) | poly[2]

    def q_mod2(x):
        res = (0, 0, 0, 0)
        for idx, c in enumerate(x):
            res = m2_add(res, m2_sc(poly_to_f8(c), basis_f8[idx]))
        return res

    # Verify F_8-linear independence of (I, S_STD, T_STD, ST_STD) in M_2(F_8) via Gaussian elimination over F_8:
    mat4 = [list(b) for b in basis_f8]
    rank = 0
    for col in range(4):
        piv = next((r for r in range(rank, 4) if mat4[r][col] != 0), None)
        assert piv is not None, "O_H/2O_H basis not F_8-linearly independent!"
        mat4[rank], mat4[piv] = mat4[piv], mat4[rank]
        inv_p = f8_inv(mat4[rank][col])
        mat4[rank] = [f8_mul(v, inv_p) for v in mat4[rank]]
        for r in range(rank + 1, 4):
            fac = mat4[r][col]
            if fac != 0:
                mat4[r] = [f8_add(mat4[r][c], f8_mul(fac, mat4[rank][c])) for c in range(4)]
        rank += 1
    assert rank == 4
    for i in range(4):
        for j in range(4):
            pq = qmul_H(B4[i], B4[j])
            assert m2_mul(basis_f8[i], basis_f8[j]) == q_mod2(pq), f"O_H/2O_H hom failed at ({i},{j})!"

    # Verify <S_STD, T_STD> = SL_2(F_8) (order 504) and R1_STD normalizes (S, T) -> (S, T^-1):
    vis_504 = {I_G}
    q_504 = [I_G]
    while q_504:
        x = q_504.pop(0)
        for y in (S_STD, T_STD):
            z = m2_mul(x, y)
            if z not in vis_504:
                vis_504.add(z)
                q_504.append(z)
    assert len(vis_504) == 504
    assert m2_ord(S_STD) == 2 and m2_ord(T_STD) == 7 and m2_ord(ST_STD) == 3
    assert m2_ord(R1_STD) == 2
    assert m2_mul(R1_STD, m2_mul(S_STD, R1_STD)) == S_STD
    assert m2_mul(R1_STD, m2_mul(T_STD, R1_STD)) == m2_inv(T_STD)

    # Explicit systole witness W_sys = ST^2 * ST^4 * ST^3 * ST^5 * ST^3 * ST^4 in Gamma_7:
    def qpow_H(x, k):
        r = (1, 0, 0, 0)
        for _ in range(k):
            r = qmul_H(r, x)
        return r

    W_sys = (1, 0, 0, 0)
    for k in (2, 4, 3, 5, 3, 4):
        W_sys = qmul_H(W_sys, qmul_H(Sq, qpow_H(Tq, k)))
    assert q_mod2(W_sys) == I_G, "W_sys not in Gamma_7!"
    W_sys_bar = (red_eta(W_sys[0] + xi_e * W_sys[2] + W_sys[3]), -W_sys[1], -W_sys[2], -W_sys[3])
    assert qmul_H(W_sys, W_sys_bar) == (1, 0, 0, 0), "W_sys reduced norm != 1!"
    tr_wsys = red_eta(2 * W_sys[0] + xi_e * W_sys[2] + W_sys[3])
    assert red_eta(tr_wsys - (2 + 8 * eta + 4 * eta**2)) == 0, f"Unexpected W_sys trace: {tr_wsys}"

    # Certified intervals for eta1, eta2, eta3, Sylvester PD at sigma_2, sigma_3, & exact Vandermonde systole proof!
    geom = build_macbeath_geom_iv()
    e1, e2, e3 = geom["eta1"], geom["eta2"], geom["eta3"]
    for ek in (e1, e2, e3):
        val = ek**3 + ek**2 - 2 * ek - 1
        assert val.a <= 0 <= val.b
    # Split at sigma_1 (m2 < 0 => M_2(R)), PD at sigma_2, sigma_3 (m1=4 > 0, m2=4-4*eta > 0, m3=4*(eta-1)^2 > 0):
    assert (4 - 4 * e1).b < 0
    assert (4 - 4 * e2).a > 0 and (4 - 4 * e3).a > 0
    assert (e2 - 1).b < 0 and (e3 - 1).b < 0

    t_sys_iv = 2 + 8 * e1 + 4 * e1 * e1
    # Exact Lagrange inverse of Vandermonde V = [[1, e_i, e_i^2]]:
    # For f(x) = a + b x + c x^2 = sum_i s_i L_i(x), L_i(x) = prod_{j!=i} (x - e_j)/(e_i - e_j):
    es = (e1, e2, e3)
    Vinv = [[iv.mpf(0)] * 3 for _ in range(3)]
    for i in range(3):
        others = [es[j] for j in range(3) if j != i]
        den = (es[i] - others[0]) * (es[i] - others[1])
        Vinv[0][i] = (others[0] * others[1]) / den
        Vinv[1][i] = -(others[0] + others[1]) / den
        Vinv[2][i] = iv.mpf(1) / den
    # Verify V * Vinv = I_3:
    for r in range(3):
        for c in range(3):
            acc = sum((es[r] ** k) * Vinv[k][c] for k in range(3))
            tgt = 1 if r == c else 0
            assert acc.a <= tgt <= acc.b

    # Certified box bounds on integer coordinates (a, b, c) for |s_1| <= t_sys, |s_2| <= 2, |s_3| <= 2:
    bnds = []
    for k in range(3):
        B_k = iv_abs_max(Vinv[k][0]) * t_sys_iv + 2 * iv_abs_max(Vinv[k][1]) + 2 * iv_abs_max(Vinv[k][2])
        bnds.append(int(mp.ceil(mp.mpf(B_k.b))))
    a_max, b_max, c_max = bnds
    found_traces = []
    for a in range(-a_max, a_max + 1):
        if a % 4 != 2:
            continue
        for b in range(-b_max, b_max + 1):
            if b % 4 != 0:
                continue
            for c in range(-c_max, c_max + 1):
                if c % 4 != 0:
                    continue
                s1 = a + b * e1 + c * e1 * e1
                s2 = a + b * e2 + c * e2 * e2
                s3 = a + b * e3 + c * e3 * e3
                # Inclusive <= check on all 3 embeddings:
                if (s1.a <= t_sys_iv.b and (-s1).a <= t_sys_iv.b
                        and s2.a <= 2 and (-s2).a <= 2
                        and s3.a <= 2 and (-s3).a <= 2):
                    found_traces.append((a, b, c))
    assert set(found_traces) == {(-2, 0, 0), (2, 0, 0), (-2, -8, -4), (2, 8, 4)}, f"Unexpected short traces: {found_traces}"
    print(f"  [1A] Exact O_H order, Sylvester PD at sigma_2,sigma_3, O_H/2O_H ~= M_2(F_8), normality in Delta^*(2,3,7), "
          f"torsion-freeness & exact systole 2*acosh(1+4*eta+2*eta^2) (box |a|<={a_max},|b|<={b_max},|c|<={c_max}, witness ST^2*ST^4*ST^3*ST^5*ST^3*ST^4): PASSED")

    # --- 1B. Exact Symbolic 18x18 PSL_2(F_8) x C_2 Character Table in Q[eta, y], FS=+1,
    #         Exact Cyclotomic Eichler Trace H^0(X_7, K^2) = 9_2 + 9_3, Sym^2(7_1-) & CG Mults ---
    G504 = sorted(vis_504)
    classes = []
    seen = set()
    for g in G504:
        if g in seen:
            continue
        cl = {m2_mul(m2_mul(h, g), m2_inv(h)) for h in G504}
        classes.append((m2_ord(g), len(cl), f8_add(g[0], g[3]), min(cl), cl))
        seen |= cl
    classes.sort(key=lambda t: (t[0], t[2]))
    assert len(classes) == 9

    def find_cl(x):
        for i, (_, _, _, _, cl) in enumerate(classes):
            if x in cl:
                return i
        raise ValueError

    c1 = next(i for i, c in enumerate(classes) if c[0] == 1)
    c2 = next(i for i, c in enumerate(classes) if c[0] == 2)
    c3 = next(i for i, c in enumerate(classes) if c[0] == 3)
    c7_1 = find_cl(T_STD)
    c7_2 = find_cl(m2_mul(T_STD, T_STD))
    c7_3 = find_cl(m2_mul(m2_mul(T_STD, T_STD), T_STD))
    assert len({c7_1, c7_2, c7_3}) == 3

    # Build reps first to pick canonical g9 matching 7_1- trace = -y9_1:
    reps_iv = build_exact_reps_iv(geom, widen=False)   # checks below use the closed-form matrices
    # Build 504-element subgroup matrices for 7_1- quickly via BFS to identify C_{9,1}:
    R1_7, R2_7, R3_7 = reps_iv["7_1-"]
    Id7 = [[iv.mpf(1 if i == j else 0) for j in range(7)] for i in range(7)]
    gmap7_tmp = {ID_G2: Id7}
    q_tmp = [ID_G2]
    while q_tmp:
        g = q_tmp.pop(0); Mg = gmap7_tmp[g]
        for h, Mh in ((R1_G2, R1_7), (R2_G2, R2_7), (R3_G2, R3_7)):
            gh = g2_mul(g, h)
            if gh not in gmap7_tmp:
                gmap7_tmp[gh] = mat_mul_iv(Mg, Mh)
                q_tmp.append(gh)
    assert len(gmap7_tmp) == 1008
    g9_cands = [c[3] for c in classes if c[0] == 9]
    g9 = None
    for cand in g9_cands:
        M = gmap7_tmp[(cand, 1)]
        tr_c = sum(M[i][i] for i in range(7))
        if (tr_c + geom["y9_1"]).a <= 0 <= (tr_c + geom["y9_1"]).b:
            g9 = cand
            break
    assert g9 is not None, "Could not identify canonical C_{9,1} class!"
    c9_1 = find_cl(g9)
    c9_2 = find_cl(m2_mul(g9, g9))
    g9_4 = m2_mul(m2_mul(g9, g9), m2_mul(g9, g9))
    c9_4 = find_cl(g9_4)
    assert len({c9_1, c9_2, c9_4}) == 3

    # Exact symbolic ring Q[eta, y] / (eta^3 + eta^2 - 2*eta - 1, y^3 - 3*y + 1):
    y_s = sp.Symbol("y")
    p_y9 = y_s**3 - 3 * y_s + 1

    def red_ey(e):
        return sp.rem(sp.rem(sp.expand(e), p_eta, eta), p_y9, y_s)

    e_s = {1: eta, 2: eta**2 - 2, 3: -eta**2 - eta + 1}
    e_s[4], e_s[5], e_s[6] = e_s[3], e_s[2], e_s[1]
    y_map = {0: sp.Integer(2), 1: y_s, 2: y_s**2 - 2, 3: sp.Integer(-1), 4: -y_s**2 - y_s + 2}
    for k in (5, 6, 7, 8):
        y_map[k] = y_map[9 - k]

    def mk_ch9(d):
        v = [sp.Integer(0)] * 9
        for k, val in d.items():
            v[k] = val
        return v

    ch9 = {
        "1": [sp.Integer(1)] * 9,
        "8": mk_ch9({c1: 8, c2: 0, c3: -1, c7_1: 1, c7_2: 1, c7_3: 1, c9_1: -1, c9_2: -1, c9_4: -1}),
    }
    for a in (1, 2, 3):
        ch9[f"9_{a}"] = mk_ch9({
            c1: sp.Integer(9), c2: sp.Integer(1), c3: sp.Integer(0),
            c7_1: e_s[a], c7_2: e_s[(2 * a) % 7], c7_3: e_s[(3 * a) % 7],
            c9_1: sp.Integer(0), c9_2: sp.Integer(0), c9_4: sp.Integer(0),
        })
    for b in (1, 2, 3, 4):
        nm = "7_rat" if b == 3 else f"7_{b}"
        ch9[nm] = mk_ch9({
            c1: sp.Integer(7), c2: sp.Integer(-1), c3: -y_map[(3 * b) % 9],
            c7_1: sp.Integer(0), c7_2: sp.Integer(0), c7_3: sp.Integer(0),
            c9_1: -y_map[b], c9_2: -y_map[(2 * b) % 9], c9_4: -y_map[(4 * b) % 9],
        })

    csizes9 = [c[1] for c in classes]
    csizes18 = csizes9 + csizes9
    chi18 = {}
    for nm, ch in ch9.items():
        chi18[nm + "+"] = ch + ch
        chi18[nm + "-"] = ch + [-v for v in ch]
    names18 = list(chi18.keys())

    def ip18(u, v):
        return red_ey(sp.Rational(1, 1008) * sum(csizes18[i] * u[i] * v[i] for i in range(18)))

    for i in range(18):
        for j in range(18):
            assert ip18(chi18[names18[i]], chi18[names18[j]]) == (1 if i == j else 0), f"Orth fail {names18[i]},{names18[j]}"

    sq_idx9 = [find_cl(m2_mul(c[3], c[3])) for c in classes]
    sq_idx18 = sq_idx9 + sq_idx9
    for nm in names18:
        fs = red_ey(sp.Rational(1, 1008) * sum(csizes18[i] * chi18[nm][sq_idx18[i]] for i in range(18)))
        assert fs == 1, f"FS != +1 for {nm}: {fs}"

    sym2_71m = [red_ey((chi18["7_1-"][i]**2 + chi18["7_1-"][sq_idx18[i]]) / 2) for i in range(18)]
    mults_sym2 = {nm: int(ip18(sym2_71m, chi18[nm])) for nm in names18 if ip18(sym2_71m, chi18[nm]) != 0}
    assert mults_sym2 == {"1+": 1, "9_1+": 1, "9_2+": 1, "9_3+": 1}, f"Sym^2(7_1-) mismatch: {mults_sym2}"

    for qnm in ("9_2-", "9_3-"):
        for enm in ("9_1+", "9_2+"):
            prod = [red_ey(chi18[qnm][i] * chi18["7_1-"][i]) for i in range(18)]
            assert int(ip18(prod, chi18[enm])) == 1, f"CG mult != 1 for ({qnm}, 7_1-, {enm})"

    # Exact symbolic cyclotomic Eichler trace in Q[z]/Phi_42(z) proving H^0(X_7, K^2) = 9_2 + 9_3:
    h2, h7, h3 = S_STD, T_STD, m2_inv(ST_STD)
    assert m2_mul(m2_mul(h2, h7), h3) == I_G
    z = sp.Symbol("z")
    phi42 = sp.cyclotomic_poly(42, z)
    def red42(e): return sp.rem(sp.expand(e), phi42, z)

    eichler_trs = []
    for od, _, _, g, _ in classes:
        if od == 1:
            eichler_trs.append(sp.Integer(18))
            continue
        val = sp.Integer(0)
        for h, n in ((h2, 2), (h3, 3), (h7, 7)):
            hpows = {}
            cur = I_G
            for r in range(1, n):
                cur = m2_mul(cur, h)
                hpows[cur] = r
            s_orb = sp.Integer(0)
            for x in G504:
                cj = m2_mul(m2_mul(m2_inv(x), g), x)
                if cj in hpows:
                    r = hpows[cj]
                    step = r * (42 // n)
                    term = -sp.Rational(1, n) * sum(k * (z ** ((step * (k + 2)) % 42)) for k in range(1, n))
                    s_orb = red42(s_orb + term)
            val = red42(val + s_orb / n)
        eichler_trs.append(val)

    # Compare against exact (ch9["9_2"] + ch9["9_3"]) mapped via eta |-> z^6 + z^36 (2*cos(2pi/7)):
    eta_z = red42(z**6 + z**36)
    assert red42(eta_z**3 + eta_z**2 - 2 * eta_z - 1) == 0
    for idx in range(9):
        exp_val = red42((ch9["9_2"][idx] + ch9["9_3"][idx]).subs(eta, eta_z))
        assert red42(eichler_trs[idx] - exp_val) == 0, f"Eichler mismatch at class {idx}: {eichler_trs[idx]} vs {exp_val}"
    print("  [1B] Exact 18x18 PSL_2(F_8) x C_2 character table in Q[eta,y] (all FS=+1), cyclotomic Eichler H^0(X_7,K^2)=9_2+9_3, Sym^2(7_1-)=1+ + 9_1+ + 9_2+ + 9_3+, CG mults=1: PASSED")

    # --- 1C. Closed-Form Reps (7_1-, 9_1+, 9_2+, 9_3+, 9_2-, 9_3-), 3,024-Edge BFS Cayley Homomorphism
    #         (proving rho(Gamma_7) = I_d and J = +-I_d), & Exact 1,008-Element Group-Averaged G-Invariant Tensors! ---
    gens_g2 = (R1_G2, R2_G2, R3_G2)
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
        gmap = {ID_G2: Id}
        queue = [ID_G2]
        edges = 0
        while queue:
            g = queue.pop(0); Mg = gmap[g]
            for h, Mh in zip(gens_g2, (R1, R2, R3)):
                edges += 1
                gh = g2_mul(g, h); Mgh = mat_mul_iv(Mg, Mh)
                if gh not in gmap:
                    gmap[gh] = Mgh; queue.append(gh)
                else:
                    Ex = gmap[gh]
                    for i in range(d):
                        for j in range(d):
                            diff = Mgh[i][j] - Ex[i][j]
                            assert diff.a <= 0 <= diff.b and iv_abs_max(diff).b < 1e-22, f"{nm} Cayley hom fail!"
        assert len(gmap) == 1008 and edges == 3024
        # Verify character traces on all 18 conjugacy classes against exact SymPy table:
        for idx9, (_, _, _, rep_g, _) in enumerate(classes):
            for s_off, eps_v in ((0, 1), (9, -1)):
                M = gmap[(rep_g, eps_v)]
                tr = sum(M[i][i] for i in range(d))
                sym_v = chi18[nm][idx9 + s_off]
                # Evaluate exact polynomial sym_v(eta, y) in mpmath.iv:
                p_ey = sp.Poly(sym_v, eta, y_s)
                tgt_iv = iv.mpf(0)
                for (de, dy), coef in p_ey.terms():
                    tgt_iv += iv.mpf(int(coef)) * (geom["eta1"] ** de) * (geom["y9_1"] ** dy)
                diff = tr - tgt_iv
                assert diff.a <= 0 <= diff.b and iv_abs_max(diff).b < 1e-22, f"{nm} char mismatch at class {idx9+s_off}"
        # Verify central J = (I, -1):
        Mj = gmap[J_G2]
        jsgn = 1 if nm.endswith("+") else -1
        for i in range(d):
            for j in range(d):
                tgt = jsgn if i == j else 0
                assert (Mj[i][j] - tgt).a <= 0 <= (Mj[i][j] - tgt).b and iv_abs_max(Mj[i][j] - tgt).b < 1e-22
        grp[nm] = gmap

    # Everything used from here on is recomputed from the generators widened by OMEGA_REP; by the stability
    # certificate (certify_reps_macbeath.py) these intervals enclose an exact orthogonal representation.
    reps_iv = build_exact_reps_iv(geom, widen=True)
    grp = {}
    for nm, gens_w in reps_iv.items():
        d = len(gens_w[0])
        gmap = {ID_G2: [[iv.mpf(1 if i == j else 0) for j in range(d)] for i in range(d)]}
        queue = [ID_G2]
        while queue:
            g = queue.pop(0)
            for h, Mh in zip((R1_G2, R2_G2, R3_G2), gens_w):
                gh = g2_mul(g, h)
                if gh not in gmap:
                    gmap[gh] = mat_mul_iv(gmap[g], Mh); queue.append(gh)
        assert len(gmap) == 1008
        grp[nm] = gmap

    def avg_tensor3(na, nb, nc, seed, sym_bc=False):
        da, db, dc = len(reps_iv[na][0]), len(reps_iv[nb][0]), len(reps_iv[nc][0])
        z0 = iv.mpf(0); inv504 = iv.mpf(1) / 504
        W = [[[z0] * dc for _ in range(db)] for _ in range(da)]
        # Since J = (I, -1) acts as +1 on the triple product, (g, -1) equals (g, +1);
        # averaging over the 504 elements (g, +1) equals the 1,008-element average (invariance under R1, R2, R3 is asserted below).
        for g in G504:
            gk = (g, 1)
            Ma, Mb, Mc = grp[na][gk], grp[nb][gk], grp[nc][gk]
            for (a0, b0, c0, v0) in seed:
                for a in range(da):
                    ma = Ma[a][a0] * v0
                    for b in range(db):
                        mab = ma * Mb[b][b0]
                        for c in range(dc):
                            W[a][b][c] += mab * Mc[c][c0]
        if sym_bc:
            assert db == dc
            return [[[(W[a][b][c] + W[a][c][b]) * (inv504 / 2) for c in range(dc)] for b in range(db)] for a in range(da)]
        return [[[W[a][b][c] * inv504 for c in range(dc)] for b in range(db)] for a in range(da)]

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
        assert nrm_sq.a > iv.mpf("1e-6"), f"Invariant tensor vanished: {na},{nb},{nc}"
        nrm = iv.sqrt(nrm_sq)
        l1 = sum(iv_abs_max(Ws[a][i][j]) for a in range(da) for i in range(db) for j in range(dc))
        diag_val = (nrm * nrm) / da
        for a in range(da):
            for b in range(da):
                dot = sum(Ws[a][i][j] * Ws[b][i][j] for i in range(db) for j in range(dc))
                tgt = diag_val if a == b else iv.mpf(0)
                diff = dot - tgt
                assert diff.a <= 0 <= diff.b and iv_abs_max(diff).b < 1e-9
        return nrm, l1

    # All 6 G-invariant tensors are 1-dimensional!
    # For W_{9_a+} (9_a+ x Sym^2(7_1-)): (0, 0, 0) has R1 = (+1)(+1)(+1) = +1 and k = 0.
    # For C^{(9_b-, 9_e+)} (9_b- x 7_1- x 9_e+): (0, 1, 2) has R1 = (-1)(+1)(-1) = +1 and pairs k=1 symplectic (e1*f2 - e2*f1)!
    seed_sym = [(0, 0, 0, iv.mpf(1))]
    W92p = avg_tensor3("9_2+", "7_1-", "7_1-", seed_sym, sym_bc=True)
    W93p = avg_tensor3("9_3+", "7_1-", "7_1-", seed_sym, sym_bc=True)
    nW92p, l1W92p = check_inv_tensor3(W92p, "9_2+", "7_1-", "7_1-", check_traceless=True)
    nW93p, l1W93p = check_inv_tensor3(W93p, "9_3+", "7_1-", "7_1-", check_traceless=True)

    seed_cg = [(0, 1, 2, iv.mpf(1)), (0, 3, 6, iv.mpf(1))]
    C_92m_91p = avg_tensor3("9_2-", "7_1-", "9_1+", seed_cg, sym_bc=False)
    C_92m_92p = avg_tensor3("9_2-", "7_1-", "9_2+", seed_cg, sym_bc=False)
    C_93m_91p = avg_tensor3("9_3-", "7_1-", "9_1+", seed_cg, sym_bc=False)
    C_93m_92p = avg_tensor3("9_3-", "7_1-", "9_2+", seed_cg, sym_bc=False)
    nC21, l1C21 = check_inv_tensor3(C_92m_91p, "9_2-", "7_1-", "9_1+")
    nC22, l1C22 = check_inv_tensor3(C_92m_92p, "9_2-", "7_1-", "9_2+")
    nC31, l1C31 = check_inv_tensor3(C_93m_91p, "9_3-", "7_1-", "9_1+")
    nC32, l1C32 = check_inv_tensor3(C_93m_92p, "9_3-", "7_1-", "9_2+")

    print(f"  [1C] Closed-form reps (7_1-,9_1+,9_2+,9_3+,9_2-,9_3-), 3,024-edge BFS hom (rho(Gamma_7)=I, J=+-I), "
          f"6 1D G-invariant tensors (||W92+||={fmt_lo(nW92p,5)}, ||W93+||={fmt_lo(nW93p,5)}): PASSED")

    # --- 1D. Exact Ahlfors curvature, Bochner gap L_2 L_2^* - L_1^* L_1 = 1/2 & 2-monomial radial Laplacian ---
    z_s, zb = sp.symbols("z zb")
    rho_z = 4 / (1 - z_s * zb)**2
    eta_f = sp.Function("eta_f")(z_s, zb)
    def L_op(f): return sp.diff(f, zb) / rho_z
    def Ls_adj(s_wt, g): return -(rho_z**(s_wt - 1)) * sp.diff(rho_z**(1 - s_wt) * g, z_s)
    assert sp.simplify(L_op(Ls_adj(2, eta_f)) - Ls_adj(1, L_op(eta_f)) - sp.Rational(1, 2) * eta_f) == 0
    assert sp.simplify(-2 * sp.diff(sp.log(rho_z), z_s, zb) / rho_z + 1) == 0

    tv, lam_s = sp.symbols("t lam")
    for m_test in (0, 1, 2, 7):
        N_t = 4; aa = [sp.Integer(1)]
        for n in range(N_t + 1):
            ap = aa[n - 1] if n >= 1 else sp.Integer(0)
            aa.append(sp.simplify(((2 * n * (m_test + n) - lam_s) * aa[n] - (n - 1) * (m_test + n - 1) * ap) / ((n + 1) * (m_test + n + 1))))
        u_poly = sum(aa[n] * tv**(m_test + 2 * n) for n in range(N_t + 1))
        lap = sp.expand(-((1 - tv**2)**2 / 4) * (sp.diff(u_poly, tv, 2) + sp.diff(u_poly, tv) / tv - m_test**2 * u_poly / tv**2) - lam_s * u_poly)
        pred = sp.expand((N_t + 1) * (m_test + N_t + 1) * aa[N_t + 1] * tv**(m_test + 2 * N_t) - N_t * (m_test + N_t) * aa[N_t] * tv**(m_test + 2 * N_t + 2))
        assert sp.simplify(lap - pred) == 0
    print(f"  [1D] Exact Ahlfors curvature K=-1/(1-t^2|mu|^2), Bochner gap 1/2 & 2-monomial radial Laplacian: PASSED ({time.time()-t0:.2f}s)")

    return {
        "eta1": geom["eta1"], "y9_1": geom["y9_1"], "t_sys": t_sys_iv,
        "geom": geom, "reps_iv": reps_iv,
        "W92p": (W92p, nW92p, l1W92p), "W93p": (W93p, nW93p, l1W93p),
        "C21": (C_92m_91p, nC21, l1C21), "C22": (C_92m_92p, nC22, l1C22),
        "C31": (C_93m_91p, nC31, l1C31), "C32": (C_93m_92p, nC32, l1C32),
    }


# =============================================================================
# 3. Radial Polynomials, 7-Gon 1-Ring Isolation & Heat Trace Completeness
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


def certify_heat_trace_completeness_macbeath(lam1_hi, lam2_hi, lam3_hi, r_inj, N_I=4000, N_B=400):
    """Zero-enumeration hyperbolic ball-packing heat-kernel trace on X_7 (Area = 24*pi) at t = 9/10 = 0.90!"""
    t = iv.mpf(9) / 10
    rp = r_inj
    lsys = 2 * rp
    area_p = 2 * iv.pi * (iv_cosh(rp) - 1)
    assert lsys.a > iv.sqrt(2 * t).b, "lsys must exceed sqrt(2t) for monotonicity of p_t_upper!"

    # Identity term I(t) = 24*pi * p_t(0) = (6 * exp(-t/4) / t) * int_0^inf pi exp(-r^2 t) / cosh^2(pi r) dr:
    R_I = iv.mpf(10)
    dr_I = R_I / N_I
    f_prev = iv.pi; I_hi = iv.mpf(0)
    for k in range(1, N_I + 1):
        rk = iv.mpf(k) * dr_I
        fk = iv.pi * iv.exp(-rk * rk * t) / (iv_cosh(iv.pi * rk) ** 2)
        I_hi += f_prev * dr_I; f_prev = fk
    I_tail = 2 * iv.exp(-R_I * R_I * t - 2 * iv.pi * R_I)
    I_upper = (6 * iv.exp(-t / 4) / t) * (I_hi + I_tail)

    pref = iv.sqrt(2) * iv.exp(-t / 4) / ((4 * iv.pi * t) ** (iv.mpf(3) / 2))

    def p_t_upper(d):
        alpha = d / (2 * t) + iv.mpf(1) / 4
        gauss = (d * iv.sqrt(iv.pi) / (2 * iv.sqrt(alpha))) + (iv.sqrt(iv.pi) / (4 * alpha * iv.sqrt(alpha)))
        return pref * (2 / iv.sqrt(iv_sinh(d))) * iv.exp(-d * d / (4 * t)) * gauss

    G_A = (24 * iv.pi / area_p) * p_t_upper(lsys) * 2 * iv.pi * (iv_cosh(3 * rp) - iv_cosh(rp))
    R_max = iv.mpf(26)
    dr_B = (R_max - 3 * rp) / N_B
    G_B = iv.mpf(0)
    for k in range(N_B):
        r_box = iv.mpf([(3 * rp + k * dr_B).a, (3 * rp + (k + 1) * dr_B).b])
        G_B += p_t_upper(r_box - rp) * 2 * iv.pi * iv_sinh(r_box) * dr_B
    G_B *= (24 * iv.pi / area_p)

    d0 = R_max - rp
    assert d0.a > 1 and (1 - iv.exp(-2 * d0)).a > iv.mpf("0.5")
    assert (d0 / (2 * t) - iv.mpf(1) / 2 - 1 / d0).a > 12, "Tail decay rate <= 12!"
    alpha0 = d0 / (2 * t) + iv.mpf(1) / 4
    G_C = ((24 * iv.pi / area_p) * pref * 2 * (2 * iv.pi)
           * (iv.sqrt(iv.pi) * (R_max / (2 * iv.sqrt(alpha0)) + 1 / (4 * alpha0 * iv.sqrt(alpha0))))
           * iv.exp(-d0 * d0 / (4 * t) + R_max / 2 + rp / 2) / iv.mpf(12))

    tr_upper = iv.mpf((I_upper + G_A + G_B + G_C).b)
    known_lo = iv.mpf((1 + 7 * iv.exp(-lam1_hi * t) + 9 * iv.exp(-lam2_hi * t) + 9 * iv.exp(-lam3_hi * t)).a)
    rem = tr_upper - known_lo
    assert rem.b > 0
    lam_other_lo = iv.mpf((-iv.log(rem) / t).a)
    return {"tr_upper": tr_upper, "known_lo": known_lo, "rem_upper": rem, "lam_other_lo": lam_other_lo}


# =============================================================================
# 4. Independent Python mpmath.iv Jet2 Quadrature Cross-Check of C99 (16/16!)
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
    if m == 0:
        return Jet2(iv.mpf(1)), Jet2(iv.mpf(0))
    re = Jet2(zr[m]) + dx * (zr[m - 1] * m) - dy * (zi[m - 1] * m)
    im = Jet2(zi[m]) + dx * (zi[m - 1] * m) + dy * (zr[m - 1] * m)
    if m >= 2:
        b2 = (m * (m - 1)) // 2
        re = re + d2r * (zr[m - 2] * b2) - d2i * (zi[m - 2] * b2)
        im = im + d2r * (zi[m - 2] * b2) + d2i * (zr[m - 2] * b2)
    return re, im


def cross_check_c99_vs_mpmath(cert, geom, a_dict, t_lists, c99_data, N_quad=4):
    """Independent 4x4 Python mpmath.iv Jet2 check (direct ungrouped re_prod3) matching ALL 16 C99 integrals!"""
    rm, t_pi7, N_rad = geom["rm"], geom["t_pi7"], cert["N_rad"]
    max_m = max(cert["M_ang"], cert["N_Q"]) + 1
    hs = iv.mpf(1) / (2 * N_quad); hv = hs
    area_box = 4 * hs * hv; err_s = hs * hs / 3; err_v = hv * hv / 3
    err_uv = iv.mpf([-(hs * hv / 4).b, (hs * hv / 4).b])  # mixed Lagrange remainder
    totals = [iv.mpf(0) for _ in range(16)]
    zero = Jet2(iv.mpf(0))

    def eval_sv(sj, vj):
        msj = sj * t_pi7
        q2j = msj * msj + iv.mpf(1)
        xmax = (-((-(q2j * (rm * rm)) + iv.mpf(1)).sqrt()) + iv.mpf(1)) / (q2j * rm)
        xj = vj * xmax; yj = msj * xj
        jac_dxdy = (vj * xmax * xmax) * (t_pi7 * 1008)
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

        p7, dz7r, dz7i = eval_eig("rep7_1m", 7)
        p91, dz91r, dz91i = eval_eig("rep9_1p", 9)
        p92, dz92r, dz92i = eval_eig("rep9_2p", 9)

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

        q92r, q92i = eval_Q("Q_92p", 9); q93r, q93i = eval_Q("Q_93p", 9)
        m92pr = [q92r[a] * inv_rho for a in range(9)]; m92pi = [-q92i[a] * inv_rho for a in range(9)]
        m92mr = m92pi; m92mi = [-x for x in m92pr]
        m93pr = [q93r[a] * inv_rho for a in range(9)]; m93pi = [-q93i[a] * inv_rho for a in range(9)]
        m93mr = m93pi; m93mi = [-x for x in m93pr]

        def rp3(ar, ai, br, bi, cr, ci):
            return (ar * br - ai * bi) * cr - (ar * bi + ai * br) * ci

        phi2 = zero; dz7_2 = zero
        for k in range(7):
            phi2 = phi2 + p7[k] * p7[k]; dz7_2 = dz7_2 + dz7r[k] * dz7r[k] + dz7i[k] * dz7i[k]
        u91_2 = zero; dz91_2 = zero; u92_2 = zero; dz92_2 = zero
        for k in range(9):
            u91_2 = u91_2 + p91[k] * p91[k]; dz91_2 = dz91_2 + dz91r[k] * dz91r[k] + dz91i[k] * dz91i[k]
            u92_2 = u92_2 + p92[k] * p92[k]; dz92_2 = dz92_2 + dz92r[k] * dz92r[k] + dz92i[k] * dz92i[k]
        q92s = zero; q93s = zero
        for a in range(9):
            q92s = q92s + q92r[a] * q92r[a] + q92i[a] * q92i[a]
            q93s = q93s + q93r[a] * q93r[a] + q93i[a] * q93i[a]
        q92r2 = q92s * inv_rho * inv_rho; q93r2 = q93s * inv_rho * inv_rho

        m_sets = [(m92pr, m92pi, dz7r, dz7i), (m93pr, m93pi, dz7r, dz7i),
                  (m92mr, m92mi, dz91r, dz91i), (m92mr, m92mi, dz92r, dz92i),
                  (m93mr, m93mi, dz91r, dz91i), (m93mr, m93mi, dz92r, dz92i)]
        tc = []
        for tid in range(6):
            mr, mi, cr, ci = m_sets[tid]
            acc = zero
            for (a, i, j, w) in t_lists[tid]:
                acc = acc + rp3(mr[a], mi[a], dz7r[i], dz7i[i], cr[j], ci[j]) * w
            tc.append(acc * (-8))

        g7e = dz7_2 * 4
        return [
            phi2 * jac_dA, g7e * jac_dxdy, u91_2 * jac_dA, (dz91_2 * 4) * jac_dxdy,
            u92_2 * jac_dA, (dz92_2 * 4) * jac_dxdy, (q92s * inv_rho) * jac_dxdy, (q93s * inv_rho) * jac_dxdy,
            tc[0] * jac_dxdy, tc[1] * jac_dxdy,
            (q92r2 * g7e) * jac_dxdy, (q93r2 * g7e) * jac_dxdy,
            tc[2] * jac_dxdy, tc[3] * jac_dxdy, tc[4] * jac_dxdy, tc[5] * jac_dxdy,
        ]

    for i in range(N_quad):
        s0 = (iv.mpf(i) + iv.mpf("0.5")) / N_quad
        sb = iv.mpf([i, i + 1]) / N_quad
        for j in range(N_quad):
            v0 = (iv.mpf(j) + iv.mpf("0.5")) / N_quad
            vb = iv.mpf([j, j + 1]) / N_quad
            im = eval_sv(Jet2(s0, iv.mpf(1), iv.mpf(0)), Jet2(v0, iv.mpf(0), iv.mpf(1)))
            ib = eval_sv(Jet2(sb, iv.mpf(1), iv.mpf(0)), Jet2(vb, iv.mpf(0), iv.mpf(1)))
            for k in range(16):
                totals[k] += area_box * (im[k].c00 + err_s * ib[k].c20 + err_v * ib[k].c02 + err_uv * ib[k].c11)
    for k in range(16):
        ck = c99_data[f"tot_{k}"]; pk = totals[k]
        assert ck.a <= pk.b and pk.a <= ck.b, f"C99 vs mpmath.iv mismatch on tot_{k}: C99={ck} vs py={pk}"


# =============================================================================
# 5. Certificate Loader (Strict Mod-7 D_7 Congruences) & C99 Driver
# =============================================================================

def load_cert_iv(cert_path, mutate=None):
    with open(cert_path) as f:
        cert = json.load(f)
    if mutate == "corrupt_D7_mode":
        cert["rep7_1m"]["modes"][0][2] = 1
    elif mutate == "corrupt_lam1":
        cert["rep7_1m"]["lam"] = "1.26"
    elif mutate == "corrupt_lam2":
        cert["rep9_1p"]["lam"] = "2.07"
    elif mutate == "corrupt_7_coeff":
        cert["rep7_1m"]["coeffs"][1] = "0.5"
    elif mutate == "corrupt_Q92_coeff":
        idx0 = next(j for j, md in enumerate(cert["Q_92p"]["modes"]) if md[2] == 0)
        cert["Q_92p"]["coeffs"][idx0] = str(float(cert["Q_92p"]["coeffs"][idx0]) + 0.001)

    M_ang, N_Q = int(cert["M_ang"]), int(cert["N_Q"])
    eig_k_tables = {
        "rep7_1m": {1: 1, 3: 2, 5: 3},
        "rep9_1p": {1: 1, 3: 1, 5: 2, 7: 3},
        "rep9_2p": {1: 1, 3: 2, 5: 2, 7: 3},
    }
    for key, ktab in eig_k_tables.items():
        assert len(cert[key]["modes"]) == len(cert[key]["coeffs"]) > 0
        for kind, pos, m, sgn in cert[key]["modes"]:
            assert isinstance(m, int) and 0 <= m <= M_ang
            if kind == "cos0":
                assert pos == 0 and m % 7 == 0 and sgn == 1, f"D7 congruence failed: {key}.cos0 ({pos},{m},{sgn})"
            elif kind == "pair":
                assert pos in ktab, f"D7 pos failed: {key}.pair ({pos})"
                k = ktab[pos]
                assert m >= 1 and ((m % 7 == k and sgn == 1) or (m % 7 == 7 - k and sgn == -1)), f"D7 congruence failed: {key}.pair"
            else:
                raise AssertionError(f"Invalid mode kind: {kind}")

    q_k_tables = {
        "Q_92p": {1: 1, 3: 2, 5: 2, 7: 3},
        "Q_93p": {1: 1, 3: 2, 5: 3, 7: 3},
    }
    for key, ktab in q_k_tables.items():
        assert len(cert[key]["modes"]) == len(cert[key]["coeffs"]) > 0
        for kind, pos, n, sgn in cert[key]["modes"]:
            assert isinstance(n, int) and 0 <= n <= N_Q
            if kind == "1d":
                assert pos == 0 and (n + 2) % 7 == 0 and sgn == 1, f"D7 congruence failed: {key}.1d"
            elif kind == "2d":
                assert pos in ktab, f"D7 pos failed: {key}.2d ({pos})"
                k = ktab[pos]; r = (n + 2) % 7
                assert (r == k and sgn == -1) or (r == 7 - k and sgn == 1), f"D7 congruence failed: {key}.2d"
            else:
                raise AssertionError(f"Invalid Q kind: {kind}")

    cert_raw = json.loads(json.dumps(cert))
    for key in ("rep7_1m", "rep9_1p", "rep9_2p"):
        cert[key]["lam_iv"] = iv_from_str(cert[key]["lam"])
        cert[key]["coeffs_iv"] = [iv_from_str(s) for s in cert[key]["coeffs"]]
    for key in ("Q_92p", "Q_93p"):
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
    for key in ("rep7_1m", "rep9_1p", "rep9_2p"):
        modes, coeffs = cert_raw[key]["modes"], cert_raw[key]["coeffs"]
        lines.append(f"{cert_raw[key]['lam']} {len(modes)}")
        for (kind, pos, m, sgn), c in zip(modes, coeffs):
            lines.append(f"{0 if kind == 'cos0' else 1} {pos} {m} {sgn} {c}")
    for key in ("Q_92p", "Q_93p"):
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
    bin_path = os.path.join(here, "certify_macbeath_core")
    src_path = os.path.join(here, "certify_macbeath_core.c")
    if not os.path.exists(bin_path) or os.path.getmtime(src_path) > os.path.getmtime(bin_path):
        subprocess.check_call(["clang", "-O3", "-std=c99", "-Wall", "-Wextra", "-Werror", src_path, "-o", bin_path])
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as tf:
        txt_path = tf.name
    try:
        write_cert_txt(cert_raw, t_lists, txt_path)
        out = subprocess.check_output([bin_path, txt_path, str(N_pou), str(N_ov_x), str(N_ov_y), str(N_quad)], text=True)
    finally:
        if os.path.exists(txt_path):
            os.remove(txt_path)
    data = json.loads(out)
    S = iv.mpf(1 << int(data["shift"]))
    parsed = {"ov_boxes": int(data["ov_boxes"])}
    for k, v in data.items():
        if isinstance(v, list) and len(v) == 2:
            parsed[k] = iv.mpf([(iv.mpf(int(v[0])) / S).a, (iv.mpf(int(v[1])) / S).b])
    return parsed


# =============================================================================
# 6. Full Verification Pipeline (Theorems 1 through 6)
# =============================================================================

def run_full_verification(cert_path, thm1=None, N_pou=80, N_ov_x=220, N_ov_y=260, N_quad=36, N_I=4000,
                          mutate=None, do_spot_check=True, cached_c99=None, verbose=True):
    t_start = time.time()
    if thm1 is None:
        thm1 = verify_theorem1_exact_algebra()

    cert, cert_raw = load_cert_iv(cert_path, mutate=mutate)
    N_rad = cert["N_rad"]
    tau_in, tau_out = cert["tau_in_iv"], cert["tau_out_iv"]
    t_max = iv.sqrt(tau_out)
    geom = thm1["geom"]

    # Exact 7-gon 1-ring isolation geometry in mpmath.iv:
    # Outer edges of H_0' = r_3(H_0) are [v_1,v_2], [v_2,v_3], [v_3,v_4], [v_4,v_5] (with opposite vertex v_3 on real axis):
    # - On [v_1,v_2] (and [v_4,v_5]): collinearity of 0, V_0[0], v_1 along arg z = pi/7 gives d(0,v_1) = c_cov + 2*b_half
    #   and angle(0,v_1,v_2) = 2*pi/3 > pi/2, so d(0,z) increases strictly from d_v1 to d_v2.
    # - On [v_2,v_3] (and [v_3,v_4], length 2*b_half): every point is within b_half of an endpoint and d_v3 = 2*a + c_cov > d_v2,
    #   so by the triangle inequality d(0,z) >= d_v2 - b_half > d_v1. Hence min_{z in dU_1} d(0,z) = d_v1!
    c_pi7, s_pi7, t_pi7 = geom["c_pi7"], geom["s_pi7"], geom["t_pi7"]
    a_hyp = iv_acosh(1 / (2 * s_pi7))
    c_cov = iv_acosh(1 / (t_pi7 * iv.sqrt(3)))
    b_half = iv_acosh((2 * c_pi7) / iv.sqrt(3))
    d_v1 = c_cov + 2 * b_half
    ch_v2 = iv_cosh(d_v1) * iv_cosh(2 * b_half) + iv.mpf("0.5") * iv_sinh(d_v1) * iv_sinh(2 * b_half)
    d_v2 = iv_acosh(ch_v2)
    d_v3 = 2 * a_hyp + c_cov
    assert d_v3.a > d_v2.b, "7-gon opposite vertex check d_v3 > d_v2 failed!"
    assert (d_v2 - b_half).a > d_v1.b, "7-gon outer edge [v_2,v_3] triangle inequality check d_v2 - b > d_v1 failed!"
    d_ring2_lo = iv.mpf((d_v1 + a_hyp).a)
    r_out = iv.log((1 + t_max) / (1 - t_max))
    r_inj = iv_acosh(thm1["t_sys"] / 2)
    r0_cmv = iv.mpf(3) / 20  # 0.15
    assert r_out.b < r_inj.a, "R_out must be < inj(X_7)!"
    assert d_ring2_lo.a > (2 * r_out).b, "7-gon 1-ring isolation failed!"
    assert (c_cov + r0_cmv).b < r_out.a, "B(x, r0) must stay inside B(0, R_out)!"

    t_lists = [
        tensor_to_terms(thm1["W92p"][0], sym_ij=True),
        tensor_to_terms(thm1["W93p"][0], sym_ij=True),
        tensor_to_terms(thm1["C21"][0], sym_ij=False),
        tensor_to_terms(thm1["C22"][0], sym_ij=False),
        tensor_to_terms(thm1["C31"][0], sym_ij=False),
        tensor_to_terms(thm1["C32"][0], sym_ij=False),
    ]
    a_dict = {key: [radial_poly_iv(cert[key]["lam_iv"], md[2], N_rad) for md in cert[key]["modes"]]
              for key in ("rep7_1m", "rep9_1p", "rep9_2p")}

    t1 = time.time()
    if cached_c99 is not None:
        c99 = dict(cached_c99); dt_c99 = 0.0
    else:
        c99 = run_c99_core(cert_raw, t_lists, N_pou=N_pou, N_ov_x=N_ov_x, N_ov_y=N_ov_y, N_quad=N_quad)
        dt_c99 = time.time() - t1

    assert c99["eta"].a <= thm1["eta1"].b and thm1["eta1"].a <= c99["eta"].b
    assert c99["y9"].a <= thm1["y9_1"].b and thm1["y9_1"].a <= c99["y9"].b
    assert c99["max_tau0"].b < tau_in.a, f"Covering failed: max tau0 = {fmt_hi(c99['max_tau0'])}"
    assert c99["min_tau_other"].a > tau_out.b, f"3-chart isolation failed: min tau_other = {fmt_lo(c99['min_tau_other'])}"

    if do_spot_check:
        ts = time.time()
        cross_check_c99_vs_mpmath(cert, geom, a_dict, t_lists, c99, N_quad=4)
        if verbose:
            print(f"\n[Cross-Check] Independent Python mpmath.iv Jet2 check matched C99 16/16 integrals ({time.time()-ts:.2f}s)!")

    grad_chi_sum, lap_chi_sum = c99["grad_chi_sum"], c99["lap_chi_sum"]
    dD1, dgD1 = c99["dD1"], c99["dgD1"]
    dD2, dgD2 = c99["dD2"], c99["dgD2"]
    dD3, dgD3 = c99["dD3"], c99["dgD3"]
    dmu92_ov, dmu93_ov = c99["dmu92_ov"], c99["dmu93_ov"]
    totals = [c99[f"tot_{k}"] for k in range(16)]
    if mutate == "zero_c92":
        totals[8] = iv.mpf(0)
    elif mutate == "zero_c93":
        totals[9] = iv.mpf(0)

    if verbose:
        print(f"\n=== THEOREM 2: Quasimodes, 3-Chart Covering & Heat-Kernel Completeness (C99 i128 + mpmath.iv) ===")
        print(f"  [7-Gon 1-Ring Isolation] R_out <= {fmt_hi(r_out, 7)} < r_inj >= {fmt_lo(r_inj, 7)}, "
              f"2*R_out <= {fmt_hi(2*r_out, 7)} < d_v1+a >= {fmt_lo(d_ring2_lo, 7)} "
              f"(d_v3 >= {fmt_lo(d_v3, 7)} > d_v2 <= {fmt_hi(d_v2, 7)}, d_v2-b >= {fmt_lo(d_v2-b_half, 7)} > d_v1 <= {fmt_hi(d_v1, 7)}), "
              f"c_cov+3/20 <= {fmt_hi(c_cov+r0_cmv, 7)} < R_out")
        print(f"  [C99 Zero-Float Core ({dt_c99:.2f}s): N_pou={N_pou}, L_+={c99['ov_boxes']} boxes, N_quad={N_quad}x{N_quad}]")
        print(f"    max tau(T,0) <= {fmt_hi(c99['max_tau0'], 7)} < {cert['tau_in']}, min tau(T,other) >= {fmt_lo(c99['min_tau_other'], 7)} > {cert['tau_out']}")
        print(f"    sum ||grad chi|| <= {fmt_hi(grad_chi_sum, 6)}, sum ||Delta chi|| <= {fmt_hi(lap_chi_sum, 6)}")
        print(f"    rep7_1m: ||D||_inf <= {fmt_hi(dD1, 5)}, ||grad D||_inf <= {fmt_hi(dgD1, 5)}")
        print(f"    rep9_1p: ||D||_inf <= {fmt_hi(dD2, 5)}, ||grad D||_inf <= {fmt_hi(dgD2, 5)}")
        print(f"    rep9_2p: ||D||_inf <= {fmt_hi(dD3, 5)}, ||grad D||_inf <= {fmt_hi(dgD3, 5)}")
        print(f"    Q_92+:   ||mu_ov|| <= {fmt_hi(dmu92_ov, 5)}, Q_93+: ||mu_ov|| <= {fmt_hi(dmu93_ov, 5)}")

    # Exact 2-monomial polynomial Laplacian residuals on B(0, sqrt(tau_out)):
    dpoly1 = poly_laplacian_residual_bound(cert["rep7_1m"]["modes"], cert["rep7_1m"]["coeffs_iv"], a_dict["rep7_1m"], N_rad, t_max, 7)
    dpoly2 = poly_laplacian_residual_bound(cert["rep9_1p"]["modes"], cert["rep9_1p"]["coeffs_iv"], a_dict["rep9_1p"], N_rad, t_max, 9)
    dpoly3 = poly_laplacian_residual_bound(cert["rep9_2p"]["modes"], cert["rep9_2p"]["coeffs_iv"], a_dict["rep9_2p"], N_rad, t_max, 9)

    # Per-component L^2 norms and Dirichlet energies (Area(X_7) = 24*pi!):
    norm_phi0 = iv.sqrt(totals[0] / 7); dir_phi0 = totals[1] / 7
    norm_91p0 = iv.sqrt(totals[2] / 9); dir_91p0 = totals[3] / 9
    norm_92p0 = iv.sqrt(totals[4] / 9); dir_92p0 = totals[5] / 9
    norm_Q920 = iv.sqrt(totals[6] / 9); norm_Q930 = iv.sqrt(totals[7] / 9)

    def quasimode_bounds(dpoly, dD, dgD, norm0, dir0, dim_d):
        dn = iv.sqrt(24 * iv.pi / dim_d) * dD
        norm_tilde_lo = iv.mpf((norm0 - dn).a)
        assert norm_tilde_lo > 0, "Glued norm lower bound nonpositive!"
        dres_inf = dpoly + lap_chi_sum * dD + 2 * grad_chi_sum * dgD
        eps = iv.mpf((iv.sqrt(24 * iv.pi / dim_d) * dres_inf / norm_tilde_lo).b)
        dgrad = iv.sqrt(24 * iv.pi / dim_d) * (grad_chi_sum * dD + dgD)
        grad_norm0 = iv.sqrt(dir0) / norm0
        err_H1_glue = iv.mpf(((dgrad + dn * grad_norm0) / norm_tilde_lo).b)
        err_L2_glue = iv.mpf((2 * dn / norm_tilde_lo).b)
        beta_hi = iv.mpf((((iv.sqrt(dir0) + dgrad) / norm_tilde_lo) ** 2).b)
        return eps, norm_tilde_lo, err_L2_glue, err_H1_glue, beta_hi, grad_norm0

    eps1, _, eL2_g1, eH1_g1, _, grad_phi0_norm = quasimode_bounds(dpoly1, dD1, dgD1, norm_phi0, dir_phi0, 7)
    eps2, _, _, eH1_g2, beta_91p_hi, _ = quasimode_bounds(dpoly2, dD2, dgD2, norm_91p0, dir_91p0, 9)
    eps3, _, _, eH1_g3, beta_92p_hi, _ = quasimode_bounds(dpoly3, dD3, dgD3, norm_92p0, dir_92p0, 9)

    lam1_encl = iv.mpf([(cert["rep7_1m"]["lam_iv"] - eps1).a, (cert["rep7_1m"]["lam_iv"] + eps1).b])
    lam2_encl = iv.mpf([(cert["rep9_1p"]["lam_iv"] - eps2).a, (cert["rep9_1p"]["lam_iv"] + eps2).b])
    lam5_encl = iv.mpf([(cert["rep9_2p"]["lam_iv"] - eps3).a, (cert["rep9_2p"]["lam_iv"] + eps3).b])
    assert eps1.b < 1e-2, f"rep7_1m quasimode residual too large: {fmt_hi(eps1, 6)}"
    assert eps2.b < 1e-2, f"rep9_1p quasimode residual too large: {fmt_hi(eps2, 6)}"
    assert eps3.b < 2e-2, f"rep9_2p quasimode residual too large: {fmt_hi(eps3, 6)}"

    # Zero-enumeration ball-packing heat trace at t = 9/10 = 0.90:
    r_inj_use = iv.mpf("2.10") if mutate == "weaken_systole" else r_inj
    ht = certify_heat_trace_completeness_macbeath(iv.mpf(lam1_encl.b), iv.mpf(lam2_encl.b), iv.mpf(lam5_encl.b), r_inj_use, N_I=N_I)
    assert ht["lam_other_lo"].a > lam1_encl.b, (
        f"Heat trace failed to isolate lam1: {fmt_lo(ht['lam_other_lo'], 6)} <= {fmt_hi(lam1_encl, 6)}"
    )

    lam_next_lo = iv.mpf(min(lam2_encl.a, ht["lam_other_lo"].a))
    d_gap = iv.mpf((lam_next_lo - cert["rep7_1m"]["lam_iv"].b))
    assert d_gap.a > 0.35, f"Spectral gap too small: {fmt_lo(d_gap, 6)}"

    s_proj = iv.mpf((eps1 / d_gap).b)
    err_phi_L2_spec = iv.mpf((iv.sqrt(2) * s_proj).b)
    err_phi_H1_spec = iv.mpf(iv.sqrt(lam1_encl.b * (s_proj**4) + (lam_next_lo / (d_gap * d_gap)) * (eps1 * eps1)).b)
    Delta0_phi = iv.mpf((err_phi_L2_spec + eL2_g1).b)
    Delta1_phi = iv.mpf((err_phi_H1_spec + eH1_g1).b)

    if verbose:
        print(f"  [Quasimodes] eps1 <= {fmt_hi(eps1, 5)}, eps2 <= {fmt_hi(eps2, 5)}, eps3 <= {fmt_hi(eps3, 5)}")
        print(f"  [Heat Trace t=0.90] tr <= {fmt_hi(ht['tr_upper'], 8)}, known(1+7+9+9) >= {fmt_lo(ht['known_lo'], 8)}, "
              f"lam_other > {fmt_lo(ht['lam_other_lo'], 6)} > lam1!")
        print(f"  [THEOREM 2 PASSED] Exact m1 = 7 (7_1-), lam1 in [{fmt_lo(lam1_encl, 9)}, {fmt_hi(lam1_encl, 9)}], "
              f"lam(9_1+) in [{fmt_lo(lam2_encl, 9)}, {fmt_hi(lam2_encl, 9)}], "
              f"lam(9_2+) in [{fmt_lo(lam5_encl, 9)}, {fmt_hi(lam5_encl, 9)}], Delta0_phi <= {fmt_hi(Delta0_phi, 5)}, Delta1_phi <= {fmt_hi(Delta1_phi, 5)}")

    # --- THEOREM 3: Certified O(9)-Invariant L^infty(X_7\d; C^9) Holomorphic Q_+ = 9_2^+ + 9_3^+ & Q_- = 9_2^- + 9_3^- ---
    R0 = (iv.exp(r0_cmv) - 1) / (iv.exp(r0_cmv) + 1)
    area_r0 = 2 * iv.pi * (iv_cosh(r0_cmv) - 1)
    C_cmv = 1 / (2 * iv.sqrt(iv.pi) * R0 * (1 - R0 * R0))

    def certify_Q_subspace(dmu_ov, norm_Q0, q_rho2_max, label):
        eps_dbar = iv.mpf((iv.sqrt(24 * iv.pi) / 2 * grad_chi_sum * dmu_ov).b)
        err_boch = iv.mpf((iv.sqrt(2) * eps_dbar).b)
        err_mu_un = iv.mpf((C_cmv * (iv.sqrt(area_r0) * dmu_ov + err_boch)).b)
        dnorm = iv.mpf(((err_boch + iv.sqrt(24 * iv.pi) * dmu_ov) / iv.sqrt(9)).b)
        norm_ex = iv.mpf([(norm_Q0 - dnorm).a, (norm_Q0 + dnorm).b])
        assert norm_ex.a > 0, f"Exact {label} norm lower bound nonpositive!"
        mu0_max_un = iv.sqrt(iv.mpf(q_rho2_max.b))
        mu0_norm_inf = iv.mpf((mu0_max_un / norm_Q0.a).b)
        Delta_mu = iv.mpf(((err_mu_un + mu0_max_un * dnorm / norm_Q0.a) / norm_ex.a).b)
        mu_ex_max = iv.mpf((mu0_norm_inf + Delta_mu).b)
        assert Delta_mu.b < 1e-2, f"Holomorphic {label} L^inf error too large: {fmt_hi(Delta_mu, 6)}"
        return eps_dbar, err_boch, Delta_mu, mu_ex_max, mu0_norm_inf

    ed92, eb92, Dmu92, mu92_max, mu920_max = certify_Q_subspace(dmu92_ov, norm_Q920, c99["Q92_rho2_max"], "Q_92+")
    ed93, eb93, Dmu93, mu93_max, mu930_max = certify_Q_subspace(dmu93_ov, norm_Q930, c99["Q93_rho2_max"], "Q_93+")
    if verbose:
        print(f"\n=== THEOREM 3: Certified O(9)-Invariant L^infty(X_7; C^9) Holomorphic Q_+ (9_2^+ + 9_3^+) & Q_- ===")
        print(f"  Q_92+: ||L_2 q_hat||_{{K^1(C^9)}} <= {fmt_hi(ed92, 5)}, ||q_hat-q||_{{K^2(C^9)}} <= {fmt_hi(eb92, 5)}, "
              f"Delta_mu92 <= {fmt_hi(Dmu92, 5)}, ||mu92||_inf <= {fmt_hi(mu92_max, 6)}")
        print(f"  Q_93+: ||L_2 q_hat||_{{K^1(C^9)}} <= {fmt_hi(ed93, 5)}, ||q_hat-q||_{{K^2(C^9)}} <= {fmt_hi(eb93, 5)}, "
              f"Delta_mu93 <= {fmt_hi(Dmu93, 5)}, ||mu93||_inf <= {fmt_hi(mu93_max, 6)}")

    # --- THEOREM 4: Certified First-Order Conical Splitting on Entire 18D J-Even Subspace Q_+ = 9_2^+ + 9_3^+ ---
    gphi_ex_hi = iv.sqrt(iv.mpf(lam1_encl.b))
    gphi0_hi = iv.mpf(grad_phi0_norm.b)
    E_ent92 = iv.mpf((2 * Dmu92 * (gphi_ex_hi ** 2) + 2 * mu920_max * Delta1_phi * (gphi_ex_hi + gphi0_hi)).b)
    E_ent93 = iv.mpf((2 * Dmu93 * (gphi_ex_hi ** 2) + 2 * mu930_max * Delta1_phi * (gphi_ex_hi + gphi0_hi)).b)

    I92_poly = totals[8] / (norm_Q920 * norm_phi0 * norm_phi0)
    I93_poly = totals[9] / (norm_Q930 * norm_phi0 * norm_phi0)
    err_I92 = iv.mpf((thm1["W92p"][2] * E_ent92).b)
    err_I93 = iv.mpf((thm1["W93p"][2] * E_ent93).b)
    I92_ex = iv.mpf([(I92_poly - err_I92).a, (I92_poly + err_I92).b])
    I93_ex = iv.mpf([(I93_poly - err_I93).a, (I93_poly + err_I93).b])

    c92_s = I92_ex / (iv.sqrt(9) * thm1["W92p"][1])
    c93_s = I93_ex / (iv.sqrt(9) * thm1["W93p"][1])
    c92_lo = iv.mpf(max(iv.mpf(0).a, c92_s.a, (-c92_s).a)); c92_hi = iv_abs_max(c92_s)
    c93_lo = iv.mpf(max(iv.mpf(0).a, c93_s.a, (-c93_s).a)); c93_hi = iv_abs_max(c93_s)

    assert c92_lo.a > 0.030, f"THEOREM 4 FAILED (9_2+): |c_92+^AB| in [{fmt_lo(c92_lo,6)}, {fmt_hi(c92_hi,6)}] not > 0.030!"
    assert c93_lo.a > 0.45,  f"THEOREM 4 FAILED (9_3+): |c_93+^AB| in [{fmt_lo(c93_lo,6)}, {fmt_hi(c93_hi,6)}] not > 0.45!"
    c_cone_lo = iv.mpf((min(c92_lo.a, c93_lo.a) / iv.sqrt(42)).a)
    assert c_cone_lo.a > 0.004, f"THEOREM 4 FAILED: Q_+ conical slope {fmt_lo(c_cone_lo, 6)} not > 0.004!"

    if verbose:
        print(f"\n=== THEOREM 4: Certified First-Order Conical Splitting on 18D Q_+ = 9_2^+ + 9_3^+ ===")
        print(f"  E_entry(9_2+) <= {fmt_hi(E_ent92, 5)}, E_entry(9_3+) <= {fmt_hi(E_ent93, 5)}")
        print(f"  |c_92+^AB| in [{fmt_lo(c92_lo, 9)}, {fmt_hi(c92_hi, 9)}] > 0.030 > 0!")
        print(f"  |c_93+^AB| in [{fmt_lo(c93_lo, 9)}, {fmt_hi(c93_hi, 9)}] > 0.45 > 0!")
        print(f"  [THEOREM 4 PASSED] Q_+ linear cone: lambda_min(M(v)) <= -{fmt_lo(c_cone_lo, 8)} * ||v||_2 < 0!")

    # --- THEOREM 5: Certified Negative Second-Order Parabolic Trace on Entire 18D Q_- = 9_2^- + 9_3^- ---
    Fphi_0 = c99["Fphi_raw_range"] / (7 * norm_phi0 * norm_phi0)
    mean_24pi = iv.mpf(1) / (24 * iv.pi)
    Fphi_osc_inf = iv_abs_max(Fphi_0 - mean_24pi)

    def certify_parabolic_trace(Dmu_q, mu_max_q, mu0_max_q, norm_Qq,
                                tot_T1, tot_I1, tot_I2, C1_info, C2_info, label, bad_gamma=False):
        # 1. T_1 upper bound:
        T1_poly = (2 * tot_T1) / (7 * 9 * norm_Qq * norm_Qq * norm_phi0 * norm_phi0)
        err_T1 = iv.mpf(((iv.mpf(2) / 9) * (Dmu_q * (mu_max_q + mu0_max_q) * (gphi_ex_hi ** 2)
                         + (mu0_max_q ** 2) * Delta1_phi * (gphi_ex_hi + gphi0_hi))).b)
        T1_hi = iv.mpf((T1_poly + err_T1).b)

        # 2. Zero-PDE |T_2| upper bound:
        M_mu = (mu_max_q * mu_max_q) / 9
        T2_hi = iv.mpf((lam1_encl.b * (2 * M_mu * Delta0_phi + iv.sqrt(24 * iv.pi * M_mu) * Fphi_osc_inf)).b)

        # 3. Decoupled 2-term variational resolvent bound using exact C^2 glued quasimodes (9_1+, 9_2+) in (E_0 + E_{lam1})^perp:
        def var_term(tot_I, C_info, norm_e0, beta_e_hi, err_H1_e):
            _, nC, l1C = C_info
            I_poly = tot_I / (norm_Qq * norm_phi0 * norm_e0)
            E_e = iv.mpf((2 * Dmu_q * gphi_ex_hi * iv.sqrt(beta_e_hi)
                          + 2 * mu0_max_q * (Delta1_phi * iv.sqrt(beta_e_hi) + gphi0_hi * err_H1_e)).b)
            err_I = iv.mpf((l1C * E_e).b)
            I_ex = iv.mpf([(I_poly - err_I).a, (I_poly + err_I).b])
            A_q = (nC * nC) * (beta_e_hi - lam1_encl.a) / (7 * 9)
            if bad_gamma:
                g_num = 0; gam = iv.mpf(0)
            else:
                I_mid = mp.mpf(I_ex.mid)
                den_mid = mp.mpf((nC * nC * (beta_e_hi - lam1_encl.a)).mid)
                g_num = int(round(float(-I_mid / den_mid) * 1000000))
                gam = iv.mpf(g_num) / 1000000
            g_str = f"{'-' if g_num < 0 else '+'}{abs(g_num) // 1000000}.{abs(g_num) % 1000000:06d}"
            assert iv_from_str(g_str).a <= gam.b and gam.a <= iv_from_str(g_str).b
            Q_val = A_q * gam * gam + (2 * I_ex * gam) / (7 * 9)
            return iv.mpf(Q_val.b), g_str, I_ex

        Q1_hi, g1, _ = var_term(tot_I1, C1_info, norm_91p0, beta_91p_hi, eH1_g2)
        Q2_hi, g2, _ = var_term(tot_I2, C2_info, norm_92p0, beta_92p_hi, eH1_g3)
        tau_hi = iv.mpf((T1_hi + T2_hi + Q1_hi + Q2_hi).b)
        assert tau_hi.b < -0.008, f"THEOREM 5 FAILED ({label}): trace upper bound {fmt_hi(tau_hi, 7)} not < -0.008!"
        return {"T1_hi": T1_hi, "T2_hi": T2_hi, "Q1_hi": Q1_hi, "Q2_hi": Q2_hi, "tau_hi": tau_hi, "g1": g1, "g2": g2}

    t92m = certify_parabolic_trace(Dmu92, mu92_max, mu920_max, norm_Q920,
                                   totals[10], totals[12], totals[13], thm1["C21"], thm1["C22"], "9_2-",
                                   bad_gamma=(mutate == "bad_gamma_92"))
    t93m = certify_parabolic_trace(Dmu93, mu93_max, mu930_max, norm_Q930,
                                   totals[11], totals[14], totals[15], thm1["C31"], thm1["C32"], "9_3-",
                                   bad_gamma=(mutate == "bad_gamma_93"))

    if verbose:
        print(f"\n=== THEOREM 5: Certified Negative 2nd-Order Parabolic Trace on 18D Q_- = 9_2^- + 9_3^- ===")
        print(f"  ||F_phi0 - 1/(24*pi)||_inf <= {fmt_hi(Fphi_osc_inf, 6)}, beta(9_1+) <= {fmt_hi(beta_91p_hi, 7)}, beta(9_2+) <= {fmt_hi(beta_92p_hi, 7)}")
        print(f"  Q_-(9_2-): T_1 <= {fmt_hi(t92m['T1_hi'], 7)}, |T_2| <= {fmt_hi(t92m['T2_hi'], 6)}, "
              f"Q(9_1+) <= {fmt_hi(t92m['Q1_hi'], 7)} (g={t92m['g1']}), "
              f"Q(9_2+) <= {fmt_hi(t92m['Q2_hi'], 7)} (g={t92m['g2']}) ==> tau_92- <= {fmt_hi(t92m['tau_hi'], 8)} < -0.008 < 0!")
        print(f"  Q_-(9_3-): T_1 <= {fmt_hi(t93m['T1_hi'], 7)}, |T_2| <= {fmt_hi(t93m['T2_hi'], 6)}, "
              f"Q(9_1+) <= {fmt_hi(t93m['Q1_hi'], 7)} (g={t93m['g1']}), "
              f"Q(9_2+) <= {fmt_hi(t93m['Q2_hi'], 7)} (g={t93m['g2']}) ==> tau_93- <= {fmt_hi(t93m['tau_hi'], 8)} < -0.008 < 0!")
        print(f"\n==========================================================================")
        print(f"THEOREM 6 (MAIN THEOREM — ALL ASSERTIONS PASSED in {time.time() - t_start:.2f}s):")
        print(f"  Macbeath's surface X_7 is a STRICT LOCAL MAXIMUM of lambda_1 in 36D T_7!")
        print(f"  * Exact m_1(X_7) = 7 (7_1-), lambda_1 in [{fmt_lo(lam1_encl, 9)}, {fmt_hi(lam1_encl, 9)}], lambda_other > {fmt_lo(ht['lam_other_lo'], 6)}")
        print(f"  * Excited quasimodes: lam(9_1+) in [{fmt_lo(lam2_encl, 9)}, {fmt_hi(lam2_encl, 9)}], lam(9_2+) in [{fmt_lo(lam5_encl, 9)}, {fmt_hi(lam5_encl, 9)}]")
        print(f"  * 18D Q_+ (9_2^+ + 9_3^+) 1st-order cone: |c_92+^AB| >= {fmt_lo(c92_lo, 9)}, |c_93+^AB| >= {fmt_lo(c93_lo, 9)}, slope <= -{fmt_lo(c_cone_lo, 8)}*||v||")
        print(f"  * 18D Q_- (9_2^- + 9_3^-) 2nd-order trace: tau_92- <= {fmt_hi(t92m['tau_hi'], 8)} < 0, tau_93- <= {fmt_hi(t93m['tau_hi'], 8)} < 0")
        print(f"==========================================================================")

    return {
        "thm1": thm1, "c99": c99, "lam1": lam1_encl, "lam2": lam2_encl, "lam5": lam5_encl,
        "c92": (c92_lo, c92_hi), "c93": (c93_lo, c93_hi), "t92m": t92m, "t93m": t93m,
    }


def run_mutation_tests(cert_path, thm1, clean_c99):
    print("\n=== RUNNING 10 ADVERSARIAL MUTATION TESTS (EACH HITTING ITS TARGET THEOREM) ===")
    mutations = [
        ("corrupt_D7_mode",   "Injected non-D7 mode m=1 in rep7_1m.cos0",    True,  "D7 congruence failed"),
        ("corrupt_lam1",      "Corrupted lambda_1 = 1.26",                   False, "rep7_1m quasimode residual"),
        ("corrupt_lam2",      "Corrupted lambda_2 = 2.07",                   False, "rep9_1p quasimode residual"),
        ("corrupt_7_coeff",   "Corrupted rep7_1m polynomial coefficient",    False, "rep7_1m quasimode residual"),
        ("corrupt_Q92_coeff", "Corrupted Q_92+ n=0 leading coeff (+0.001)", False, "Holomorphic Q_92+"),
        ("weaken_systole",    "Weakened systole r_inj = 2.10",               True,  "Heat trace failed"),
        ("zero_c92",          "Zeroed 9_2+ splitting integral",              True,  "THEOREM 4 FAILED (9_2+)"),
        ("zero_c93",          "Zeroed 9_3+ splitting integral",              True,  "THEOREM 4 FAILED (9_3+)"),
        ("bad_gamma_92",      "Disabled variational trial on Q_-(9_2-)",     True,  "THEOREM 5 FAILED (9_2-)"),
        ("bad_gamma_93",      "Disabled variational trial on Q_-(9_3-)",     True,  "THEOREM 5 FAILED (9_3-)"),
    ]
    for mut_key, desc, reuse_c99, expected_substr in mutations:
        caught = False; reason = ""
        if mut_key == "corrupt_Q92_coeff":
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
    parser = argparse.ArgumentParser(description="Rigorous interval verifier for Macbeath's surface X_7 strict local maximality in T_7.")
    parser.add_argument("--mutation-test", action="store_true", help="Also run 10 targeted adversarial mutation tests.")
    parser.add_argument("--cert", default=os.path.join(os.path.dirname(__file__), "macbeath_certificates.json"))
    args = parser.parse_args()

    res = run_full_verification(args.cert, verbose=True)
    if args.mutation_test:
        run_mutation_tests(args.cert, res["thm1"], res["c99"])


if __name__ == "__main__":
    main()
