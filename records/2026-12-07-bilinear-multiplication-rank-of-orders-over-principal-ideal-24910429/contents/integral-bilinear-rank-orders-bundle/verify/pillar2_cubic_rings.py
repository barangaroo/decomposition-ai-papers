"""Pillar 2 Verification — Theorem 2 (Complete Classification of All Rank-3 Commutative Rings):
1. Pure cubics Z[y]/(y^3 - m): symbolic Z[k] linear rank-5 schemes for all 4 non-obstructed
   classes mod 12 (2k+1, 12k+8, 12k+4, 12k) + direct sweep over m in [-100, 100].
2. General monic cubics Z[y]/(y^3 + P y^2 + Q y + R): symbolic Z[p,q,r] Families A, B, C,
   universal rank-6, universal split rank-4 (eps = +-1), reducible rank-5, exhaustive verification
   of all 1,728 residue classes mod 12 (760 rank-<=5, 968 rank-6 obstructed), 5-arc non-existence
   in P^2(F_2) and P^2(F_3), and Hasse-failure witnesses A1 = Z[y]/(y^3+y^2+2y) and A2 = Z[y]/(y(y-1)(y-3)).
3. All rank-3 Delone-Faddeev rings R(a, b, c, d): symbolic associativity & GL_2(D) isomorphism
   matrices (M_S, M_{T_lam}, M_{J_delta}), universal homogenized 2-parameter family over Q(a,b,c,d,u,w),
   linear Z[ap,bp,cp,dp] Families DF-A, DF-B, DF-C, exhaustive 2-step constructive proof over all
   20,736 residue classes mod 12 (13,000 rank-<=5, 7,736 rank-6 obstructed), rank-3 (Z^3), rank-4 (Z x S),
   reducible symmetric rank-5, and non-monogenic Hasse-failure witness R(0, 3, 1, 2).
4. Explicit tamper / mutation tests confirming assertions genuinely reject corrupted witnesses.

Zero floating-point arithmetic anywhere.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd
import time
import sympy as sp


# ==============================================================================
# 1. Pure Cubics Z[y]/(y^3 - m)
# ==============================================================================

def pure_family_odd(k):
    return [
        ((0, -1, 1), (0, 1, 0), (2 * k + 1, -k, -1)),
        ((0, -1, -1), (-1, -k - 1, -(2 * k + 1)), (0, 1, 0)),
        ((1, 0, 0), (1, 1, 1), (1, -1, 1)),
        ((-1, 0, 1), (1, 1, 0), (0, -1, 1)),
        ((1, -(2 * k + 1), 0), (0, 1, 1), (-1, 1, 0)),
    ]


def pure_family_12k8(k):
    return [
        ((1, 2 * k + 2, 6 * k + 4), (0, 0, 1), (2 * k + 4, 2, 1)),
        ((1, 1, 0), (0, 1, -2), (4, 1, 0)),
        ((1, k + 2, -(3 * k + 2)), (1, -4, 4 - 2 * k), (1, 0, 0)),
        ((0, 1, 0), (1, -1, -(4 * k + 2)), (-(4 * k + 4), 1, -1)),
        ((0, 1, 1), (1, 0, -(6 * k + 4)), (3 * k + 2, 0, 1)),
    ]


def pure_family_12k4(k):
    return [
        ((1, 2 * k, -(6 * k + 2)), (0, 0, 1), (2 - 2 * k, -2, 1)),
        ((1, -1, 0), (0, -1, -2), (4, -1, 0)),
        ((1, k - 1, 3 * k + 1), (1, 4, 2 * k + 6), (1, 0, 0)),
        ((0, -1, 0), (1, 1, 4 * k + 2), (4 * k, -1, -1)),
        ((0, -1, 1), (1, 0, 6 * k + 2), (-(3 * k + 1), 0, 1)),
    ]


def pure_family_12k(k):
    return [
        ((0, 1, -3), (1, 2, 6 - 3 * k), (-6 * k, -2, -1)),
        ((0, 1, -2), (1, 3, 18 - 4 * k), (4 * k, 3, 1)),
        ((1, k - 12, k + 18), (0, 0, 1), (2 * k, 6, 1)),
        ((1, -5, 6), (0, 1, -6), (0, 1, 0)),
        ((1, 2 * k, -10 * k), (1, 0, -2 * k), (1, 0, 0)),
    ]


def verify_pure_cubics():
    k = sp.Symbol('k')
    families = [
        ("m = 2k+1", lambda x: 2 * x + 1, pure_family_odd),
        ("m = 12k+8", lambda x: 12 * x + 8, pure_family_12k8),
        ("m = 12k+4", lambda x: 12 * x + 4, pure_family_12k4),
        ("m = 12k", lambda x: 12 * x, pure_family_12k),
    ]
    for name, m_fn, f_fn in families:
        m_sym = m_fn(k)
        terms = f_fn(k)
        for a, b, c in terms:
            for vec in (a, b, c):
                for e in vec:
                    p = sp.Poly(sp.expand(e), k)
                    assert p.degree() <= 1 and all(cf.is_Integer for cf in p.all_coeffs())
        for i, j, l in product(range(3), repeat=3):
            want = (m_sym if i + j >= 3 else 1) if (i + j) % 3 == l else 0
            got = sp.expand(sum(a[i] * b[j] * c[l] for a, b, c in terms))
            assert sp.simplify(got - want) == 0, f"{name} mismatch at {(i, j, l)}"
    checked = 0
    for m in range(-100, 101):
        if m % 4 == 2:
            continue
        if m % 2 == 1:
            terms = pure_family_odd((m - 1) // 2)
        elif m % 12 == 0:
            terms = pure_family_12k(m // 12)
        elif m % 12 == 4:
            terms = pure_family_12k4((m - 4) // 12)
        else:
            terms = pure_family_12k8((m - 8) // 12)
        for i, j, l in product(range(3), repeat=3):
            want = (m if i + j >= 3 else 1) if (i + j) % 3 == l else 0
            assert sum(a[i] * b[j] * c[l] for a, b, c in terms) == want
        checked += 1
    assert checked == 151
    print(f"  [OK] 2.1 Pure cubics y^3 - m: all 4 linear Z[k] families verified symbolically + {checked} direct m in [-100, 100].")


# ==============================================================================
# 2. General Monic Cubics Z[y]/(y^3 + P y^2 + Q y + R)
# ==============================================================================

def cubic_tensor(P, Q, R):
    y3 = (-R, -Q, -P)
    y4 = (P * R, P * Q - R, P * P - Q)
    T = [[[0] * 3 for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            s = i + j
            if s < 3:
                T[i][j][s] = 1
            elif s == 3:
                for l in range(3):
                    T[i][j][l] = y3[l]
            else:
                for l in range(3):
                    T[i][j][l] = y4[l]
    return T


def check_monic_terms(terms, P, Q, R, mod=None):
    T = cubic_tensor(P, Q, R)
    for i, j, l in product(range(3), repeat=3):
        got = sum(a[i] * b[j] * c[l] for a, b, c in terms)
        diff = got - T[i][j][l]
        if mod is not None:
            assert int(diff) % mod == 0
        elif isinstance(diff, (int, F)):
            assert diff == 0
        else:
            assert sp.simplify(sp.expand(diff)) == 0


def monic_family_A(pv, qv, rv):
    return [
        ((0, 1, 2 - pv), (1, -3, 3 * pv - 3 * qv + 3 * rv - 6), (-2 * rv, 3 - pv, -1)),
        ((0, 1, 3 - pv), (1, -2, 2 * pv - 4 * qv + 6 * rv - 6), (3 * rv, pv - 2, 1)),
        ((1, qv - 3 * rv, -pv * qv + 3 * pv * rv - pv + 4 * qv - 12 * rv + 5), (0, 0, 1), (6 * rv, pv - 1, 1)),
        ((1, 5 - pv, pv * pv - 6 * pv - 2 * qv + 5), (0, 1, 1 - pv), (0, 1, 0)),
        ((1, -rv, pv * rv - 5 * rv), (1, 0, -6 * rv), (1, 0, 0)),
    ]


def monic_family_B(pv, qv, rv):
    return [
        ((0, 1, 3 - pv), (1, -4, 6 * pv - 4 * qv + 6 * rv - 16), (-3 * rv, 4 - pv, -1)),
        ((0, 1, 4 - pv), (1, -3, 6 * pv - 6 * qv + 12 * rv - 18), (4 * rv, pv - 3, 1)),
        ((1, -pv + 2 * qv - 6 * rv + 2, pv * pv - 2 * pv * qv + 6 * pv * rv - 9 * pv + 10 * qv - 30 * rv + 24), (0, 0, 1), (6 * rv, pv - 2, 1)),
        ((1, 7 - pv, pv * pv - 8 * pv - 2 * qv + 12), (0, 1, 2 - pv), (0, 1, 0)),
        ((1, -rv, pv * rv - 7 * rv), (1, 0, -6 * rv), (1, 0, 0)),
    ]


def monic_family_C(pv, qv, rv):
    return [
        ((0, 1, 1 - 2 * pv), (1, -3, -6 * pv + 2 * qv - 4 * rv + 14), (-4 * rv - 2, 2 - 2 * pv, -1)),
        ((0, 1, 2 - 2 * pv), (1, -2, -2 * pv + qv - 3 * rv + 4), (6 * rv + 3, 2 * pv - 1, 1)),
        ((1, -6 * pv + qv - rv + 9, 12 * pv * pv - 2 * pv * qv + 2 * pv * rv - 18 * pv - 2 * qv + 2 * rv + 6), (0, 0, 1), (2 * rv + 1, 2 * pv - 5, 1)),
        ((1, 4 - 2 * pv, 4 * pv * pv - 6 * pv - 2 * qv + 1), (0, 1, 5 - 2 * pv), (0, 1, 0)),
        ((1, -2 * rv - 1, 4 * pv * rv + 2 * pv - 8 * rv - 4), (1, 0, -2 * rv - 1), (1, 0, 0)),
    ]


def pullback_shift(terms, a):
    out = []
    for av, bv, cv in terms:
        a2 = (av[0], a * av[0] + av[1], a * a * av[0] + 2 * a * av[1] + av[2])
        b2 = (bv[0], a * bv[0] + bv[1], a * a * bv[0] + 2 * a * bv[1] + bv[2])
        c2 = (cv[0] - a * cv[1] + a * a * cv[2], cv[1] - 2 * a * cv[2], cv[2])
        out.append((a2, b2, c2))
    return out


def verify_monic_cubics_and_hasse():
    p, q, r, P_s, Q_s, R_s, b_s, c_s = sp.symbols('p q r P Q R b c')
    for fn, (Pe, Qe, Re) in [
        (monic_family_A, (p, p + 1 + 2 * q, 6 * r)),
        (monic_family_B, (p, p + 2 * q, 12 * r)),
        (monic_family_C, (2 * p + 1, 2 * q + 1, 12 * r + 6)),
    ]:
        terms = fn(p, q, r)
        for a, b, c in terms:
            for vec in (a, b, c):
                for e in vec:
                    ex = sp.expand(e)
                    assert ex.is_Integer if ex.is_Number else all(cf.is_Integer for cf in sp.Poly(ex, p, q, r).coeffs())
        check_monic_terms(terms, Pe, Qe, Re)

    # Universal rank-6, split rank-4 (eps=+-1), reducible rank-5
    u6 = [
        ((1, 0, 0), (1, 0, 0), (1, -1, -1)),
        ((0, 1, 0), (0, 1, 0), (R_s, Q_s - 1, P_s + 1)),
        ((0, 0, 1), (0, 0, 1), (R_s + P_s * R_s, Q_s + P_s * Q_s - R_s, P_s + P_s * P_s - Q_s - 1)),
        ((1, 1, 0), (1, 1, 0), (0, 1, 0)),
        ((1, 0, 1), (1, 0, 1), (0, 0, 1)),
        ((0, 1, 1), (0, 1, 1), (-R_s, -Q_s, -P_s)),
    ]
    check_monic_terms(u6, P_s, Q_s, R_s)
    for eps in (1, -1):
        u4 = [
            ((1, 0, 0), (1, 0, 0), (1, eps * b_s, eps)),
            ((1, 0, -eps), (1, 0, -eps), (0, -eps * b_s - 1, -eps)),
            ((1, 1, -b_s - eps), (1, 1, -b_s - eps), (0, 1, 0)),
            ((0, 1, -b_s), (0, 1, -b_s), (0, -1, 1)),
        ]
        check_monic_terms(u4, b_s, eps, 0)
    def u5_red(bv, cv):
        return [
            ((1, 0, 0), (1, 0, 0), (1, -1, 0)),
            ((1, 0, 0), (0, 0, 1), (0, bv + cv, 1)),
            ((0, 0, 1), (1, 0, -cv), (0, bv + cv, 1)),
            ((1, 1, -bv - cv), (1, 1, -bv - cv), (0, 1, 0)),
            ((0, 1, -bv), (0, 1, -bv), (0, -1, 1)),
        ]
    check_monic_terms(u5_red(b_s, c_s), b_s, c_s, 0)

    # All 1,728 mod-12 classes
    def eval_f(P, Q, R, x):
        return x ** 3 + P * x ** 2 + Q * x + R
    def shift_f(P, Q, R, a):
        return P + 3 * a, 3 * a * a + 2 * P * a + Q, a ** 3 + P * a * a + Q * a + R
    def is_obs(P, Q, R):
        if all(eval_f(P, Q, R, x) % 2 != 0 for x in (0, 1)):
            return True
        if all(eval_f(P, Q, R, x) % 3 != 0 for x in (0, 1, 2)):
            return True
        for a in (0, 1):
            P2, Q2, R2 = shift_f(P, Q, R, a)
            if P2 % 2 == 0 and Q2 % 2 == 0 and R2 % 4 == 2:
                return True
        return False

    n_obs = n_r5 = 0
    for Pv, Qv, Rv in product(range(-6, 6), repeat=3):
        if is_obs(Pv, Qv, Rv):
            n_obs += 1
        else:
            a_shift = next(a for a in range(6) if eval_f(Pv, Qv, Rv, a) % 6 == 0)
            P2, Q2, R2 = shift_f(Pv, Qv, Rv, a_shift)
            if (P2 + Q2) % 2 == 1:
                tz = monic_family_A(P2, (Q2 - P2 - 1) // 2, R2 // 6)
            elif R2 % 12 == 0:
                tz = monic_family_B(P2, (Q2 - P2) // 2, R2 // 12)
            else:
                assert P2 % 2 == 1 and Q2 % 2 == 1 and R2 % 12 == 6
                tz = monic_family_C((P2 - 1) // 2, (Q2 - 1) // 2, (R2 - 6) // 12)
            sch = pullback_shift(tz, a_shift)
            check_monic_terms(sch, Pv, Qv, Rv)
            n_r5 += 1
    assert n_obs == 968 and n_r5 == 760

    # Zero 5-arcs in P^2(F_2) and P^2(F_3)
    for q_f in (2, 3):
        pts = [pt for pt in product(range(q_f), repeat=3)
               if pt != (0, 0, 0) and next(v for v in pt if v != 0) == 1]
        four = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]
        def det_mod(u, v, w):
            return (u[0]*(v[1]*w[2]-v[2]*w[1]) - u[1]*(v[0]*w[2]-v[2]*w[0]) + u[2]*(v[0]*w[1]-v[1]*w[0])) % q_f
        assert not [pt for pt in pts if all(det_mod(four[i], four[j], pt) != 0 for i in range(4) for j in range(i + 1, 4))]

    # Hasse failures A1 = Z[y]/(y^3+y^2+2y) and A2 = Z[y]/(y(y-1)(y-3))
    check_monic_terms([
        ((F(1), F(0), F(0)), (F(1), F(0), F(0)), (F(1), F(1, 2), F(1, 2))),
        ((F(1), F(0), F(-2)), (F(1), F(0), F(-2)), (F(0), F(-3, 2), F(-1, 2))),
        ((F(1), F(1), F(-3)), (F(1), F(1), F(-3)), (F(0), F(1), F(0))),
        ((F(0), F(1), F(-1)), (F(0), F(1), F(-1)), (F(0), F(-1), F(1))),
    ], F(1), F(2), F(0))
    for e in range(1, 11):
        mod = 2 ** e
        alpha = 1
        for _ in range(e):
            alpha = (alpha - (alpha * alpha + alpha + 2) * pow(2 * alpha + 1, -1, mod)) % mod
        s = (1 + alpha) % mod
        inv_ga = pow((alpha * alpha + s * alpha) % mod, -1, mod)
        E1 = (0, (s * inv_ga) % mod, inv_ga % mod)
        E2 = (1, (-s * inv_ga) % mod, (-inv_ga) % mod)
        yE2 = (0, (1 - alpha * E1[1]) % mod, (-alpha * E1[2]) % mod)
        check_monic_terms([
            ((1, alpha, (alpha * alpha) % mod), (1, alpha, (alpha * alpha) % mod), E1),
            ((1, 0, 0), (1, 0, 0), tuple((E2[k] - yE2[k]) % mod for k in range(3))),
            ((1, 1, (-s) % mod), (1, 1, (-s) % mod), yE2),
            ((0, 1, (-s) % mod), (0, 1, (-s) % mod), tuple((-(1 + s) * yE2[k]) % mod for k in range(3))),
        ], 1, 2, 0, mod=mod)
    check_monic_terms(u5_red(1, 2), 1, 2, 0)

    check_monic_terms([
        ((F(1), F(0), F(0)), (F(1), F(0), F(0)), (F(1), F(-4, 3), F(1, 3))),
        ((F(1), F(1), F(1)), (F(1), F(1), F(1)), (F(0), F(3, 2), F(-1, 2))),
        ((F(1), F(3), F(9)), (F(1), F(3), F(9)), (F(0), F(-1, 6), F(1, 6))),
    ], F(-4), F(3), F(0))
    check_monic_terms([
        ((F(1), F(0), F(0)), (F(1), F(0), F(0)), (F(1), F(-4, 3), F(1, 3))),
        ((F(1), F(0), F(-3)), (F(1), F(0), F(-3)), (F(0), F(1, 3), F(-1, 3))),
        ((F(1), F(1), F(1)), (F(1), F(1), F(1)), (F(0), F(1), F(0))),
        ((F(0), F(1), F(4)), (F(0), F(1), F(4)), (F(0), F(-1), F(1))),
    ], F(-4), F(3), F(0))
    check_monic_terms(pullback_shift([
        ((F(1), F(0), F(0)), (F(1), F(0), F(0)), (F(1), F(1, 2), F(-1, 2))),
        ((F(1), F(0), F(2)), (F(1), F(0), F(2)), (F(0), F(-3, 2), F(1, 2))),
        ((F(1), F(1), F(3)), (F(1), F(1), F(3)), (F(0), F(1), F(0))),
        ((F(0), F(1), F(1)), (F(0), F(1), F(1)), (F(0), F(-1), F(1))),
    ], 1), F(-4), F(3), F(0))
    check_monic_terms(u5_red(-4, 3), -4, 3, 0)
    print("  [OK] 2.2 General monic cubics: symbolic Families A/B/C, all 1,728 mod-12 classes (760 R<=5, 968 R=6), 5-arcs, and Hasse failures A1 & A2.")


# ==============================================================================
# 3. All Rank-3 Delone-Faddeev Rings R(a, b, c, d)
# ==============================================================================

def df_tensor(a, b, c, d):
    Z, O = sp.Integer(0), sp.Integer(1)
    T = [[[Z] * 3 for _ in range(3)] for _ in range(3)]
    for j in range(3):
        T[0][j][j] = O
        T[j][0][j] = O
    T[1][1] = [-a * c, b, -a]
    T[1][2] = [-a * d, Z, Z]
    T[2][1] = [-a * d, Z, Z]
    T[2][2] = [-b * d, d, -c]
    return T


def verify_df_scheme(terms, T):
    for i, j, k in product(range(3), repeat=3):
        assert sp.simplify(sum(al[i] * be[j] * co[k] for al, be, co in terms) - T[i][j][k]) == 0


def df_universal_2param(a, b, c, d, u, w):
    return [
        ([sp.Integer(0), sp.Integer(1), u],
         [sp.Integer(1), a * (u - 1), (a * w * (u - 1) ** 2 - b * w * (u - 1) + c * w - d) / (u - w - 1)],
         [(c * (u - 1) - d) / (u - 1), 1 - u, sp.Integer(1)]),
        ([sp.Integer(0), sp.Integer(1), u - 1],
         [sp.Integer(1), a * u, (a * w * u ** 2 - b * w * u + c * w - d) / (u - w)],
         [-(c * u - d) / u, u, sp.Integer(-1)]),
        ([sp.Integer(1),
          (a * u ** 2 * w - 2 * a * u * w ** 2 - a * u * w + a * w ** 2 + b * w ** 2 - c * w + d) / ((u - w) * (u - w - 1)),
          -(a * u ** 2 * w ** 2 - a * u * w ** 2 - b * u ** 2 * w + b * u * w + c * u ** 2 - c * u - 2 * d * u + d * w + d) / ((u - w) * (u - w - 1))],
         [sp.Integer(0), sp.Integer(0), sp.Integer(-1)],
         [-(c * w - d) / w, w, sp.Integer(-1)]),
        ([sp.Integer(1), b + a * (1 - 2 * u), -a * u * (u - 1)],
         [sp.Integer(0), sp.Integer(1), w],
         [sp.Integer(0), sp.Integer(1), sp.Integer(0)]),
        ([sp.Integer(1), d / (u * (u - 1)), -(c * u * (u - 1) - d * (2 * u - 1)) / (u * (u - 1))],
         [sp.Integer(1), sp.Integer(0), -(c * w - d) / w],
         [sp.Integer(1), sp.Integer(0), sp.Integer(0)]),
    ]


def verify_delone_faddeev_all():
    a, b, c, d, u, w, lam, delta = sp.symbols('a b c d u w lam delta')
    T = df_tensor(a, b, c, d)
    for i, j, k in product(range(3), repeat=3):
        assert T[i][j][k] == T[j][i][k]
        for l in range(3):
            lhs = sum(T[i][j][m] * T[m][k][l] for m in range(3))
            rhs = sum(T[i][m][l] * T[j][k][m] for m in range(3))
            assert sp.expand(lhs - rhs) == 0

    def check_iso(M_mat, ap, bp, cp, dp, unit_det=True):
        if unit_det:
            assert sp.expand(M_mat.det()) in (1, -1)
        Tp = df_tensor(ap, bp, cp, dp)
        cols = [[M_mat[r, j] for r in range(3)] for j in range(3)]
        for i, j in product(range(3), repeat=2):
            lhs = [sp.cancel(sum(cols[i][p] * cols[j][q] * T[p][q][k] for p in range(3) for q in range(3))) for k in range(3)]
            rhs = [sp.cancel(sum(Tp[i][j][m] * cols[m][k] for m in range(3))) for k in range(3)]
            assert lhs == rhs

    check_iso(sp.Matrix([[1, 0, 0], [0, 0, -1], [0, 1, 0]]), d, -c, b, -a)
    check_iso(sp.Matrix([[1, lam * a, -(lam ** 2 * a + lam * b)], [0, 1, lam], [0, 0, 1]]),
              a, 3 * lam * a + b, 3 * lam ** 2 * a + 2 * lam * b + c, lam ** 3 * a + lam ** 2 * b + lam * c + d)
    check_iso(sp.Matrix([[1, 0, 0], [0, 1, 0], [0, 0, delta]]), a / delta, b, delta * c, delta ** 2 * d, unit_det=False)

    # Universal 2-param and linear DF-A/B/C over Z[ap, bp, cp, dp]
    terms = df_universal_2param(a, b, c, d, u, w)
    verify_df_scheme(terms, T)
    ap, bp, cp, dp = sp.symbols('ap bp cp dp')
    for uv, wv, smap in [
        (-2, -1, {a: ap, b: bp, c: ap + bp + 2 * cp, d: 6 * dp}),
        (-3, -2, {a: ap, b: bp, c: cp, d: 12 * dp}),
        (-2, -6, {a: 2 * ap + 1, b: 2 * bp + 1, c: 2 * cp + 1, d: 12 * dp + 6}),
    ]:
        full_sub = {u: sp.Integer(uv), w: sp.Integer(wv), **smap}
        st = []
        for al, be, co in terms:
            al_s = [sp.expand(sp.cancel(x.subs(full_sub))) for x in al]
            be_s = [sp.expand(sp.cancel(x.subs(full_sub))) for x in be]
            co_s = [sp.expand(sp.cancel(x.subs(full_sub))) for x in co]
            for vec in (al_s, be_s, co_s):
                for e in vec:
                    assert sp.Poly(e, ap, bp, cp, dp, domain='ZZ').total_degree() <= 1
            st.append((al_s, be_s, co_s))
        verify_df_scheme(st, df_tensor(a.subs(smap), b.subs(smap), c.subs(smap), d.subs(smap)))

    # Exhaustive 2-step constructive proof over all 20,736 mod-12 forms
    def act_sl2_int(mat, f):
        p, r, q, s = mat
        a0, b0, c0, d0 = f
        return (
            a0 * p ** 3 + b0 * p ** 2 * q + c0 * p * q ** 2 + d0 * q ** 3,
            3 * a0 * p ** 2 * r + b0 * (p ** 2 * s + 2 * p * q * r) + c0 * (2 * p * q * s + q ** 2 * r) + 3 * d0 * q ** 2 * s,
            3 * a0 * p * r ** 2 + b0 * (2 * p * r * s + q * r ** 2) + c0 * (p * s ** 2 + 2 * q * r * s) + 3 * d0 * q * s ** 2,
            a0 * r ** 3 + b0 * r ** 2 * s + c0 * r * s ** 2 + d0 * s ** 3,
        )

    p1_mod6_mats, seen_p1 = [], set()
    for r_i in range(-6, 7):
        for s_i in range(0, 7):
            if gcd(abs(r_i), s_i) != 1:
                continue
            key = min((r_i % 6, s_i % 6), ((-r_i) % 6, (-s_i) % 6))
            if key in seen_p1:
                continue
            seen_p1.add(key)
            p0, q0, g = sp.gcdex(s_i, r_i)
            assert int(g) == 1
            p1_mod6_mats.append((int(p0), r_i, -int(q0), s_i))
    assert len(p1_mod6_mats) == 12
    shear3 = (1, 0, 3, 1)

    obs_cnt = ok_cnt = 0
    for f in product(range(12), repeat=4):
        a0, b0, c0, d0 = f
        r2 = any((a0 * pt[0] ** 3 + b0 * pt[0] ** 2 * pt[1] + c0 * pt[0] * pt[1] ** 2 + d0 * pt[1] ** 3) % 2 == 0 for pt in [(1, 0), (0, 1), (1, 1)])
        r3 = any((a0 * pt[0] ** 3 + b0 * pt[0] ** 2 * pt[1] + c0 * pt[0] * pt[1] ** 2 + d0 * pt[1] ** 3) % 3 == 0 for pt in [(1, 0), (0, 1), (1, 1), (1, 2)])
        f2 = (a0 % 2, b0 % 2, c0 % 2, d0 % 2)
        is_2eis = ((f2 == (1, 0, 0, 0) and d0 % 4 == 2) or
                   (f2 == (0, 0, 0, 1) and a0 % 4 == 2) or
                   (f2 == (1, 1, 1, 1) and (a0 + b0 + c0 + d0) % 4 == 2))
        if (not r2) or (not r3) or is_2eis:
            obs_cnt += 1
            continue
        ok_cnt += 1
        g = next(cand for mat in p1_mod6_mats if (cand := act_sl2_int(mat, f))[3] % 6 == 0)
        if not ((g[0] + g[1] + g[2]) % 2 == 0 or g[3] % 12 == 0 or (g[0] % 2, g[1] % 2, g[2] % 2) == (1, 1, 1)):
            g2 = act_sl2_int(shear3, g)
            assert g2[3] % 6 == 0 and (g2[0] + g2[1] + g2[2]) % 2 == 0
    assert obs_cnt == 7736 and ok_cnt == 13000

    # Rank-3 (Z^3), rank-4 (Z x S), reducible symmetric rank-5, non-monogenic Hasse failure R(0,3,1,2)
    verify_df_scheme([([1, 0, 0], [1, 0, 0], [1, -1, -1]), ([1, 1, 0], [1, 1, 0], [0, 1, 0]), ([1, 0, 1], [1, 0, 1], [0, 0, 1])], df_tensor(0, 1, -1, 0))
    verify_df_scheme([([1, 1, 0], [1, 1, 0], [0, 1, 0]), ([1, 0, 0], [1, 0, 0], [1, -1, -1]),
                      ([0, 0, 1], [0, 0, 1], [-d, d, -c - 1]), ([1, 0, 1], [1, 0, 1], [0, 0, 1])], df_tensor(0, 1, c, d))
    verify_df_scheme([([1, 0, 0], [1, 0, 0], [1, -1, -1]), ([0, 1, 0], [0, 1, 0], [0, b - 1, 0]),
                      ([0, 0, 1], [0, 0, 1], [-b * d, d, -c - 1]), ([1, 1, 0], [1, 1, 0], [0, 1, 0]),
                      ([1, 0, 1], [1, 0, 1], [0, 0, 1])], df_tensor(0, b, c, d))
    verify_df_scheme([([1, 3, 0], [1, 3, 0], [0, sp.Rational(1, 3), 0]),
                      ([1, 0, 0], [1, 0, 0], [1, sp.Rational(-1, 3), -1]),
                      ([0, 0, 1], [0, 0, 1], [-6, 2, -2]),
                      ([1, 0, 1], [1, 0, 1], [0, 0, 1])], df_tensor(0, 3, 1, 2))
    x3 = 1
    for e in range(1, 6):
        pe = 3 ** e
        val = 3 * x3 * x3 + x3 + 2
        assert val % pe == 0
        x3 = (x3 - val) % (pe * 3)
    assert (3 * x3 * x3 + x3 + 2) % 729 == 0 and (6 * x3 + 1) % 3 == 1
    r1_2, r2_2 = 0, 1
    for e in range(1, 6):
        pe = 2 ** e
        r1_2 = (r1_2 - (3 * r1_2 * r1_2 + r1_2 + 2)) % (pe * 2)
        r2_2 = (r2_2 - (3 * r2_2 * r2_2 + r2_2 + 2)) % (pe * 2)
    assert (3 * r1_2 * r1_2 + r1_2 + 2) % 64 == 0 and (3 * r2_2 * r2_2 + r2_2 + 2) % 64 == 0 and (r1_2 - r2_2) % 2 == 1
    print("  [OK] 2.3 Delone-Faddeev rings: associativity, GL_2(D) isomorphisms, linear DF-A/B/C, all 20,736 mod-12 forms, and R(0,3,1,2).")


def verify_tamper_tests():
    caught = 0
    # 1. Corrupt pure cubic m=20 scheme
    t20 = list(pure_family_12k8(1))
    a0, b0, c0 = t20[0]
    t20[0] = (a0, b0, (c0[0] + 1, c0[1], c0[2]))
    try:
        check_monic_terms(t20, 0, 0, -20)
    except AssertionError:
        caught += 1
    # 2. Corrupt monic Family A at (1, 1, 1)
    ta = list(monic_family_A(1, 1, 1))
    a0, b0, c0 = ta[2]
    ta[2] = ((a0[0] + 1, a0[1], a0[2]), b0, c0)
    try:
        check_monic_terms(ta, 1, 4, 6)
    except AssertionError:
        caught += 1
    # 3. Corrupt Delone-Faddeev R(0, 3, 1, 2) Z[1/3] rank-4 witness
    t_df = [([1, 3, 0], [1, 3, 0], [0, sp.Rational(1, 3), 0]),
            ([1, 0, 0], [1, 0, 0], [1, sp.Rational(-1, 3), -1]),
            ([0, 0, 1], [0, 0, 1], [-5, 2, -2]),
            ([1, 0, 1], [1, 0, 1], [0, 0, 1])]
    try:
        verify_df_scheme(t_df, df_tensor(0, 3, 1, 2))
    except AssertionError:
        caught += 1
    assert caught == 3
    print("  [OK] 2.4 Tamper / mutation tests: 3/3 corrupted witnesses rejected.")


def main():
    t0 = time.time()
    print("=== Pillar 2: Complete Classification of All Rank-3 Commutative Rings ===")
    verify_pure_cubics()
    verify_monic_cubics_and_hasse()
    verify_delone_faddeev_all()
    verify_tamper_tests()
    print(f"=== Pillar 2 COMPLETE in {time.time() - t0:.2f}s ===\n")


if __name__ == "__main__":
    main()
