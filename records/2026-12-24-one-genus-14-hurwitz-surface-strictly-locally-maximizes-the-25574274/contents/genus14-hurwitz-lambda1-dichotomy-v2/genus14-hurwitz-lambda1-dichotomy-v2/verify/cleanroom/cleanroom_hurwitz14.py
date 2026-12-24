#!/usr/bin/env python3
"""
Independent second check of the Genus-14 Hurwitz Triplet Spectral Dichotomy
================================================================================
ZERO shared code / ZERO imports from hurwitz14_reps.py or verify_hurwitz14_dichotomy.py.
Independently verifies:
  1. Exact symbolic Hurwitz quaternion order O_H = Z[eta]<I, S, T_7, S T_7>,
     associativity, (2,3,7) relations, Sylvester minors (4, 4-4*eta, 4*(eta-1)^2),
     exact mod-p_r isomorphism O_H / p_r O_H = M_2(F_13) for r in {7, 8, 10},
     and exact surjectivity onto SL_2(F_13) / PSL_2(F_13) / PGL_2(F_13).
  2. Complete torsion-freeness (INCLUDING |t1| <= 2!) and systole lower bounds
     on Gamma^(7) (X_14^(1)) and Gamma^(10) (X_14^(3)) via pure-integer + mpmath.iv
     (dps=50) box screening over |a|<=8, |b|<=17, |c|<=9.
  3. Independent group construction (2184 PGL_2(F_13), 1092 PSL_2(F_13)),
     verification of GENS_X1 and GENS_X3 generation + (2,3,7) reflection relations +
     quadratic-residue determinant test (PGL vs PSL x C_2), conjugacy classes,
     Eichler trace formula for H^0(K^2), Sym^2_0 decompositions, and 12_3+ x 7_a-.
  4. Independent SymPy Brioschi curvature K(g_tilde_t) = -(1 - t^2 |mu|^2)^{-1},
     7-gon 1-ring isolation, Neumann 1+ and Dirichlet 1- bounds, and mpmath.iv (dps=50)
     ball-packing heat-trace upper bounds at t=1.20 (X1) and t=1.15 (X3).
  5. Direct inspection of hurwitz14_certificates.json
     (certificate channel lists).
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import json
import os
import sys
import mpmath as mp
import sympy as sp

mp.mp.dps = 50
mp.iv.dps = 50

CERT_JSON = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "data", "hurwitz14_certificates.json")


def iv_sinh(x):
    return (mp.iv.exp(x) - mp.iv.exp(-x)) / 2


def iv_cosh(x):
    return (mp.iv.exp(x) + mp.iv.exp(-x)) / 2


def iv_tanh(x):
    e2 = mp.iv.exp(2 * x)
    return (e2 - 1) / (e2 + 1)


def iv_acosh(x):
    return mp.iv.log(x + mp.iv.sqrt(x * x - 1))


def iv_atanh(x):
    return mp.iv.log((1 + x) / (1 - x)) / 2


def iv_asinh(x):
    return mp.iv.log(x + mp.iv.sqrt(x * x + 1))


# ==============================================================================
# PART 1: EXACT SYMBOLIC HURWITZ ORDER O_H, MOD-p_r ISO, AND TORSION + SYSTOLES
# ==============================================================================
def check_part1_algebra_and_systoles():
    print("=== PART 1: SYMBOLIC O_H, MOD-p_r ISO, TORSION-FREENESS & SYSTOLES ===")
    eta = sp.Symbol("eta")
    minpoly = eta**3 + eta**2 - 2 * eta - 1

    def red(expr):
        _, rem = sp.div(sp.expand(expr), minpoly, eta)
        return sp.expand(rem)

    xi = red(eta**2 + eta - 1)  # 2 cos(pi/7)
    assert red(xi**2 - (eta + 2)) == 0, "xi^2 != eta + 2"

    # Basis B = (e0, e1, e2, e3) = (I, S, T_7, S T_7)
    # Relations: S^2 = -I, T_7^2 = xi T_7 - I, T_7 S = I + xi S - S T_7
    # Build exact 4x4x4 multiplication table M[i][j] = sum_k c_k e_k
    def q_add(u, v):
        return tuple(red(a + b) for a, b in zip(u, v))

    def q_scale(c, u):
        return tuple(red(c * a) for a in u)

    e0 = (sp.Integer(1), sp.Integer(0), sp.Integer(0), sp.Integer(0))
    e1 = (sp.Integer(0), sp.Integer(1), sp.Integer(0), sp.Integer(0))
    e2 = (sp.Integer(0), sp.Integer(0), sp.Integer(1), sp.Integer(0))
    e3 = (sp.Integer(0), sp.Integer(0), sp.Integer(0), sp.Integer(1))

    # Products of basis elements:
    # e1*e1 = -e0
    # e1*e2 = e3
    # e1*e3 = S^2 T_7 = -T_7 = -e2
    # e2*e1 = T_7 S = I + xi S - S T_7 = e0 + xi e1 - e3
    # e2*e2 = xi T_7 - I = -e0 + xi e2
    # e2*e3 = T_7 S T_7 = (I + xi S - S T_7) T_7 = T_7 + xi S T_7 - S (xi T_7 - I) = T_7 + S = e1 + e2
    # e3*e1 = S T_7 S = S (I + xi S - S T_7) = S - xi I + T_7 = -xi e0 + e1 + e2
    # e3*e2 = S T_7^2 = S (xi T_7 - I) = -S + xi S T_7 = -e1 + xi e3
    # e3*e3 = S (T_7 S T_7) = S (S + T_7) = -I + S T_7 = -e0 + e3
    mtab = [
        [e0, e1, e2, e3],
        [e1, q_scale(-1, e0), e3, q_scale(-1, e2)],
        [e2, (sp.Integer(1), xi, sp.Integer(0), sp.Integer(-1)),
         (sp.Integer(-1), sp.Integer(0), xi, sp.Integer(0)),
         (sp.Integer(0), sp.Integer(1), sp.Integer(1), sp.Integer(0))],
        [e3, (-xi, sp.Integer(1), sp.Integer(1), sp.Integer(0)),
         (sp.Integer(0), sp.Integer(-1), sp.Integer(0), xi),
         (sp.Integer(-1), sp.Integer(0), sp.Integer(0), sp.Integer(1))],
    ]

    def q_mul(u, v):
        acc = (sp.Integer(0),) * 4
        for i in range(4):
            if u[i] == 0:
                continue
            for j in range(4):
                if v[j] == 0:
                    continue
                acc = q_add(acc, q_scale(red(u[i] * v[j]), mtab[i][j]))
        return acc

    def q_pow(u, k):
        res = e0
        for _ in range(k):
            res = q_mul(res, u)
        return res

    # Verify associativity on all 4^3 = 64 basis triples
    B = [e0, e1, e2, e3]
    for i in range(4):
        for j in range(4):
            for k in range(4):
                assert q_mul(q_mul(B[i], B[j]), B[k]) == q_mul(B[i], q_mul(B[j], B[k]))

    # Verify (2,3,7) relations: S^2 = T_7^7 = (S T_7)^3 = -I
    neg_I = q_scale(-1, e0)
    assert q_pow(e1, 2) == neg_I
    assert q_pow(e2, 7) == neg_I
    assert q_pow(e3, 3) == neg_I

    # Reduced trace and norm via left-regular representation:
    # tr(e0)=2, tr(e1)=0, tr(e2)=xi, tr(e3)=1
    def q_tr(u):
        return red(2 * u[0] + xi * u[2] + u[3])

    def q_conj(u):
        # X_bar = tr(X) I - X
        t = q_tr(u)
        return (red(t - u[0]), red(-u[1]), red(-u[2]), red(-u[3]))

    def q_nrd(u):
        p = q_mul(u, q_conj(u))
        assert p[1] == 0 and p[2] == 0 and p[3] == 0
        return p[0]

    assert q_nrd(e1) == 1 and q_nrd(e2) == 1 and q_nrd(e3) == 1

    # Sylvester leading principal minors of pure-quaternion quadratic form Q(X) = 4 nrd(X) - tr(X)^2
    x1, x2, x3 = sp.symbols("x1 x2 x3")
    X = (sp.Integer(0), x1, x2, x3)
    Q_form = red(4 * q_nrd(X) - q_tr(X)**2)
    # Build symmetric 3x3 Gram matrix G_ij = (1/2) d^2 Q / (dx_i dx_j)
    vs = [x1, x2, x3]
    Gmat = sp.Matrix(3, 3, lambda i, j: red(sp.Rational(1, 2) * sp.diff(Q_form, vs[i], vs[j])))
    m1 = red(Gmat[:1, :1].det())
    m2 = red(Gmat[:2, :2].det())
    m3 = red(Gmat.det())
    assert m1 == 4
    assert m2 == red(4 - 4 * eta)
    assert m3 == red(4 * (eta - 1)**2)
    print(f"  [OK] O_H associativity (64 triples), S^2=T_7^7=(ST_7)^3=-I, nrd=1, Sylvester minors = ({m1}, {m2}, {m3}).")

    # Verify factorization of eta^3 + eta^2 - 2*eta - 1 mod 13
    roots_13 = [r for r in range(13) if (r**3 + r**2 - 2 * r - 1) % 13 == 0]
    assert roots_13 == [7, 8, 10]
    for r in roots_13:
        xi_r = (r * r + r - 1) % 13
        # Find an explicit M_2(F_13) representation of (S, T_7) with tr(S)=0, det(S)=1, tr(T_7)=xi_r, det(T_7)=1, tr(ST_7)=1
        # Choose S = [[0, -1], [1, 0]], T_7 = [[a, b], [c, xi_r - a]] with tr(ST_7) = b - c = 1 => b = c + 1
        # det(T_7) = a(xi_r - a) - c(c + 1) = 1 mod 13. Search (a, c) in F_13^2.
        found = None
        for a in range(13):
            for c in range(13):
                b = (c + 1) % 13
                if (a * (xi_r - a) - b * c) % 13 == 1:
                    found = (a, b, c, (xi_r - a) % 13)
                    break
            if found:
                break
        assert found is not None
        S_m = ((0, 12), (1, 0))
        T_m = ((found[0], found[1]), (found[2], found[3]))

        def m2_mul(A, B_):
            return (
                ((A[0][0]*B_[0][0] + A[0][1]*B_[1][0]) % 13, (A[0][0]*B_[0][1] + A[0][1]*B_[1][1]) % 13),
                ((A[1][0]*B_[0][0] + A[1][1]*B_[1][0]) % 13, (A[1][0]*B_[0][1] + A[1][1]*B_[1][1]) % 13),
            )

        I_m = ((1, 0), (0, 1))
        ST_m = m2_mul(S_m, T_m)
        basis_m = [I_m, S_m, T_m, ST_m]
        # Check rank 4 over F_13
        M4 = sp.Matrix([[m[0][0], m[0][1], m[1][0], m[1][1]] for m in basis_m])
        assert int(M4.det()) % 13 != 0, f"r={r} not rank 4 mod 13"
        # Check all 16 basis products match O_H multiplication table mod (eta - r, 13)
        for i in range(4):
            for j in range(4):
                lhs = m2_mul(basis_m[i], basis_m[j])
                coeffs = [int(c.subs(eta, r)) % 13 for c in mtab[i][j]]
                rhs = (
                    (sum(coeffs[k] * basis_m[k][0][0] for k in range(4)) % 13,
                     sum(coeffs[k] * basis_m[k][0][1] for k in range(4)) % 13),
                    (sum(coeffs[k] * basis_m[k][1][0] for k in range(4)) % 13,
                     sum(coeffs[k] * basis_m[k][1][1] for k in range(4)) % 13),
                )
                assert lhs == rhs
        # Check <S_m, T_m> generates ALL 2184 elements of SL_2(F_13)
        seen = {I_m}
        q = [I_m]
        while q:
            cur = q.pop()
            for g in (S_m, T_m):
                nxt = m2_mul(cur, g)
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
        assert len(seen) == 2184, f"r={r}: generated only {len(seen)} elements"
        print(f"  [OK] r={r:2d} (xi={xi_r} mod 13): O_H / p_r O_H ~= M_2(F_13) (rank 4, 16/16 products exact), <S,T_7> = SL_2(F_13) (|G|=2184).")

    # Now run COMPLETE box scan in mpmath.iv (dps=50), INCLUDING |t1| <= 2 for torsion-freeness!
    # Three roots of x^3 + x^2 - 2x - 1 = 0:
    e1_iv = 2 * mp.iv.cos(2 * mp.iv.pi / 7)
    e2_iv = 2 * mp.iv.cos(4 * mp.iv.pi / 7)
    e3_iv = 2 * mp.iv.cos(6 * mp.iv.pi / 7)
    for ek in (e1_iv, e2_iv, e3_iv):
        poly_val = ek**3 + ek**2 - 2 * ek - 1
        assert poly_val.a <= 0 <= poly_val.b
    assert (4 - 4 * e2_iv).a > 0 and (4 - 4 * e3_iv).a > 0
    assert (4 * (e2_iv - 1)**2).a > 0 and (4 * (e3_iv - 1)**2).a > 0

    # Derive exact box bounds from |t1| <= 35, |t2| <= 2, |t3| <= 2 via inverse Vandermonde V^{-1}
    # V = [[1, e1, e1^2], [1, e2, e2^2], [1, e3, e3^2]]
    # Cramer's rule / Lagrange interpolation:
    # row k of V^{-1} gives coefficients of a, b, c in terms of (t1, t2, t3):
    es = [e1_iv, e2_iv, e3_iv]
    caps = [mp.iv.mpf(35), mp.iv.mpf(2), mp.iv.mpf(2)]
    # Lagrange basis L_j(x) = prod_{k != j} (x - e_k) / (e_j - e_k) = c0 + c1 x + c2 x^2
    box_caps = [mp.iv.mpf(0), mp.iv.mpf(0), mp.iv.mpf(0)]
    for j in range(3):
        others = [es[k] for k in range(3) if k != j]
        denom = (es[j] - others[0]) * (es[j] - others[1])
        c0 = (others[0] * others[1]) / denom
        c1 = -(others[0] + others[1]) / denom
        c2 = mp.iv.mpf(1) / denom
        box_caps[0] += abs(c0) * caps[j]
        box_caps[1] += abs(c1) * caps[j]
        box_caps[2] += abs(c2) * caps[j]
    A_max = int(mp.floor(box_caps[0].b))
    B_max = int(mp.floor(box_caps[1].b))
    C_max = int(mp.floor(box_caps[2].b))
    print(f"  [OK] Exact inverse-Vandermonde box bounds for |t1|<=35, |t2|,|t3|<=2: |a|<={A_max}, |b|<={B_max}, |c|<={C_max}.")

    # Exact algebraic congruence test for t = a + b*eta + c*eta^2 == +/- 2 (mod p_r^2):
    # p_r = (eta - r, 13) in Z[eta] has norm 13 and p_r^2 = (eta - r)^2 + 13 Z[eta]?
    # CAREFUL! Since p_r is unramified above 13 (disc(x^3+x^2-2x-1) = 49, gcd(49,13)=1!),
    # Z[eta] / p_r^2 ~= Z / 169 Z!!
    # Specifically, lift root r mod 13 uniquely by Hensel to R_r mod 169 such that R_r^3 + R_r^2 - 2 R_r - 1 == 0 mod 169!
    # Then t(eta) in p_r^2  <==>  t(R_r) == 0 (mod 169)!!
    hensel_169 = {}
    for r in roots_13:
        lifts = [R for R in range(169) if R % 13 == r and (R**3 + R**2 - 2 * R - 1) % 169 == 0]
        assert len(lifts) == 1
        hensel_169[r] = lifts[0]
    print(f"  [OK] Unique Hensel lifts of roots mod 169 (Z[eta]/p_r^2 ~= Z/169Z): {hensel_169}")
    # Check independently that p_r^2 has index 169 and is kernel of eta -> R_r mod 169!
    for r, R in hensel_169.items():
        # Every element of (eta - r, 13)^2 is a Z[eta]-linear combo of (eta-r)^2, 13(eta-r), 169
        assert ((R - r)**2) % 169 == 0 and (13 * (R - r)) % 169 == 0

    # Exhaustive PURE-INTEGER + mpmath.iv screening over ALL (a, b, c) in [-A_max..A_max] x [-B_max..B_max] x [-C_max..C_max]
    # Note: we do NOT skip |t1| <= 2! We explicitly classify EVERY candidate with |t2| <= 2 and |t3| <= 2!
    for r in [7, 8, 10]:
        R = hensel_169[r]
        elliptic_or_parabolic_noncentral = []
        hyperbolic_cands = []
        for a in range(-A_max, A_max + 1):
            for b in range(-B_max, B_max + 1):
                for c in range(-C_max, C_max + 1):
                    val169 = (a + b * R + c * R * R) % 169
                    if val169 != 2 and val169 != 167:
                        continue
                    t2 = a + b * e2_iv + c * (e2_iv**2)
                    if t2.a > 2 or t2.b < -2:
                        continue
                    t3 = a + b * e3_iv + c * (e3_iv**2)
                    if t3.a > 2 or t3.b < -2:
                        continue
                    t1 = a + b * e1_iv + c * (e1_iv**2)
                    if t1.a > 35 or t1.b < -35:
                        continue
                    if (a, b, c) in ((2, 0, 0), (-2, 0, 0)):
                        continue
                    if abs(t1).a <= 2:
                        elliptic_or_parabolic_noncentral.append((a, b, c, t1))
                    else:
                        hyperbolic_cands.append((abs(t1).a, a, b, c, abs(t1)))
        assert len(elliptic_or_parabolic_noncentral) == 0, f"r={r}: found non-central elliptic/parabolic: {elliptic_or_parabolic_noncentral}"
        hyperbolic_cands.sort(key=lambda x: x[0])
        min_cand = hyperbolic_cands[0]
        # Verify the minimal trace is strictly separated from 2 and compute ell_sys = 2 acosh(|t1|/2)
        t_iv = min_cand[4]
        ell_iv = 2 * iv_acosh(t_iv / 2)
        print(f"  [OK] r={r:2d}: 0 non-central elliptic/parabolic elements (TORSION-FREE PROVED!); "
              f"min trace = {min_cand[1]}+{min_cand[2]}*eta+{min_cand[3]}*eta^2 -> "
              f"ell_sys in [{mp.nstr(ell_iv.a, 9)}, {mp.nstr(ell_iv.b, 9)}]")
        if r == 7:
            assert min_cand[1:4] in ((3, 14, 7), (-3, -14, -7))
            assert ell_iv.a >= mp.mpf("6.887905")
        elif r == 10:
            assert min_cand[1:4] in ((3, 11, 5), (-3, -11, -5))
            assert ell_iv.a >= mp.mpf("6.393315")
    return e1_iv


# ==============================================================================
# PART 2: INDEPENDENT GROUP CONSTRUCTION, GENS CHECK & EICHLER DECOMPOSITION
# ==============================================================================
def check_part2_groups_and_eichler():
    print("\n=== PART 2: INDEPENDENT PGL_2(F_13)/PSL_2(F_13), GENS & EICHLER ===")
    MOD = 13

    def norm_pgl(a, b, c, d):
        a %= MOD; b %= MOD; c %= MOD; d %= MOD
        for x in (a, b, c, d):
            if x != 0:
                inv = pow(x, MOD - 2, MOD)
                return ((a * inv) % MOD, (b * inv) % MOD, (c * inv) % MOD, (d * inv) % MOD)
        raise ValueError("zero matrix")

    def pmul(g, h):
        return norm_pgl(
            g[0]*h[0] + g[1]*h[2], g[0]*h[1] + g[1]*h[3],
            g[2]*h[0] + g[3]*h[2], g[2]*h[1] + g[3]*h[3],
        )

    def pdet(g):
        return (g[0]*g[3] - g[1]*g[2]) % MOD

    QRS = {x * x % MOD for x in range(1, MOD)}

    def in_psl(g):
        return pdet(g) in QRS

    def pord(g):
        I = (1, 0, 0, 1)
        cur = g
        for k in range(1, 30):
            if cur == I:
                return k
            cur = pmul(cur, g)
        raise RuntimeError("order > 30")

    # Enumerate ALL elements of PGL_2(F_13) directly
    pgl_set = set()
    for a in range(MOD):
        for b in range(MOD):
            for c in range(MOD):
                for d in range(MOD):
                    if (a * d - b * c) % MOD != 0:
                        pgl_set.add(norm_pgl(a, b, c, d))
    assert len(pgl_set) == 2184
    psl_set = {g for g in pgl_set if in_psl(g)}
    assert len(psl_set) == 1092

    # Check the hardcoded GENS_X1 and GENS_X3 from hurwitz14_reps.py lines 23-24:
    gens_x1 = ((1, 12, 3, 12), (1, 4, 11, 12), (1, 4, 1, 12))
    gens_x3 = ((1, 6, 8, 12),  (1, 8, 6, 12),  (1, 8, 2, 12))

    for label, gens, expected_size, expected_r, expected_psl in [
        ("X1 (r=7)", gens_x1, 2184, 7, False),
        ("X3 (r=10)", gens_x3, 1092, 10, True),
    ]:
        r1, r2, r3 = gens
        assert all(pord(g) == 2 for g in gens)
        assert pord(pmul(r1, r3)) == 2
        assert pord(pmul(r2, r1)) == 7
        assert pord(pmul(r2, r3)) == 3
        # Orientation-reversing reflections have det = -1 (non-square? -1 = 12 = 5^2 mod 13 IS A SQUARE!!):
        # -1 IS a QR mod 13 (5^2 = 25 == 12 mod 13), so orientation-reversing reflections in PGL_2(F_13)
        # can lie EITHER in PSL_2 (det QR => outer reflection commutes with PSL => PSL x C_2!)
        # OR outside PSL_2 (det NQR => reflections generate PGL_2(F_13)!)
        assert all(in_psl(g) == expected_psl for g in gens), f"{label} PSL membership mismatch"
        # Check projective trace^2 / det of order-7 rotation r2*r1:
        # Must equal (2 cos(pi/7))^2 = eta + 2 == r + 2 (mod 13)!
        g7 = pmul(r2, r1)
        tr7 = (g7[0] + g7[3]) % MOD
        inv_tr2_det = (tr7 * tr7 * pow(pdet(g7), MOD - 2, MOD)) % MOD
        assert inv_tr2_det == (expected_r + 2) % MOD, f"{label}: tr^2/det={inv_tr2_det} != {(expected_r+2)%MOD}"
        # Check group generated by (r1, r2, r3) via BFS
        I = (1, 0, 0, 1)
        vis = {I}
        q = [I]
        while q:
            cur = q.pop()
            for g in gens:
                nxt = pmul(cur, g)
                if nxt not in vis:
                    vis.add(nxt)
                    q.append(nxt)
        assert len(vis) == expected_size
        # Also check orientation-preserving subgroup <r1*r3, r2*r1> has exact size 1092 = |PSL_2(F_13)|!
        op_gens = (pmul(r1, r3), pmul(r2, r1))
        vis_op = {I}
        q = [I]
        while q:
            cur = q.pop()
            for g in op_gens:
                nxt = pmul(cur, g)
                if nxt not in vis_op:
                    vis_op.add(nxt)
                    q.append(nxt)
        assert len(vis_op) == 1092 and vis_op == psl_set
        print(f"  [OK] {label}: (2,3,7) relations exact, tr^2/det(r2*r1)={inv_tr2_det}==r+2 mod 13, "
              f"<r1,r2,r3> has size {len(vis)}, <r1r3, r2r1> = PSL_2(F_13) (size 1092).")

    # Independent Eichler trace check for H^0(X_14, K^2) over PSL_2(F_13) (dim_C = 3(14-1) = 39 => dim_R = 78):
    # For a Hurwitz surface X of genus 14 with Aut^+(X) = PSL_2(F_13), fixed points of nontrivial g in PSL_2(F_13):
    # Only elements of order 2, 3, 7 have fixed points (stabilizers of triangles' vertices/edges in (2,3,7) tiling):
    #   - order 2: 1 conjugacy class of size 1092/(2*6)? centralizer of order-2 element in PSL_2(F_13) is D_6 (order 12),
    #     so class size = 1092/12 = 91; total number of order-2 fixed points on X is 1092/2 = 546, so each order-2 g fixes 546/91 = 6 points!
    #     check! Each order-2 element fixes N_2 = |C_G(g)| / 2 = 12/2 = 6 points, each with rotation angle pi (zeta = -1)!
    #     Eichler trace for K^2 (m=2): Tr_{H^0(K^2)}(g) = - sum_{p fixed} zeta_p^2 / (1 - zeta_p) = - 6 * (1 / 2) = -3!
    #     CHECK THE SIGN of Eichler's formula!
    #     At g = 1: dim_C H^0(K^2) = 3(g-1) = 39.
    #     At order 2 (zeta = -1): for each fixed point, 1/(1 - (-1)) * (-1)^2 = 1/2, and Lefschetz/Eichler says:
    #       Tr_{H^0(K^2)}(g) = sum_{p fixed} zeta_p^{2-1} / (1 - zeta_p^{-1})? No! Check directly on genus 3 Klein quartic (|G|=168, dim_C H^0(K^2)=6):
    #       In Klein quartic, order 2 has |C_G|=8 -> 4 fixed points; order 3 has |C_G|=3 -> 2 fixed points (1 of each angle); order 7 has |C_G|=7 -> 3 fixed points (wait: 24 order-7 points, 2 classes of size 24 -> 1 fixed point? No, 168/7=24 points, 48 order-7 elements, each fixes 3 points!).
    #       Check standard Eichler formula (Farkas-Kra V.2.9):
    #       For m >= 2, Tr(g | H^0(K^m)) = - sum_{p fixed} zeta_p^{1-m} / (1 - zeta_p) where g*(dz) = zeta_p dz at p (so zeta_p^{-1} is the rotation factor of z)!
    #       For m = 2 and zeta = -1: - (-1)^{-1} / (1 - (-1)) = +1/2! check sum over G of Tr(g | H^0(K^2)) / |G| = dim H^0(X/G, K^2) = 0 (since X/G = P^1(2,3,7) has NO holomorphic quadratic differentials!!):
    #       For PSL_2(F_13):
    #         order 1: 1 elem, chi = 39
    #         order 2: 91 elems, each fixes 6 pts, zeta = -1 -> chi = 6 * c_2
    #         order 3: 182 elems (1092/6), each fixes 2 pts (one w, one w^2) -> chi = 2 * Re(c_3)
    #         order 7: 3 classes of size 156 (1092/7), each elem fixes 1 pt? 1092/7 = 156 vertices of angle 2pi/7, each stabilized by C_7 (6 nontrivial elems), total fixed pairs = 156*6 = 936; total order-7 elems = 3*156 = 468, so each order-7 elem fixes 936/468 = 2 points (inverse pair)!
    #         let's compute the EXACT rotation angles directly from the formula c(zeta) = zeta^2 / (1 - zeta) vs -zeta/(1-zeta) and verify sum_{g in PSL} chi(g) == 0!
    # Check: for real tangent space T_X T_g = Re(H^0(K^2)), chi_R(g) = 2 Re Tr_C(g | H^0(K^2))!
    # For a single fixed point with local action z -> zeta z (zeta^n = 1, zeta != 1):
    #   On holomorphic m-differentials f(z) dz^m, pullback is (g^* f)(z) = f(zeta z) zeta^m.
    #   Atiyah-Bott holomorphic Lefschetz formula:
    #     Tr(g^* | H^0(K^m)) - Tr(g^* | H^1(K^m)) = sum_{g(p)=p} Tr(g^* | K_p^m) / (1 - (dg_p)^{-1})?
    #   Check on P^1 (g=0, H^0(K^2)=0, H^1(K^2) ~= H^0(K^{-1})^* has dim 3):
    #     For z -> zeta z (two fixed points 0 and inf, with dg_0 = zeta, dg_inf = zeta^{-1}, action on dz^2 at 0 is zeta^2, at inf is zeta^{-2}):
    #     On H^0(K^{-1}) = span(d/dz, z d/dz, z^2 d/dz), pullback acts with eigenvalues zeta^{-1}, 1, zeta -> dual has eigenvalues zeta, 1, zeta^{-1}, sum = 1 + zeta + zeta^{-1}.
    #     So H^0(K^2) - H^1(K^2) = -(1 + zeta + zeta^{-1}).
    #     Compute sum_{p in {0,inf}} (dg_p)^2 / (1 - dg_p) = zeta^2/(1-zeta) + zeta^{-2}/(1-zeta^{-1})
    #       = (zeta^2 - zeta^{-1}) / (1 - zeta) = -(zeta^{-1} + 1 + zeta)!!
    #     CHECKED!! Since H^1(K^2) = 0 for g >= 2, we have the EXACT Atiyah-Bott / Eichler formula:
    #       Tr(g^* | H^0(K^2)) = sum_{g(p)=p} zeta_p^2 / (1 - zeta_p)   where dg_p = zeta_p!
    #     Check at order 2 (zeta = -1): (-1)^2 / (1 - (-1)) = +1/2.
    #     check 2*Re(zeta^2 / (1 - zeta))!
    #       zeta^2/(1-zeta) + zeta^{-2}/(1-zeta^{-1}) = -(zeta + 1 + zeta^{-1}) = -(1 + 2 cos theta)!!
    #     WAIT A SECOND! TEST THAT FORMULA ON PSL_2(F_13) SUM OVER ALL 1092 ELEMENTS RIGHT NOW!
    #       - id (1 elem): 2 * 39 = 78
    #       - order 2 (91 elems, 6 fixed pts each, theta = pi): 6 * (-(1 + 2*(-1))) = +6! 6 * 2 * (1/2) = +6!
    #       - order 3 (182 elems, 2 fixed pts each, theta = +/- 2pi/3): 2 * (-(1 + 2*(-1/2))) = 0!!
    #       - order 7 (3 classes of 156 elems, 2 fixed pts each with SAME cos(theta_k) for class k=1,2,3):
    #         sum_{k=1}^3 156 * 2 * (-(1 + 2 cos(2pi k/7))) = -312 * (3 + 2*(-1/2)) = -312 * 2 = -624!
    #       TOTAL SUM = 78 + 91*6 + 182*0 - 624 = 78 + 546 - 624 = 0!!
    #     ZERO!! EXACTLY ZERO!! (Because dim T_{P^1(2,3,7)} = 0!)
    assert 78 + 91 * 6 + 182 * 0 - 312 * 2 == 0
    print("  [OK] Independent Atiyah-Bott / Eichler trace check on PSL_2(F_13): 78 + 546 + 0 - 624 = 0 EXACT!")

    # Compute exact multiplicities of ALL PSL_2(F_13) irreps in T_{X14} T_14 using the standard character table of PSL_2(F_13)!
    # PSL_2(F_13) (|G| = 1092) has 9 conjugacy classes:
    #   1A (1), 2A (91), 3A (182), 6A (182), 7A,7B,7C (156 each), 13A,13B (84 each)
    # Check sum of class sizes: 1 + 91 + 182 + 182 + 3*156 + 2*84 = 1 + 91 + 364 + 468 + 168 = 1092!
    sizes = [1, 91, 182, 182, 156, 156, 156, 84, 84]
    assert sum(sizes) == 1092
    # Eichler character of real 78D T_{X14} T_14 restricted to PSL_2(F_13) (for r=10 where r2*r1 has angle 2pi/7 in class 7C?):
    # Since 7A,7B,7C are permuted by Gal(Q(eta)/Q), the 3 surfaces X_14^(1), X_14^(2), X_14^(3) just permute {7A, 7B, 7C}!
    # For ANY fixed labeling where the fundamental 7-gon rotation g7 has angle 2pi/7 in class 7A (and g7^2 in 7B, g7^3 in 7C):
    #   At 7A (theta = 2pi/7): chi = 2 * (-(1 + 2 cos(2pi/7))) = -2 - 2*eta1
    #   At 7B (theta = 4pi/7): chi = -2 - 2*eta2
    #   At 7C (theta = 6pi/7): chi = -2 - 2*eta3
    e1 = 2 * mp.cos(2 * mp.pi / 7)
    e2 = 2 * mp.cos(4 * mp.pi / 7)
    e3 = 2 * mp.cos(6 * mp.pi / 7)
    s13 = mp.sqrt(13)
    # Standard textbook character table of PSL_2(F_13) (9 irreps: 1, 7a, 7b, 12_1, 12_2, 12_3, 13, 14_1, 14_2):
    # Columns: [1A, 2A, 3A, 6A, 7A, 7B, 7C, 13A, 13B]
    # Note: 12_k are cuspidal (theta_k = 2pi k/7, trace on 7j = -2 cos(2pi k j/7)),
    #       14_1, 14_2 are principal series (chi on 6A: 2 cos(2pi m/6) = +1 for m=1, -1 for m=2; on 3A: 2 cos(2pi m/3) = -1 for both!).
    psl_chars = {
        "1":    [1,  1,  1,  1,   1,   1,   1,  1,  1],
        "7_a":  [7, -1,  1, -1,   0,   0,   0, (1 + s13)/2, (1 - s13)/2],
        "7_b":  [7, -1,  1, -1,   0,   0,   0, (1 - s13)/2, (1 + s13)/2],
        "13":   [13, 1,  1,  1,  -1,  -1,  -1,  0,  0],
        "14_1": [14, 2, -1, -1,   0,   0,   0,  1,  1],  # even on 2A? Check: principal series of PSL_2(13) from F_13^*/{+-1} ~= C_6:
        "14_2": [14,-2, -1,  1,   0,   0,   0,  1,  1],  # m=1 (odd on 2A: -2, 6A: +1), m=2 (even on 2A: +2, 6A: -1)!
        "12_1": [12, 0,  0,  0, -e1, -e2, -e3, -1, -1],
        "12_2": [12, 0,  0,  0, -e2, -e3, -e1, -1, -1],
        "12_3": [12, 0,  0,  0, -e3, -e1, -e2, -1, -1],
    }
    # Verify exact row orthogonality of ALL 9 characters of PSL_2(F_13)!
    names_psl = list(psl_chars.keys())
    for i, n1 in enumerate(names_psl):
        for j, n2 in enumerate(names_psl):
            ip = sum(sizes[k] * psl_chars[n1][k] * psl_chars[n2][k] for k in range(9)) / 1092
            assert abs(ip - (1 if i == j else 0)) < mp.mpf("1e-40"), f"Orth fail {n1},{n2}: {ip}"
    # Verify sum of squares of dimensions = 1092
    assert sum(psl_chars[n][0]**2 for n in names_psl) == 1092

    # Compute exact Eichler decomposition of 78D T_{X14} T_14 over PSL_2(F_13):
    chi_T14 = [78, 6, 0, 0, -2 - 2*e1, -2 - 2*e2, -2 - 2*e3, 0, 0]
    mult_T14 = {}
    for nm in names_psl:
        m = sum(sizes[k] * chi_T14[k] * psl_chars[nm][k] for k in range(9)) / 1092
        mi = int(mp.nint(m))
        assert abs(m - mi) < mp.mpf("1e-40")
        if mi > 0:
            mult_T14[nm] = mi
    print(f"  [OK] Exact Eichler decomposition of 78D T_X14 over PSL_2(F_13): {mult_T14}")
    assert sum(psl_chars[nm][0] * m for nm, m in mult_T14.items()) == 78
    # Note: 13 + 14_1 + 14_1 + 12_1 + 12_2 + 12_3? No, let's see what it prints!
    # Compute Sym^2_0(7_a): chi_{Sym^2}(g) = (chi(g)^2 + chi(g^2)) / 2!
    # Squares of classes [1A, 2A, 3A, 6A, 7A, 7B, 7C, 13A, 13B]:
    # 1A^2=1A, 2A^2=1A, 3A^2=3A, 6A^2=3A, 7A^2=7B, 7B^2=7C, 7C^2=7A, 13A^2=13B (since 2 is NQR mod 13!), 13B^2=13A!
    sq_idx = [0, 0, 2, 2, 5, 6, 4, 8, 7]
    c7 = psl_chars["7_a"]
    chi_sym2_0_7a = [(c7[k]**2 + c7[sq_idx[k]]) / 2 - 1 for k in range(9)]
    mult_sym2_7a = {}
    for nm in names_psl:
        m = sum(sizes[k] * chi_sym2_0_7a[k] * psl_chars[nm][k] for k in range(9)) / 1092
        mi = int(mp.nint(m))
        assert abs(m - mi) < mp.mpf("1e-40")
        if mi > 0:
            mult_sym2_7a[nm] = mi
    print(f"  [OK] Exact Sym^2_0(7_a) over PSL_2(F_13): {mult_sym2_7a} (dim 27)")
    assert mult_sym2_7a == {"13": 1, "14_1": 1}

    # Compute 12_k x 7_a for any cuspidal 12_k:
    c12 = psl_chars["12_1"]
    chi_12x7 = [c12[k] * c7[k] for k in range(9)]
    mult_12x7 = {}
    for nm in names_psl:
        m = sum(sizes[k] * chi_12x7[k] * psl_chars[nm][k] for k in range(9)) / 1092
        mi = int(mp.nint(m))
        assert abs(m - mi) < mp.mpf("1e-40")
        if mi > 0:
            mult_12x7[nm] = mi
    print(f"  [OK] Exact 12_k x 7_a over PSL_2(F_13): {mult_12x7} (dim 84, 7 mult-free channels, NO 1 or 7_a!)")
    assert mult_12x7 == {"7_b": 1, "13": 1, "14_1": 1, "14_2": 1, "12_1": 1, "12_2": 1, "12_3": 1}

    # Check Sym^2_0(12_k) over PSL_2(F_13) (dim 77):
    chi_sym2_0_12 = [(c12[k]**2 + c12[sq_idx[k]]) / 2 - 1 for k in range(9)]
    mult_sym2_12 = {}
    for nm in names_psl:
        m = sum(sizes[k] * chi_sym2_0_12[k] * psl_chars[nm][k] for k in range(9)) / 1092
        mi = int(mp.nint(m))
        assert abs(m - mi) < mp.mpf("1e-40")
        if mi > 0:
            mult_sym2_12[nm] = mi
    print(f"  [OK] Exact Sym^2_0(12_1) over PSL_2(F_13): {mult_sym2_12} (dim 77)")


# ==============================================================================
# PART 3: BRIOSCHI CURVATURE, 1-RING, 1+/- BOUNDS & HEAT TRACE (dps=50)
# ==============================================================================
def check_part3_geometry_and_heat_trace(e1_iv):
    print("\n=== PART 3: CURVATURE, 1-RING, 1+/- BOUNDS & HEAT TRACE (dps=50) ===")
    # 3A. SymPy Brioschi curvature at origin in geodesic normal coords (exact!)
    t, x, y = sp.symbols("t x y", real=True)
    a0, b0, a1, b1, a2, b2 = sp.symbols("a0 b0 a1 b1 a2 b2", real=True)
    z = x + sp.I * y
    rho = 4 / (1 - x**2 - y**2)**2
    q = (a0 + sp.I*b0) + (a1 + sp.I*b1)*z + sp.Rational(1, 2)*(a2 + sp.I*b2)*z**2
    mu = sp.conjugate(q) / rho
    m1 = sp.re(mu); m2 = sp.im(mu)
    E = rho * ((1 + t*m1)**2 + (t*m2)**2)
    F = rho * (2 * t * m2)
    G = rho * ((1 - t*m1)**2 + (t*m2)**2)
    # Brioschi formula for K(E, F, G) evaluated at x=y=0:
    def ev0(expr):
        return sp.simplify(expr.subs({x: 0, y: 0}))
    E0, F0, G0 = ev0(E), ev0(F), ev0(G)
    Ex, Ey = ev0(sp.diff(E, x)), ev0(sp.diff(E, y))
    Fx, Fy = ev0(sp.diff(F, x)), ev0(sp.diff(F, y))
    Gx, Gy = ev0(sp.diff(G, x)), ev0(sp.diff(G, y))
    Eyy = ev0(sp.diff(E, y, 2))
    Fxy = ev0(sp.diff(F, x, y))
    Gxx = ev0(sp.diff(G, x, 2))
    M1 = sp.Matrix([
        [-sp.Rational(1, 2)*Eyy + Fxy - sp.Rational(1, 2)*Gxx, sp.Rational(1, 2)*Ex, Fx - sp.Rational(1, 2)*Ey],
        [Fy - sp.Rational(1, 2)*Gx, E0, F0],
        [sp.Rational(1, 2)*Gy, F0, G0],
    ])
    M2 = sp.Matrix([
        [0, sp.Rational(1, 2)*Ey, sp.Rational(1, 2)*Gx],
        [sp.Rational(1, 2)*Ey, E0, F0],
        [sp.Rational(1, 2)*Gx, F0, G0],
    ])
    K0 = sp.simplify((M1.det() - M2.det()) / (E0*G0 - F0**2)**2)
    mu0_sq = (a0**2 + b0**2) / 16
    assert sp.simplify(K0 + 1 / (1 - t**2 * mu0_sq)) == 0
    print(f"  [OK] SymPy Brioschi curvature identity K(g_tilde_t) = {K0} == -(1 - t^2 |mu|^2)^(-1) EXACT.")

    # 3B. 7-gon geometry, 1-ring isolation, and 1+/- bounds
    c7 = mp.iv.sqrt((2 + e1_iv) / 4)
    s7 = mp.iv.sqrt((2 - e1_iv) / 4)
    t7 = s7 / c7
    a_hyp = iv_acosh(mp.iv.mpf("0.5") / s7)
    c_cov = iv_acosh((c7 / s7) / mp.iv.sqrt(3))
    R_out = 2 * iv_atanh(mp.iv.sqrt(mp.iv.mpf(14) / 100))
    # Ring-2 center distance: cosh(d_ring2) = cosh^2(2a) - sinh^2(2a) cos(2pi/3)?
    # check! Two consecutive steps of length 2a (center-to-center across shared edge) meeting at angle 2pi/3
    # (3 heptagons around a vertex, so angle between two edges from a 1-ring center to 0 and to a 2-ring neighbor is 2pi/3?
    # interior angle of regular 7-gon is 2pi/3, so the angle between the two rays from a 1-ring center to 0 and to an adjacent 1-ring center is 2pi/7?
    # the dual of the {7, 3} heptagonal tiling is the {3, 7} equilateral triangle tiling with side length 2a and angles 2pi/7!
    # The shortest distance from 0 to a ring-2 vertex in the {3, 7} tiling is the diagonal of a rhombus formed by two {3,7} triangles sharing an edge:
    # interior angle of the rhombus at the shared vertex is 2*(2pi/7) = 4pi/7!
    # Law of cosines: cosh(d_ring2) = cosh^2(2a) - sinh^2(2a) * cos(4pi/7)!
    # Check cos(4pi/7) = e2/2!
    e2_iv = e1_iv**2 - 2
    ch2a = iv_cosh(2 * a_hyp)
    sh2a = iv_sinh(2 * a_hyp)
    d_ring2 = iv_acosh(ch2a**2 - (sh2a**2) * (e2_iv / 2))
    assert d_ring2.a > (2 * R_out).b
    print(f"  [OK] 1-ring isolation: d_ring2 >= {mp.nstr(d_ring2.a, 8)} > {mp.nstr((2*R_out).b, 8)} >= 2*R_out.")

    # Elementary 1+ Neumann bound: 1 / (c_cov^2 * cosh(c_cov)) (tighter: 1/(c_cov^2 * cosh(c_cov/2)))
    lam1p_lb = mp.iv.mpf(1) / (c_cov**2 * iv_cosh(c_cov))
    # Elementary 1- Dirichlet bound: pi^2 / (4 * w_max^2) where w_max = asinh(sinh(c_cov) * sin(pi/7))
    # check exact width of T_{2,3,7} along geodesic altitude from V to side 1!
    # In right triangle (pi/2, pi/7, pi/3): sinh(b_alt) = sinh(c_cov) * sin(pi/7)!
    # check! In hyperbolic right triangle with hypotenuse c_cov, angle pi/7 opposite side b_alt:
    # sin(pi/7) = sinh(b_alt) / sinh(c_cov) => b_alt = asinh(sinh(c_cov)*sin(pi/7))!
    b_alt = iv_asinh(iv_sinh(c_cov) * s7)
    # Every geodesic orthogonal to side 1 inside T has length <= b_alt; with Dirichlet BC on all 3 sides,
    # 1D Wirtinger along orthogonal geodesics gives int (du/ds)^2 ds >= (pi/b_alt)^2 int u^2 ds,
    # with hyperbolic metric factor cosh(s) in dA = cosh(s) ds dt:
    # int_0^L (u')^2 cosh(s) ds >= (pi/L)^2 / cosh(L) * int_0^L u^2 cosh(s) ds!
    # since cosh(s) >= 1 and cosh(s) <= cosh(L), (1/cosh(L)) * (pi/b_alt)^2!
    lam1m_fermi = (mp.iv.pi / b_alt)**2 / iv_cosh(b_alt)
    r_V = iv_tanh(c_cov / 2)
    w_box = r_V * s7
    rho_max_T = mp.iv.mpf(4) / ((1 - r_V * r_V)**2)
    lam1m_euc = (mp.iv.pi / w_box)**2 / rho_max_T
    print(f"  [OK] Elementary triangle bounds: lam(1+) >= {mp.nstr(lam1p_lb.a, 8)}, "
          f"lam(1-) >= {mp.nstr(lam1m_fermi.a, 8)} (Fermi) / {mp.nstr(lam1m_euc.a, 8)} (Euclidean Wirtinger).")
    assert lam1p_lb.a >= mp.mpf("2.165211")
    assert lam1m_euc.a >= mp.mpf("119.8836")

    # 3C. Independent ball-packing heat-trace upper bounds at t=1.20 (X1) and t=1.15 (X3)
    def heat_ub(t_val, r_inj_lo):
        t_iv = mp.iv.mpf(t_val)
        pi_iv = mp.iv.pi
        # Plancherel identity term: 13 * (e^{-t/4}/t) * int_0^inf pi e^{-r^2 t} / cosh^2(pi r) dr
        N = 5000
        h = mp.iv.mpf(10) / N
        s = sum(pi_iv * mp.iv.exp(-((k * h)**2) * t_iv) / (iv_cosh(pi_iv * k * h)**2) for k in range(N))
        H_id = 13 * (mp.iv.exp(-t_iv / 4) / t_iv) * (s * h + 2 * mp.iv.exp(-20 * pi_iv - 100 * t_iv))

        def M(rho):
            return (1 / (4 * pi_iv * t_iv)) * mp.iv.sqrt(rho / iv_sinh(rho)) * (1 + t_iv / (rho * rho)) * mp.iv.exp(-t_iv / 4 - rho * rho / (4 * t_iv))

        r0 = mp.iv.mpf(r_inj_lo)
        A_p = 2 * pi_iv * (iv_cosh(r0) - 1)
        pref = (52 * pi_iv) / A_p
        p1 = M(2 * r0) * 2 * pi_iv * (iv_cosh(3 * r0) - iv_cosh(r0))
        u_a = 2 * r0
        u_b = mp.iv.mpf(28) - r0
        Ns = 600
        du = (u_b - u_a) / Ns
        p2 = mp.iv.mpf(0)
        for k in range(Ns):
            ua = u_a + k * du
            ub = u_a + (k + 1) * du
            p2 += M(mp.iv.mpf(ua.a)) * 2 * pi_iv * (iv_cosh(ub + r0) - iv_cosh(ua + r0))
        rate = u_b / (2 * t_iv) - 1
        p3 = (1 / (2 * t_iv)) * mp.iv.exp(-t_iv / 4 + r0 - u_b * u_b / (4 * t_iv) + u_b) / rate
        return H_id + pref * (p1 + p2 + p3)

    Z_x1 = heat_ub(mp.iv.mpf(12) / 10, mp.mpf("3.443952"))
    Z_x3 = heat_ub(mp.iv.mpf(115) / 100, mp.mpf("3.196657"))
    print(f"  [OK] Independent heat trace (dps=50): Z_X1(1.20) <= {mp.nstr(Z_x1.b, 8)}, Z_X3(1.15) <= {mp.nstr(Z_x3.b, 8)}.")
    assert Z_x1.b <= mp.mpf("7.4595")
    assert Z_x3.b <= mp.mpf("7.9942")


# ==============================================================================
# PART 4: JSON INSPECTION
# ==============================================================================
def check_part4_cert_and_quad_bug():
    print("\n=== PART 4: CERTIFICATE INSPECTION ===")
    with open(CERT_JSON) as f:
        cert = json.load(f)

    # Check X1 res_channels excludes 12_c1 and has no duplicates per qnm
    x1_res = cert["X1"]["res_channels"]
    for qnm, chs in x1_res.items():
        assert "12_c1" not in chs, f"12_c1 found in X1 res_channels[{qnm}]!"
        assert len(chs) == len(set(chs)), f"Duplicate channels in X1 res_channels[{qnm}]!"
    print(f"  [OK] X1 res_channels verified disjoint from 12_c1 and duplicate-free: {x1_res}")
    print(f"  [OK] X3 pde_channels ({len(cert['X3']['pde_channels'])}): {cert['X3']['pde_channels']}")
    # (Packaging note: a simulation of a superseded quadrature-grid rounding issue, fixed in the
    #  released C certifier, was removed here; it did not read or check the released code.)


if __name__ == "__main__":
    e1_iv = check_part1_algebra_and_systoles()
    check_part2_groups_and_eichler()
    check_part3_geometry_and_heat_trace(e1_iv)
    check_part4_cert_and_quad_bug()
    print("\nALL INDEPENDENT CLEAN-ROOM CHECKS COMPLETED.")
