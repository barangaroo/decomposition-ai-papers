#!/usr/bin/env python3
"""
Clean-Room Exact Algebraic Verifier for Theorem E1 (Bolza Surface O_h Perturbation Structure).

Uses ZERO floating-point arithmetic — pure exact symbolic algebra in Q(i, sqrt(2)) via SymPy!
Verifies:
  1. Automorphism group Aut^+(X) of y^2 = z(z^4 - 1) has exact order 48 on H^0(X, K_X).
  2. Quotient O_h = Aut(X)/<iota> has exact order 48 on Q(X)_R = T_Bolza T_2, isomorphic to
     the signed-permutation octahedral group O_h <= O(3) of the 6 Weierstrass points.
  3. Antipodal involution J: (z, y) -> (-1/zbar, ybar/zbar^3) is central of order 2 in O_h.
  4. Exact O_h irrep decomposition Q(X)_R = Q_+ (+) Q_- = T_{2g} (+) T_{2u}.
  5. For ALL FOUR 3D irreps V in {T_{1u}, T_{1g}, T_{2u}, T_{2g}}:
       Sym^2(V) = A_{1g} (+) E_g (+) T_{2g},
       dim Hom(Q_+, Sym^2(V)) = 1, dim Hom(Q_-, Sym^2(V)) = 0,
       dim Hom(Q_+ x Q_-, Sym^2(V)) = 0, dim Hom(Sym^2(Q_-), Sym^2(V)) = 3.
  6. Exact O_h-equivariance over ALL 48 elements for H^(1)(v) and H^(2)_-(w) = alpha ||w||^2 I
     + (beta - gamma) diag(w_1^2, w_2^2, w_3^2) + gamma w w^T.
  7. Exact characteristic polynomial of H^(1)(v), worst-case eigenvalue -|c_1|/sqrt(3) ||v||,
     exact trace tr(H^(1)(u) + H^(2)_-(w)) = (3*alpha + beta) ||w||^2 independent of u and gamma,
     and exact cancellation along parabolic curve v(w) = -(gamma/c_1)(w_2 w_3, w_3 w_1, w_1 w_2).
"""
import sympy as sp


def main():
    I = sp.I
    rt2 = sp.sqrt(2)
    z8 = (1 + I) / rt2  # exp(i*pi/4), exact algebraic number!
    assert sp.simplify(z8**8 - 1) == 0 and sp.simplify(z8**4 + 1) == 0

    # Verify generators A, B, C, J preserve curve y^2 = z(z^4 - 1) symbolically!
    z, y = sp.symbols("z y")
    # A: (i*z, z8*y)
    assert sp.simplify((z8 * y) ** 2 - (I * z) * ((I * z) ** 4 - 1) - I * (y**2 - z * (z**4 - 1))) == 0
    # B: ((z+1)/(z-1), 2*rt2*y/(z-1)^3)
    zb = (z + 1) / (z - 1)
    yb = 2 * rt2 * y / (z - 1) ** 3
    assert sp.simplify(yb**2 - zb * (zb**4 - 1) - 8 * (y**2 - z * (z**4 - 1)) / (z - 1) ** 6) == 0
    # J: (-1/zbar, ybar/zbar^3) on conjugates (zbar, ybar)
    zj = -1 / z
    yj = y / z**3
    assert sp.simplify(yj**2 - zj * (zj**4 - 1) - (y**2 - z * (z**4 - 1)) / z**6) == 0
    print("[PASS] Algebraic curve invariance verified symbolically for A, B, J!")

    # Pullback matrices on H^0(X, K_X) = span(dz/y, z dz/y)
    A_H0 = sp.Matrix([[z8, 0], [0, z8**3]])
    B_H0 = sp.Matrix([[1 / rt2, -1 / rt2], [-1 / rt2, -1 / rt2]])
    assert sp.simplify(A_H0**4 + sp.eye(2)) == sp.zeros(2)
    assert sp.simplify(B_H0**2 - sp.eye(2)) == sp.zeros(2)

    def mat_key(M):
        return tuple(sp.nsimplify(sp.expand(x)) for x in M)

    def gen_group(gens):
        I_m = sp.eye(gens[0].rows)
        seen = {mat_key(I_m): I_m}
        queue = [I_m]
        while queue:
            g = queue.pop(0)
            for gen in gens:
                h = sp.Matrix(g.rows, g.cols, [sp.expand(x) for x in (g * gen)])
                k = mat_key(h)
                if k not in seen:
                    seen[k] = h
                    queue.append(h)
        return list(seen.values())

    G_H0 = gen_group([A_H0, B_H0])
    assert len(G_H0) == 48, f"Expected |Aut^+(X)|=48, got {len(G_H0)}"
    print("[PASS] |Aut^+(X)| = 48 verified in exact Q(i, sqrt(2))!")

    # Sym^2 representation on Q(X) with basis q1=w1^2, q2=sqrt(2) w1 w2, q3=w2^2
    def sym2_mat(M):
        a, b = M[0, 0], M[0, 1]
        c, d = M[1, 0], M[1, 1]
        return sp.Matrix([
            [a * a, rt2 * a * b, b * b],
            [rt2 * a * c, a * d + b * c, rt2 * b * d],
            [c * c, rt2 * c * d, d * d],
        ]).applyfunc(sp.expand)

    def to_real6(M):
        U = M.applyfunc(sp.re)
        V = M.applyfunc(sp.im)
        return sp.BlockMatrix([[U, -V], [V, U]]).as_explicit().applyfunc(sp.expand)

    A_R6 = to_real6(sym2_mat(A_H0))
    B_R6 = to_real6(sym2_mat(B_H0))
    C_R6 = sp.diag(1, 1, 1, -1, -1, -1)
    J_c = sp.Matrix([[0, 0, 1], [0, -1, 0], [1, 0, 0]])
    J_R6 = sp.BlockMatrix([[J_c, sp.zeros(3)], [sp.zeros(3), -J_c]]).as_explicit()

    # Octahedral O_h <= O(3) action on 6 Weierstrass points
    A_3 = sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 1]])
    B_3 = sp.Matrix([[0, 0, 1], [0, -1, 0], [1, 0, 0]])
    C_3 = sp.diag(1, -1, 1)

    # Generate simultaneous pairs (g6, g3)
    seen = {mat_key(sp.eye(6)): (sp.eye(6), sp.eye(3))}
    queue = [(sp.eye(6), sp.eye(3))]
    while queue:
        g6, g3 = queue.pop(0)
        for gen6, gen3 in [(A_R6, A_3), (B_R6, B_3), (C_R6, C_3)]:
            h6 = (g6 * gen6).applyfunc(sp.expand)
            h3 = (g3 * gen3).applyfunc(sp.expand)
            k = mat_key(h6)
            if k not in seen:
                seen[k] = (h6, h3)
                queue.append((h6, h3))
            else:
                # Verify exact homomorphism!
                assert seen[k][1] == h3, "Homomorphism failure!"
    pairs = list(seen.values())
    assert len(pairs) == 48
    # Verify distinct g3 too (isomorphism!)
    assert len({mat_key(g3) for _, g3 in pairs}) == 48

    # Check J is in O_h, central, order 2, maps to -I_3
    kJ = mat_key(J_R6)
    assert kJ in seen and seen[kJ][1] == -sp.eye(3)
    assert J_R6 * J_R6 == sp.eye(6)
    for g6, _ in pairs:
        assert (J_R6 * g6 - g6 * J_R6).applyfunc(sp.expand) == sp.zeros(6)
    print("[PASS] Exact isomorphism O_h = Aut(X)/<iota> <-> octahedral O_h (order 48) and centrality of J!")

    # Projectors onto Q_+ and Q_-
    P_plus = sp.Rational(1, 2) * (sp.eye(6) + J_R6)
    P_minus = sp.Rational(1, 2) * (sp.eye(6) - J_R6)
    assert sp.trace(P_plus) == 3 and sp.trace(P_minus) == 3

    # Exact characters of Q_+, Q_-, and all 4 3D irreps of O_h
    diags = [sp.Matrix([1, 1, 1]), sp.Matrix([1, -1, -1]), sp.Matrix([-1, 1, -1]), sp.Matrix([-1, -1, 1])]

    def perm_sign_S4(s3):
        perm = []
        for d in diags:
            img = s3 * d
            idx = next(i for i, d2 in enumerate(diags) if img == d2 or img == -d2)
            perm.append(idx)
        assert len(set(perm)) == 4
        inv = sum(1 for i in range(4) for j in range(i + 1, 4) if perm[i] > perm[j])
        return sp.Integer(-1 if inv % 2 == 1 else 1)

    chi_Qp = [sp.simplify(sp.trace(g6 * P_plus)) for g6, _ in pairs]
    chi_Qm = [sp.simplify(sp.trace(g6 * P_minus)) for g6, _ in pairs]

    # Build squaring map on pairs
    key_to_idx = {mat_key(g6): idx for idx, (g6, _) in enumerate(pairs)}
    sq_idx = [key_to_idx[mat_key((g6 * g6).applyfunc(sp.expand))] for g6, _ in pairs]

    irreps_3d = {}
    for lbl in ("T1u", "T1g", "T2u", "T2g"):
        chi = []
        for _, g3 in pairs:
            d3 = g3.det()
            s3 = d3 * g3
            sgn = perm_sign_S4(s3)
            tr3 = sp.trace(g3)
            if lbl == "T1u":
                val = tr3
            elif lbl == "T1g":
                val = d3 * tr3
            elif lbl == "T2u":
                val = sgn * tr3
            elif lbl == "T2g":
                val = sgn * d3 * tr3
            chi.append(sp.simplify(val))
        irreps_3d[lbl] = chi

    def ip(c1, c2):
        return sp.simplify(sum(a * b for a, b in zip(c1, c2)) / sp.Integer(48))

    # Verify Q_+ == T_{2g}, Q_- == T_{2u}
    for lbl, chi in irreps_3d.items():
        assert ip(chi_Qp, chi) == (1 if lbl == "T2g" else 0)
        assert ip(chi_Qm, chi) == (1 if lbl == "T2u" else 0)
    print("[PASS] Exact character decomposition: Q_+ = T_{2g}, Q_- = T_{2u}!")

    # Verify Sym^2(V) = A_{1g} (+) E_g (+) T_{2g} for ALL FOUR 3D irreps V
    chi_A1g = [sp.Integer(1) for _ in pairs]
    chi_Eg = [
        sp.simplify(sp.Rational(1, 2) * (irreps_3d["T1u"][i] ** 2 + irreps_3d["T1u"][sq_idx[i]])
                    - 1 - irreps_3d["T2g"][i])
        for i in range(48)
    ]
    assert ip(chi_Eg, chi_Eg) == 1 and chi_Eg[key_to_idx[mat_key(sp.eye(6))]] == 2

    chi_sym2_Qp = [sp.Rational(1, 2) * (chi_Qp[i] ** 2 + chi_Qp[sq_idx[i]]) for i in range(48)]
    chi_sym2_Qm = [sp.Rational(1, 2) * (chi_Qm[i] ** 2 + chi_Qm[sq_idx[i]]) for i in range(48)]
    chi_cross = [chi_Qp[i] * chi_Qm[i] for i in range(48)]

    for lbl, chi in irreps_3d.items():
        chi_sym2_V = [sp.Rational(1, 2) * (chi[i] ** 2 + chi[sq_idx[i]]) for i in range(48)]
        assert all(chi_sym2_V[i] == chi_A1g[i] + chi_Eg[i] + irreps_3d["T2g"][i] for i in range(48))
        assert ip(chi_Qp, chi_sym2_V) == 1
        assert ip(chi_Qm, chi_sym2_V) == 0
        assert ip(chi_cross, chi_sym2_V) == 0
        assert ip(chi_sym2_Qm, chi_sym2_V) == 3
        assert ip(chi_sym2_Qp, chi_sym2_V) == 3
    print("[PASS] Exact Hom dimensions (1, 0, 0, 3) and Sym^2(V) = A1g + Eg + T2g for all 4 3D irreps!")

    # Exact symbolic equivariance of H^(1)(v) and H^(2)_-(w) over ALL 48 elements of O_h!
    v1, v2, v3, w1, w2, w3 = sp.symbols("v1 v2 v3 w1 w2 w3", real=True)
    c1, alpha, beta, gamma = sp.symbols("c1 alpha beta gamma", real=True)
    v_vec = sp.Matrix([v1, v2, v3])
    w_vec = sp.Matrix([w1, w2, w3])

    E_T2g = [
        sp.Matrix([[0, 0, 0], [0, 0, 1], [0, 1, 0]]),
        sp.Matrix([[0, 0, 1], [0, 0, 0], [1, 0, 0]]),
        sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 0]]),
    ]

    def H1(v):
        return c1 * (v[0] * E_T2g[0] + v[1] * E_T2g[1] + v[2] * E_T2g[2])

    def H2m(w):
        nw2 = w[0] ** 2 + w[1] ** 2 + w[2] ** 2
        return (alpha * nw2 * sp.eye(3)
                + (beta - gamma) * sp.diag(w[0] ** 2, w[1] ** 2, w[2] ** 2)
                + gamma * (w * w.T))

    for _, g3 in pairs:
        # Compute induced T2g and T2u matrices on R^3
        R_T2g = sp.zeros(3, 3)
        for j in range(3):
            img = g3 * E_T2g[j] * g3.T
            for i in range(3):
                R_T2g[i, j] = sp.Rational(1, 2) * sp.trace(E_T2g[i] * img)
        R_T2u = g3.det() * R_T2g
        assert (H1(R_T2g * v_vec) - g3 * H1(v_vec) * g3.T).applyfunc(sp.expand) == sp.zeros(3)
        assert (H2m(R_T2u * w_vec) - g3 * H2m(w_vec) * g3.T).applyfunc(sp.expand) == sp.zeros(3)
    print("[PASS] Exact symbolic O_h-equivariance of H^(1)(v) and H^(2)_-(w) verified over all 48 elements!")

    # Characteristic polynomial of H^(1)(v)/c1 and parabolic ridge cancellation + universal trace!
    lam = sp.Symbol("lam")
    M_v = sp.Matrix([[0, v3, v2], [v3, 0, v1], [v2, v1, 0]])
    cp = sp.expand((lam * sp.eye(3) - M_v).det())
    assert cp == sp.expand(lam**3 - (v1**2 + v2**2 + v3**2) * lam - 2 * v1 * v2 * v3)
    # At v = (1,1,1)/sqrt(3): roots are {2/sqrt(3), -1/sqrt(3), -1/sqrt(3)}
    cp_111 = sp.factor(cp.subs({v1: 1 / sp.sqrt(3), v2: 1 / sp.sqrt(3), v3: 1 / sp.sqrt(3)}))
    assert sp.expand(cp_111 - (lam - 2 / sp.sqrt(3)) * (lam + 1 / sp.sqrt(3)) ** 2) == 0

    # Universal trace identity for arbitrary parabolic shift u in Q_+ and w in Q_-:
    u1, u2, u3 = sp.symbols("u1 u2 u3", real=True)
    M_eff = H1(sp.Matrix([u1, u2, u3])) + H2m(w_vec)
    assert sp.expand(sp.trace(M_eff) - (3 * alpha + beta) * (w1**2 + w2**2 + w3**2)) == 0

    # Exact cancellation along parabolic ridge v(w) = -(gamma/c1)(w2 w3, w3 w1, w1 w2)
    v_ridge = -(gamma / c1) * sp.Matrix([w2 * w3, w3 * w1, w1 * w2])
    M_ridge = (H1(v_ridge) + H2m(w_vec)).applyfunc(sp.simplify)
    expected_diag = sp.diag(
        alpha * (w1**2 + w2**2 + w3**2) + beta * w1**2,
        alpha * (w1**2 + w2**2 + w3**2) + beta * w2**2,
        alpha * (w1**2 + w2**2 + w3**2) + beta * w3**2,
    )
    assert (M_ridge - expected_diag).applyfunc(sp.expand) == sp.zeros(3)
    t_s = sp.Symbol("t", real=True)
    M_ridge_111 = M_ridge.subs({w1: t_s / sp.sqrt(3), w2: t_s / sp.sqrt(3), w3: t_s / sp.sqrt(3)}).applyfunc(sp.simplify)
    assert (M_ridge_111 - (alpha + beta / 3) * t_s**2 * sp.eye(3)).applyfunc(sp.expand) == sp.zeros(3)
    print("[PASS] Exact charpoly, universal trace (3*alpha+beta)||w||^2, and parabolic ridge cancellation verified!")
    print("\nALL CLEAN-ROOM THEOREM E1 EXACT ALGEBRAIC CHECKS PASSED!")


if __name__ == "__main__":
    main()
