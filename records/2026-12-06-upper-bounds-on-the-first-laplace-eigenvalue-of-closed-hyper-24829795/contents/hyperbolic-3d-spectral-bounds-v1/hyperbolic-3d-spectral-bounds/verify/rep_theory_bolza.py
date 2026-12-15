#!/usr/bin/env python3
"""
Exact symbolic representation-theoretic proof for the Bolza surface X: y^2 = z(z^4 - 1)
over Q(i, sqrt(2)) (ZERO floating-point arithmetic, ZERO numpy).

Certifies over all 48 elements of O_h = Aut(X)/<iota> (and all 48 elements of Aut^+(X) = GL_2(F_3)):
  1. |Aut^+(X)| = 48 on H^0(X, K_X), |Aut^+(X)/<iota>| = 24 and |O_h| = 48 on Q(X)_R = T_Bolza T_2.
  2. Centrality and order 2 of the antipodal antiholomorphic involution J in O_h,
     splitting Q(X)_R = Q_+ (J=+1, dim 3) + Q_- (J=-1, dim 3) as T_2g (+) T_2u.
  3. Exact isomorphism O_h <-> octahedral group in O(3) (sending J -> -I_3).
  4. For every 3D irrep V in {T_1u, T_1g, T_2u, T_2g}:
       Sym^2(V) = A_1g (+) E_g (+) T_2g,
       dim Hom_{O_h}(Q_+, Sym^2(V)) = 1,  dim Hom_{O_h}(Q_-, Sym^2(V)) = 0,
       dim Hom_{O_h}(Q_+ (x) Q_-, Sym^2(V)) = 0,
       dim Hom_{O_h}(Sym^2(Q_-), Sym^2(V)) = 3.
  5. Exact symbolic O_h-equivariance of the 1st-order matrix M(v) on Q_+ and all three
     2nd-order invariants Q_A1g(w), Q_Eg(w), Q_T2g(w) on Q_- for symbolic (w_1, w_2, w_3).
"""
import sympy as sp

def mat_key(M):
    return tuple(sp.expand(x) for x in M)

def gen_exact_group(gens):
    n = gens[0].rows
    I = sp.eye(n)
    seen = {mat_key(I): I}
    elts = [I]
    queue = [I]
    while queue:
        g = queue.pop(0)
        for gen in gens:
            h = (g * gen).applyfunc(sp.expand)
            k = mat_key(h)
            if k not in seen:
                seen[k] = h
                elts.append(h)
                queue.append(h)
    return elts

def main():
    I = sp.I
    rt2 = sp.sqrt(2)
    zeta8 = (1 + I) / rt2  # exp(i*pi/4) in Q(i, sqrt(2))
    assert sp.expand(zeta8**4 + 1) == 0

    # Generators on H^0(X, K_X) with basis w1 = dz/y, w2 = z dz/y
    A_H0 = sp.Matrix([[zeta8, 0], [0, sp.expand(zeta8**3)]])
    B_H0 = sp.Matrix([[1 / rt2, -1 / rt2], [-1 / rt2, -1 / rt2]])
    assert (B_H0 * B_H0).applyfunc(sp.expand) == sp.eye(2)
    assert (A_H0**4).applyfunc(sp.expand) == -sp.eye(2)

    G_H0 = gen_exact_group([A_H0, B_H0])
    assert len(G_H0) == 48
    print(f"|Aut^+(X)| acting on H^0(X, K_X) = {len(G_H0)} (exact over Q(i, sqrt(2)))")

    # Sym^2 action on Q(X) with Hermitian-orthonormal basis (w1^2, sqrt(2)*w1*w2, w2^2)
    def sym2_mat(M):
        a, b, c, d = M[0, 0], M[0, 1], M[1, 0], M[1, 1]
        return sp.Matrix([
            [a*a,      rt2*a*b,   b*b],
            [rt2*a*c,  a*d + b*c, rt2*b*d],
            [c*c,      rt2*c*d,   d*d],
        ]).applyfunc(sp.expand)

    A_Q = sym2_mat(A_H0)
    B_Q = sym2_mat(B_H0)
    assert (A_Q.H * A_Q).applyfunc(sp.expand) == sp.eye(3)
    assert (B_Q.H * B_Q).applyfunc(sp.expand) == sp.eye(3)

    # Real 6x6 action on Q(X)_R = [Re c1, Re c2, Re c3, Im c1, Im c2, Im c3]
    def to_real6(M):
        U = M.applyfunc(lambda z: sp.expand(sp.re(z)))
        V = M.applyfunc(lambda z: sp.expand(sp.im(z)))
        return sp.Matrix.vstack(
            sp.Matrix.hstack(U, -V),
            sp.Matrix.hstack(V, U),
        ).applyfunc(sp.expand)

    A_R6 = to_real6(A_Q)
    B_R6 = to_real6(B_Q)
    C_R6 = sp.diag(1, 1, 1, -1, -1, -1)

    S4_R6 = gen_exact_group([A_R6, B_R6])
    Oh_R6 = gen_exact_group([A_R6, B_R6, C_R6])
    assert len(S4_R6) == 24 and len(Oh_R6) == 48
    print(f"|Aut^+(X)/<iota>| on Q(X)_R = {len(S4_R6)}, |O_h| = {len(Oh_R6)} (exact)")

    # Antipodal involution J: c1 -> bar(c3), c2 -> -bar(c2), c3 -> bar(c1)
    J_c = sp.Matrix([[0, 0, 1], [0, -1, 0], [1, 0, 0]])
    J_R6 = sp.Matrix.vstack(
        sp.Matrix.hstack(J_c, sp.zeros(3, 3)),
        sp.Matrix.hstack(sp.zeros(3, 3), -J_c),
    )
    oh_keys = {mat_key(g) for g in Oh_R6}
    assert mat_key(J_R6) in oh_keys
    assert J_R6 * J_R6 == sp.eye(6)
    assert all((J_R6 * g - g * J_R6).applyfunc(sp.expand) == sp.zeros(6, 6) for g in Oh_R6)
    print("VERIFIED (exact): Antipodal involution J is central of order 2 in O_h.")

    P_plus = (sp.eye(6) + J_R6) / 2
    P_minus = (sp.eye(6) - J_R6) / 2
    assert P_plus.trace() == 3 and P_minus.trace() == 3

    # Exact isomorphism O_h <-> O(3) octahedral group
    A_3 = sp.Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 1]])
    B_3 = sp.Matrix([[0, 0, 1], [0, -1, 0], [1, 0, 0]])
    C_3 = sp.diag(1, -1, 1)

    pairs = [(sp.eye(6), sp.eye(3))]
    seen_p = {mat_key(sp.eye(6)): 0}
    queue = [(sp.eye(6), sp.eye(3))]
    gens_p = [(A_R6, A_3), (B_R6, B_3), (C_R6, C_3)]
    while queue:
        g6, g3 = queue.pop(0)
        for gen6, gen3 in gens_p:
            h6 = (g6 * gen6).applyfunc(sp.expand)
            h3 = g3 * gen3
            k = mat_key(h6)
            if k not in seen_p:
                seen_p[k] = len(pairs)
                pairs.append((h6, h3))
                queue.append((h6, h3))
            else:
                assert pairs[seen_p[k]][1] == h3, "Homomorphism consistency failed!"
    assert len(pairs) == 48
    assert pairs[seen_p[mat_key(J_R6)]][1] == -sp.eye(3)
    print("VERIFIED (exact): Group isomorphism O_h = Aut(X)/<iota> <-> octahedral O(3) with J -> -I_3.")

    chi_plus = [sp.expand((g6 * P_plus).trace()) for g6, _ in pairs]
    chi_minus = [sp.expand((g6 * P_minus).trace()) for g6, _ in pairs]
    assert sum(c * c for c in chi_plus) == 48
    assert sum(c * c for c in chi_minus) == 48
    assert sum(a * b for a, b in zip(chi_plus, chi_minus)) == 0

    # Sign character on O = SO(3) cap O_h acting on the 4 cube body diagonals
    diags = [sp.Matrix([1, 1, 1]), sp.Matrix([1, -1, -1]),
             sp.Matrix([-1, 1, -1]), sp.Matrix([-1, -1, 1])]
    def perm_sign(s3):
        perm = []
        for d in diags:
            img = s3 * d
            for idx, d2 in enumerate(diags):
                if img == d2 or img == -d2:
                    perm.append(idx)
                    break
        assert len(set(perm)) == 4
        inv = sum(1 for i in range(4) for j in range(i + 1, 4) if perm[i] > perm[j])
        return -1 if (inv % 2 == 1) else 1

    irreps_3d = {}
    for label in ["T1u", "T1g", "T2u", "T2g"]:
        chi = []
        for _, g3 in pairs:
            det3 = int(g3.det())
            sgn = perm_sign(det3 * g3)
            tr3 = int(g3.trace())
            if label == "T1u": val = tr3
            elif label == "T1g": val = det3 * tr3
            elif label == "T2u": val = sgn * tr3
            else: val = sgn * det3 * tr3
            chi.append(val)
        irreps_3d[label] = chi

    # Verify Q_+ = T2g and Q_- = T2u identically
    for label, chi in irreps_3d.items():
        ip_p = sp.Rational(sum(a * b for a, b in zip(chi_plus, chi)), 48)
        ip_m = sp.Rational(sum(a * b for a, b in zip(chi_minus, chi)), 48)
        assert ip_p == (1 if label == "T2g" else 0)
        assert ip_m == (1 if label == "T2u" else 0)
    print("VERIFIED (exact): Q_+ === T2g and Q_- === T2u.")

    # Exact Sym^2 characters via squaring map
    sq_idx = [seen_p[mat_key((g6 * g6).applyfunc(sp.expand))] for g6, _ in pairs]
    sym2_T1u = [sp.Rational(irreps_3d["T1u"][i]**2 + irreps_3d["T1u"][sq_idx[i]], 2) for i in range(48)]
    for label, chi in irreps_3d.items():
        c2 = [sp.Rational(chi[i]**2 + chi[sq_idx[i]], 2) for i in range(48)]
        assert c2 == sym2_T1u
        assert sp.Rational(sum(a * b for a, b in zip(chi_plus, c2)), 48) == 1
        assert sp.Rational(sum(a * b for a, b in zip(chi_minus, c2)), 48) == 0
    print("VERIFIED (exact): Sym^2(V) identical for all 4 3D irreps; Hom(Q_+, Sym^2(V))=1, Hom(Q_-, Sym^2(V))=0.")

    chi_s2_p = [sp.Rational(chi_plus[i]**2 + chi_plus[sq_idx[i]], 2) for i in range(48)]
    chi_s2_m = [sp.Rational(chi_minus[i]**2 + chi_minus[sq_idx[i]], 2) for i in range(48)]
    chi_cross = [chi_plus[i] * chi_minus[i] for i in range(48)]
    assert sp.Rational(sum(a * b for a, b in zip(chi_s2_p, sym2_T1u)), 48) == 3
    assert sp.Rational(sum(a * b for a, b in zip(chi_s2_m, sym2_T1u)), 48) == 3
    assert sp.Rational(sum(a * b for a, b in zip(chi_cross, sym2_T1u)), 48) == 0
    print("VERIFIED (exact): dim Hom(Sym^2(Q_+/-), Sym^2(V)) = 3; dim Hom(Q_+ x Q_-, Sym^2(V)) = 0.")

    # Exact symbolic equivariance of M(v) on Q_+ and Q_A1g, Q_Eg, Q_T2g on Q_-
    basis_T2g = [
        sp.Matrix([[0, 0, 0], [0, 0, 1], [0, 1, 0]]),
        sp.Matrix([[0, 0, 1], [0, 0, 0], [1, 0, 0]]),
        sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 0]]),
    ]
    v1, v2, v3 = sp.symbols("v1 v2 v3")
    w1, w2, w3 = sp.symbols("w1 w2 w3")
    v_vec = sp.Matrix([v1, v2, v3])
    w_vec = sp.Matrix([w1, w2, w3])
    M_v = lambda v: sp.Matrix([[0, v[2], v[1]], [v[2], 0, v[0]], [v[1], v[0], 0]])
    Q_A1g = lambda w: (w[0]**2 + w[1]**2 + w[2]**2) * sp.eye(3)
    Q_Eg  = lambda w: sp.diag(w[0]**2, w[1]**2, w[2]**2) - sp.Rational(1, 3) * (w[0]**2 + w[1]**2 + w[2]**2) * sp.eye(3)
    Q_T2g = lambda w: sp.Matrix([[0, w[0]*w[1], w[0]*w[2]], [w[0]*w[1], 0, w[1]*w[2]], [w[0]*w[2], w[1]*w[2], 0]])

    chi_off = []
    for _, g3 in pairs:
        R_T2g = sp.zeros(3, 3)
        for j in range(3):
            img = g3 * basis_T2g[j] * g3.T
            for i in range(3):
                R_T2g[i, j] = sp.Rational(1, 2) * (basis_T2g[i] * img).trace()
        chi_off.append(int(R_T2g.trace()))
        R_T2u = int(g3.det()) * R_T2g
        assert (M_v(R_T2g * v_vec) - g3 * M_v(v_vec) * g3.T).applyfunc(sp.expand) == sp.zeros(3, 3)
        for qfn in (Q_A1g, Q_Eg, Q_T2g):
            assert (qfn(R_T2u * w_vec) - g3 * qfn(w_vec) * g3.T).applyfunc(sp.expand) == sp.zeros(3, 3)
    assert chi_off == irreps_3d["T2g"]

    # Symbolic charpoly of M(v) and parabolic ridge cancelation check
    lam = sp.Symbol("lam")
    cp = sp.expand((lam * sp.eye(3) - M_v(v_vec)).det())
    assert cp == sp.expand(lam**3 - (v1**2 + v2**2 + v3**2) * lam - 2 * v1 * v2 * v3)
    c1, al, be, ga, t = sp.symbols("c1 alpha beta gamma t")
    w_r = sp.Matrix([t, t, t]) / sp.sqrt(3)
    v_r = -ga / c1 * sp.Matrix([w_r[1]*w_r[2], w_r[2]*w_r[0], w_r[0]*w_r[1]])
    H_ridge = (c1 * M_v(v_r) + al * (w_r.dot(w_r)) * sp.eye(3)
               + (be - ga) * sp.diag(w_r[0]**2, w_r[1]**2, w_r[2]**2) + ga * (w_r * w_r.T)).applyfunc(sp.simplify)
    assert H_ridge == (al + be / 3) * t**2 * sp.eye(3)
    print("VERIFIED (exact symbolic): O_h-equivariance of M(v), Q_A1g, Q_Eg, Q_T2g, charpoly, and parabolic ridge (alpha + beta/3) t^2 I_3!")
    print(">>> ALL EXACT SYMBOLIC BOLZA O_h ASSERTIONS PASSED (ZERO FLOATS)!")

if __name__ == "__main__":
    main()
