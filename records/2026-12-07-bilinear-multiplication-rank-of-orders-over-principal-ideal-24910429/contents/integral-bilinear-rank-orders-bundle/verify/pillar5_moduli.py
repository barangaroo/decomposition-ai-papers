"""Pillar 5 Verification — Theorem 5 (Moduli Space M_{2n-1}(K) & Ideal Factorization Rigidity):
1. Constructive degree-3 moduli extraction on 5 cubic orders (verifying exact 5-arc property,
   extraction of (x_1..x_5) in P^1(Q) and algebra units u, v in K^x, and exact Lagrange
   reconstruction of all 5 output vectors):
   - Pure cubics y^3 - 3, y^3 - 12, y^3 - 20
   - Symmetric hyperbola suborder Z + 2*O_K of y^3 - y + 3 (disc = -239)
   - Non-monogenic maximal order O_K of disc = -1759 (Delone-Faddeev form (2, -5, -1, -2)),
     including direct pullback verification to the original basis!
2. Constructive degree-n (n = 4, 5) moduli extraction via diagonal-plus-rank-1 slices,
   collinearity/Sherman-Morrison poles, and e_i = (v_{1,i}/(t - d_i)) * w on Q(zeta_8), Q_16, Q_32.
3. Explicit tamper / mutation tests confirming corrupted decompositions fail moduli extraction.

Zero floating-point arithmetic anywhere.
"""
from itertools import combinations, product
import time
import sympy as sp

from pillar4_min_order_rank import build_theorem1_concrete_int


# ==============================================================================
# 1. Degree-3 Constructive Moduli Extraction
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


def mul_poly3(p1, p2, P_coeffs):
    B, C, D = P_coeffs
    raw = [sp.Integer(0)] * 5
    for i in range(3):
        for j in range(3):
            raw[i + j] += p1[i] * p2[j]
    c4 = raw[4]
    raw[3] -= B * c4
    raw[2] -= C * c4
    raw[1] -= D * c4
    c3 = raw[3]
    raw[2] -= B * c3
    raw[1] -= C * c3
    raw[0] -= D * c3
    return [sp.simplify(raw[0]), sp.simplify(raw[1]), sp.simplify(raw[2])]


def inv_poly3(p, P_coeffs):
    y = sp.Symbol('y')
    B, C, D = P_coeffs
    P = sp.Poly(y ** 3 + B * y ** 2 + C * y + D, y, domain='QQ')
    poly_p = sp.Poly(p[0] + p[1] * y + p[2] * y ** 2, y, domain='QQ')
    inv_p = sp.invert(poly_p, P)
    return [sp.Rational(inv_p.nth(0)), sp.Rational(inv_p.nth(1)), sp.Rational(inv_p.nth(2))]


def extract_moduli_deg3(A, B, C, P_coeffs):
    A = [[sp.Rational(x) for x in row] for row in A]
    B = [[sp.Rational(x) for x in row] for row in B]
    C = [[sp.Rational(x) for x in row] for row in C]

    for M in (A, B, C):
        for i, j, k in combinations(range(5), 3):
            assert sp.Matrix([M[i], M[j], M[k]]).det() != 0

    a_ker = sp.Matrix([A[3], A[4]]).nullspace()[0]
    ap_ker = sp.Matrix([A[2], A[4]]).nullspace()[0]
    a_elem = [a_ker[0], a_ker[1], a_ker[2]]
    ap_elem = [ap_ker[0], ap_ker[1], ap_ker[2]]

    lam = sp.Matrix([B[0], B[1], B[2]]).T.LUsolve(sp.Matrix(B[3]))
    B_scaled = [[lam[r] * x for x in B[r]] for r in range(3)]
    E_mat = sp.Matrix(B_scaled).inv()
    e1 = [E_mat[i, 0] for i in range(3)]
    e2 = [E_mat[i, 1] for i in range(3)]
    e3 = [E_mat[i, 2] for i in range(3)]

    z = mul_poly3(ap_elem, inv_poly3(a_elem, P_coeffs), P_coeffs)
    lhs1 = mul_poly3(z, [e1[i] - e3[i] for i in range(3)], P_coeffs)
    lhs2 = mul_poly3(z, [e2[i] - e3[i] for i in range(3)], P_coeffs)
    i1 = next(i for i in range(3) if e1[i] != 0)
    i2 = next(i for i in range(3) if e2[i] != 0)
    mu1, mu2 = lhs1[i1] / e1[i1], lhs2[i2] / e2[i2]
    assert all(lhs1[i] == mu1 * e1[i] for i in range(3))
    assert all(lhs2[i] == mu2 * e2[i] for i in range(3))

    t = inv_poly3(z, P_coeffs)
    Bp, Cp, Dp = P_coeffs
    if t[2] == 0:
        p_m, q_m, r_m, s_m = t[1], t[0], sp.Integer(0), sp.Integer(1)
    else:
        d_fl = Bp - t[1] / t[2]
        prod_yt = mul_poly3([d_fl, sp.Integer(1), sp.Integer(0)], t, P_coeffs)
        assert prod_yt[2] == 0
        p_m, q_m, r_m, s_m = prod_yt[1], prod_yt[0], sp.Integer(1), d_fl
    assert mul_poly3([q_m, p_m, 0], inv_poly3([s_m, r_m, 0], P_coeffs), P_coeffs) == t

    def t_to_y(t_pt):
        tn, td = t_pt
        yn, yd = s_m * tn - q_m * td, -r_m * tn + p_m * td
        if yd == 0:
            return (sp.Integer(1), sp.Integer(0))
        val = sp.Rational(yn, yd)
        return (sp.Integer(val.p), sp.Integer(val.q))

    y_pts = [t_to_y((1, mu1)), t_to_y((1, mu2)), t_to_y((1, 0)), t_to_y((0, 1))]
    v0, v1, v2 = sp.symbols('v0 v1 v2')
    s_syms = sp.symbols('s0 s1 s2 s3')
    basis = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    eqs_v = []
    for r in range(4):
        yn, yd = y_pts[r]
        for j in range(3):
            vb = mul_poly3([v0, v1, v2], basis[j], P_coeffs)
            eqs_v.append(vb[0] * yd ** 2 + vb[1] * yn * yd + vb[2] * yn ** 2 - s_syms[r] * B[r][j])
    sol_v = sp.solve([e.subs(s_syms[0], 1) for e in eqs_v], [v0, v1, v2, s_syms[1], s_syms[2], s_syms[3]])
    assert sol_v
    v_sol = [sp.Rational(sol_v[v0]), sp.Rational(sol_v[v1]), sp.Rational(sol_v[v2])]

    vinv = inv_poly3(v_sol, P_coeffs)
    ev4 = [sum(B[4][i] * mul_poly3(vinv, basis[j], P_coeffs)[i] for i in range(3)) for j in range(3)]
    assert ev4[0] * ev4[2] == ev4[1] ** 2
    if ev4[0] == 0:
        y4 = (sp.Integer(1), sp.Integer(0))
    else:
        val4 = sp.Rational(ev4[1], ev4[0])
        y4 = (sp.Integer(val4.p), sp.Integer(val4.q))
    y_pts.append(y4)

    u0, u1, u2 = sp.symbols('u0 u1 u2')
    t_syms = sp.symbols('t0 t1 t2 t3 t4')
    eqs_u = []
    for r in range(5):
        yn, yd = y_pts[r]
        for j in range(3):
            ua = mul_poly3([u0, u1, u2], basis[j], P_coeffs)
            eqs_u.append(ua[0] * yd ** 2 + ua[1] * yn * yd + ua[2] * yn ** 2 - t_syms[r] * A[r][j])
    sol_u = sp.solve([e.subs(t_syms[0], 1) for e in eqs_u], [u0, u1, u2, t_syms[1], t_syms[2], t_syms[3], t_syms[4]])
    assert sol_u
    u_sol = [sp.Rational(sol_u[u0]), sp.Rational(sol_u[u1]), sp.Rational(sol_u[u2])]

    y = sp.Symbol('y')
    P = y ** 3 + Bp * y ** 2 + Cp * y + Dp
    uv_inv = inv_poly3(mul_poly3(u_sol, v_sol, P_coeffs), P_coeffs)
    for r in range(5):
        sr, tr = y_pts[r]
        Nr, Dr = sp.Integer(1), sp.Integer(1)
        for j in range(5):
            if j == r:
                continue
            sj, tj = y_pts[j]
            Nr *= (tj * y - sj)
            Dr *= (tj * sr - sj * tr)
        Nr_mod = sp.Poly(sp.rem(Nr / Dr, P, y), y)
        c0_r = [sp.Rational(Nr_mod.nth(0)), sp.Rational(Nr_mod.nth(1)), sp.Rational(Nr_mod.nth(2))]
        c_rec = mul_poly3(uv_inv, c0_r, P_coeffs)
        idx = next(i for i in range(3) if c_rec[i] != 0)
        ratio = C[r][idx] / c_rec[idx]
        assert all(C[r][i] == ratio * c_rec[i] for i in range(3))

    return y_pts, u_sol, v_sol


def verify_five_cubic_orders():
    # 1-3: Pure cubics y^3 - 3, y^3 - 20, y^3 - 12
    extract_moduli_deg3(
        [[0, -1, 1], [0, -1, -1], [1, 0, 0], [-1, 0, 1], [1, -3, 0]],
        [[0, 1, 0], [-1, -2, -3], [1, 1, 1], [1, 1, 0], [0, 1, 1]],
        [[3, -1, -1], [0, 1, 0], [1, -1, 1], [0, -1, 1], [-1, 1, 0]], (0, 0, -3))
    extract_moduli_deg3(
        [[1, 4, 10], [1, 1, 0], [1, 3, -5], [0, 1, 0], [0, 1, 1]],
        [[0, 0, 1], [0, 1, -2], [1, -4, 2], [1, -1, -6], [1, 0, -10]],
        [[6, 2, 1], [4, 1, 0], [1, 0, 0], [-8, 1, -1], [5, 0, 1]], (0, 0, -20))
    extract_moduli_deg3(
        [[0, 1, -3], [0, 1, -2], [1, -11, 19], [1, -5, 6], [1, 2, -10]],
        [[1, 2, 3], [1, 3, 14], [0, 0, 1], [0, 1, -6], [1, 0, -2]],
        [[-6, -2, -1], [4, 3, 1], [2, 6, 1], [0, 1, 0], [1, 0, 0]], (0, 0, -12))

    # 4: Symmetric hyperbola suborder Z + 2*O_K for y^3 - y + 3 (disc = -239)
    M_h = sp.Matrix([[1, 0, 2], [0, 2, 0], [0, 0, -2]])
    M_h_inv = M_h.inv()
    A_h = [[0, 1, 0], [0, 0, 1], [1, 2, 6], [1, 3, 4], [1, 4, 3]]
    C_h = [[30, -9, -4], [54, -12, -11], [-7, 1, 1], [18, -3, -2], [-10, 2, 1]]
    extract_moduli_deg3(
        [list(sp.Matrix([r]) * M_h_inv) for r in A_h],
        [list(sp.Matrix([r]) * M_h_inv) for r in A_h],
        [list(M_h * sp.Matrix(c)) for c in C_h], (0, -1, 3))

    # 5: Non-monogenic maximal order O_K of disc = -1759, f = (2, -5, -1, -2) -> T -> (2, 1, -5, -6) -> DF-A
    a, b, c, d = sp.Integer(2), sp.Integer(1), sp.Integer(-5), sp.Integer(-6)
    u, w = sp.Integer(-2), sp.Integer(-1)
    dfa_int = [
        ([0, 1, int(u)], [1, int(a * (u - 1)), int((a * w * (u - 1) ** 2 - b * w * (u - 1) + c * w - d) / (u - w - 1))],
         [int((c * (u - 1) - d) / (u - 1)), int(1 - u), 1]),
        ([0, 1, int(u - 1)], [1, int(a * u), int((a * w * u ** 2 - b * w * u + c * w - d) / (u - w))],
         [int(-(c * u - d) / u), int(u), -1]),
        ([1, int((a * u ** 2 * w - 2 * a * u * w ** 2 - a * u * w + a * w ** 2 + b * w ** 2 - c * w + d) / ((u - w) * (u - w - 1))),
          int(-(a * u ** 2 * w ** 2 - a * u * w ** 2 - b * u ** 2 * w + b * u * w + c * u ** 2 - c * u - 2 * d * u + d * w + d) / ((u - w) * (u - w - 1)))],
         [0, 0, -1], [int(-(c * w - d) / w), int(w), -1]),
        ([1, int(b + a * (1 - 2 * u)), int(-a * u * (u - 1))], [0, 1, int(w)], [0, 1, 0]),
        ([1, int(d / (u * (u - 1))), int(-(c * u * (u - 1) - d * (2 * u - 1)) / (u * (u - 1)))],
         [1, 0, int(-(c * w - d) / w)], [1, 0, 0]),
    ]
    T_g = df_tensor(2, 1, -5, -6)
    for i, j, k in product(range(3), repeat=3):
        assert sum(al[i] * be[j] * co[k] for al, be, co in dfa_int) == T_g[i][j][k]
    M_T = sp.Matrix([[1, 2, 3], [0, 1, 1], [0, 0, 1]])
    M_T_inv = M_T.inv()
    pulled = [([int(v) for v in (sp.Matrix([al]) * M_T_inv)],
               [int(v) for v in (sp.Matrix([be]) * M_T_inv)],
               [int(v) for v in (M_T * sp.Matrix(co))]) for al, be, co in dfa_int]
    T_f = df_tensor(2, -5, -1, -2)
    for i, j, k in product(range(3), repeat=3):
        assert sum(al[i] * be[j] * co[k] for al, be, co in pulled) == T_f[i][j][k]
    M_ord = sp.Matrix([[1, 0, 5], [0, 1, sp.Rational(1, 2)], [0, 0, sp.Rational(-1, 2)]])
    M_inv = M_ord.inv()
    pts_nm, u_nm, v_nm = extract_moduli_deg3(
        [list(sp.Matrix([al]) * M_inv) for al, _, _ in dfa_int],
        [list(sp.Matrix([be]) * M_inv) for _, be, _ in dfa_int],
        [list(M_ord * sp.Matrix(co)) for _, _, co in dfa_int], (-1, -10, 24))
    print(f"  [OK] 5.1 Degree-3 moduli extraction verified on 5 cubic orders (y^3-3, y^3-12, y^3-20, Z+2*O_K, non-monogenic disc=-1759: pts={pts_nm}).")


# ==============================================================================
# 2. Degree-n (n = 4, 5) Moduli Extraction & Tamper Tests
# ==============================================================================

def verify_higher_deg_moduli():
    for P_int, label in [([1, 0, 0, 0, 1], "Q(zeta_8) x^4+1"),
                         ([1, 1, 0, 0, 1], "Q_16 x^4+x+1"),
                         ([1, 0, 1, 0, 0, 1], "Q_32 x^5+x^2+1")]:
        n = len(P_int) - 1
        R = 2 * n - 1
        A_O, B_O, C_O, T_O, _ = build_theorem1_concrete_int(P_int, m_val=1)
        A, B, C = sp.Matrix(A_O), sp.Matrix(B_O), sp.Matrix(C_O)
        for sub in combinations(range(R), n):
            assert A.extract(list(sub), list(range(n))).det() != 0
        x0 = A.extract(list(range(n - 1)), list(range(n))).nullspace()[0]

        def L_mat(vec):
            M = sp.zeros(n, n)
            for j in range(n):
                for k in range(n):
                    M[k, j] = sum(vec[i] * T_O[i][j][k] for i in range(n))
            return M

        Lx0_inv = L_mat(x0).inv()
        E = sp.Matrix.hstack(*[(A.row(r) * x0)[0] * sp.Matrix(C.row(r)).T for r in range(n - 1, R)])
        E_inv = E.inv()
        def M_in_E(vec):
            return E_inv * L_mat(vec) * Lx0_inv * E
        assert M_in_E(x0) == sp.eye(n)

        M_list = []
        for idx_r in range(n - 1):
            ns = A.extract([s for s in range(n - 1) if s != idx_r], list(range(n))).nullspace()
            xr = ns[0] if sp.Matrix.hstack(x0, ns[0]).rank() == 2 else ns[1]
            Mr = M_in_E(xr)
            u_r = (A.row(idx_r) * xr)[0] * (E_inv * sp.Matrix(C.row(idx_r)).T)
            v_r = (B.row(idx_r) * Lx0_inv * E).T
            D_r = Mr - u_r * v_r.T
            for i in range(n):
                assert u_r[i] != 0 and v_r[i] != 0
                for j in range(n):
                    if i != j:
                        assert D_r[i, j] == 0
            ds = [D_r[i, i] for i in range(n)]
            assert len(set(ds)) == n
            M_list.append((Mr, ds, u_r, v_r))

        M1, d1, u1, v1 = M_list[0]
        poles = []
        for r in range(1, n - 1):
            Mr, _, _, vr = M_list[r]
            invs = [v1[i] / vr[i] for i in range(n)]
            gamma = (invs[1] - invs[0]) / (d1[1] - d1[0])
            delta = invs[0] - gamma * d1[0]
            assert gamma != 0
            for i in range(n):
                assert sp.simplify(invs[i] - (gamma * d1[i] + delta)) == 0
            a_r = -delta / gamma
            assert a_r not in d1
            poles.append(a_r)
            Minv = (M1 - a_r * sp.eye(n)).inv()
            lam = Mr[0, 1] / Minv[0, 1]
            diff = Mr - lam * Minv
            assert diff == diff[0, 0] * sp.eye(n)
        assert len(set(poles)) == n - 2
        w_in_E = sp.Matrix(u1)
        for i in range(n):
            assert (M1 - d1[i] * sp.eye(n)) * sp.eye(n).col(i) == v1[i] * w_in_E
        print(f"  [OK] 5.2 Degree-{n} moduli extraction on {label}: {n} finite d_i + {n - 2} finite poles + oo = {R} distinct points in P^1(Q).")


def verify_tamper_tests():
    # Corrupt C[0][0] in y^3 - 3 decomposition -> must fail Lagrange reconstruction
    caught = 0
    try:
        extract_moduli_deg3(
            [[0, -1, 1], [0, -1, -1], [1, 0, 0], [-1, 0, 1], [1, -3, 0]],
            [[0, 1, 0], [-1, -2, -3], [1, 1, 1], [1, 1, 0], [0, 1, 1]],
            [[4, -1, -1], [0, 1, 0], [1, -1, 1], [0, -1, 1], [-1, 1, 0]], (0, 0, -3))
    except AssertionError:
        caught += 1
    # Corrupt B[4][0] -> must fail 5th-point conic / reconstruction check
    try:
        extract_moduli_deg3(
            [[0, -1, 1], [0, -1, -1], [1, 0, 0], [-1, 0, 1], [1, -3, 0]],
            [[0, 1, 0], [-1, -2, -3], [1, 1, 1], [1, 1, 0], [1, 1, 1]],
            [[3, -1, -1], [0, 1, 0], [1, -1, 1], [0, -1, 1], [-1, 1, 0]], (0, 0, -3))
    except AssertionError:
        caught += 1
    assert caught == 2
    print("  [OK] 5.3 Tamper / mutation tests: 2/2 corrupted moduli inputs rejected.")


def main():
    t0 = time.time()
    print("=== Pillar 5: Moduli Characterization M_{2n-1}(K) & Ideal Factorization Rigidity ===")
    verify_five_cubic_orders()
    verify_higher_deg_moduli()
    verify_tamper_tests()
    print(f"=== Pillar 5 COMPLETE in {time.time() - t0:.2f}s ===\n")


if __name__ == "__main__":
    main()
