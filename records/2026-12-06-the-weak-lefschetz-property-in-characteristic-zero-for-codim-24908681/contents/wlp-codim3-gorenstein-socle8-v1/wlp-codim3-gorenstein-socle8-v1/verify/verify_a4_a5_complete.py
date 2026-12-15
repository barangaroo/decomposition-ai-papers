#!/usr/bin/env python3
"""
Exact SymPy / Groebner verification over Q for Type-0 (5x5 quadratic Pfaffian)
WLP elimination at a = 4 (Theorem 3, Part III) and a = 5 (Remark 3.3, independent proof).

Every check is backed by explicit Python `assert` statements; any failure exits nonzero.
Includes a built-in tamper check verifying that mutating hypotheses triggers failure.
"""
import time
import sympy as sp

t0 = time.time()

# ==============================================================================
# PART 1: EXACT VERIFICATION OF THEOREM 3, PART III (a = 4 ELIMINATION)
# ==============================================================================
print("=== PART 1: Verifying a = 4 Elimination (Theorem 3, Part III) ===")
x, y, z, u, v, w, s, t = sp.symbols('x y z u v w s t')
a0, a1, a2 = sp.symbols('a0 a1 a2')

# 1.1 Exact SL_2 third-transvectant 5x5 skew matrix M(q0) on Sym^4(W)
basis4 = [s**(4 - k) * t**k for k in range(5)]
def transvectant(f, g, r):
    res = 0
    for k in range(r + 1):
        res += ((-1)**k) * sp.binomial(r, k) * sp.diff(f, s, r - k, t, k) * sp.diff(g, s, k, t, r - k)
    return sp.expand(res)

def pf4(M):
    return sp.expand(M[0, 1]*M[2, 3] - M[0, 2]*M[1, 3] + M[0, 3]*M[1, 2])

M4 = sp.zeros(5, 5)
for i in range(5):
    for j in range(5):
        h = sp.Poly(transvectant(basis4[i], basis4[j], 3), s, t)
        h0, h1, h2 = h.coeff_monomial(s**2), h.coeff_monomial(s*t), h.coeff_monomial(t**2)
        M4[i, j] = sp.expand(2*(a0*h2 - sp.Rational(1, 2)*a1*h1 + a2*h0)) / 48

assert M4 + M4.T == sp.zeros(5, 5), "M4 not skew-symmetric"
assert M4.subs({a0: 0, a1: 1, a2: 0}).rank() == 4, "M4(st) rank != 4"
assert M4.subs({a0: 1, a1: 0, a2: 0}).rank() == 4, "M4(s^2) rank != 4"
pfs_M4 = [((-1)**skip) * pf4(M4.extract([k for k in range(5) if k != skip],
                                        [k for k in range(5) if k != skip]))
          for skip in range(5)]
q0_sq = sp.Poly(sp.expand((a0*s**2 + a1*s*t + a2*t**2)**2), s, t)
for k in range(5):
    assert sp.expand(pfs_M4[k] + 18 * q0_sq.coeff_monomial(s**(4 - k) * t**k)) == 0
print("  [OK] 1.1 M4(q0) rank == 4 on both nonzero orbits; signed 4x4 Pfaffians == -18 * q0^2")

# Helper: exact 28x15 matrix of H^0(alpha_{q^2}) : S_4 -> R_6
mon4_uvw = [u**i * v**j * w**(4 - i - j) for i in range(5) for j in range(5 - i)]
mon6_xyz = [x**i * y**j * z**(6 - i - j) for i in range(7) for j in range(7 - i)]
C4 = [1, 4, 6, 4, 1]

def alpha_q2_matrix(P_expr):
    q_st = sp.Poly(sp.expand((z**2 * P_expr).subs({u: s, v: t, w: -(x*s + y*t)/z})), s, t)
    q2_st = sp.Poly(sp.expand(q_st.as_expr()**2), s, t)
    g = [q2_st.coeff_monomial(s**(4 - k) * t**k) for k in range(5)]
    Mat = sp.zeros(28, 15)
    for j, m in enumerate(mon4_uvw):
        m_st = sp.Poly(sp.expand((z**4 * m).subs({u: s, v: t, w: -(x*s + y*t)/z})), s, t)
        f = [m_st.coeff_monomial(s**(4 - k) * t**k) for k in range(5)]
        val = sp.expand(sum(((-1)**k) * f[k] * g[4 - k] * (12 // C4[k]) for k in range(5)))
        col = sp.quo(val, z**4, z)
        if col != 0:
            p = sp.Poly(col, x, y, z)
            for i, mm in enumerate(mon6_xyz):
                Mat[i, j] = p.coeff_monomial(mm)
    return Mat

def deg_W_and_Zq2(P_expr):
    # Generic PGL_3 change keeping x*u + y*v + z*w invariant so z=0 misses all zeros of q
    M_pgl = sp.Matrix([[1, 0, 2], [0, 1, 3], [5, 7, 1]])
    MinvT = M_pgl.inv().T
    Xn = M_pgl * sp.Matrix([x, y, z])
    Un = MinvT * sp.Matrix([u, v, w])
    P_rot = sp.expand(P_expr.subs({x: Xn[0], y: Xn[1], z: Xn[2], u: Un[0], v: Un[1], w: Un[2]}, simultaneous=True))
    q_z0 = sp.Poly(sp.expand(P_rot.subs({z: 0, u: -y*s, v: x*s, w: t})), s, t)
    c_z0 = [sp.expand(q_z0.coeff_monomial(s**(2 - k) * t**k)) for k in range(3)]
    g_z0 = sp.gcd(c_z0[0], sp.gcd(c_z0[1], c_z0[2]))
    assert sp.Poly(g_z0, x, y).total_degree() == 0, f"Zero on z=0 for {P_expr}"
    q_r = sp.Poly(sp.expand(P_rot.subs({z: 1, u: s, v: t, w: -(x*s + y*t)})), s, t)
    q2_r = sp.Poly(sp.expand(q_r.as_expr()**2), s, t)
    def affine_len(gens):
        gb = sp.groebner(gens, x, y, order='grevlex')
        lms = [sp.Poly(p, x, y).LM('grevlex') for p in gb]
        mx = min(lm[0] for lm in lms if lm[1] == 0)
        my = min(lm[1] for lm in lms if lm[0] == 0)
        return sum(1 for i in range(mx) for j in range(my) if not any(i >= lm[0] and j >= lm[1] for lm in lms))
    deg_W = affine_len([sp.expand(q_r.coeff_monomial(s**(2 - k) * t**k)) for k in range(3)])
    deg_Z = affine_len([sp.expand(q2_r.coeff_monomial(s**(4 - k) * t**k)) for k in range(5)])
    return deg_W, deg_Z

# 1.2 All 6 (h, Q_0) orbits of d_h = 1
for P_dh1, exp_ker in [
    (z*(u**2 + v**2 + w**2), 0),
    (z*(u*w + v**2), 0),
    (z*u*v, 6),
    (x*u*v, 6),
    (z*w**2, 10),
    (x*w**2, 10),
]:
    ns = alpha_q2_matrix(P_dh1).nullspace()
    assert len(ns) == exp_ker, f"Unexpected ker dim {len(ns)} != {exp_ker} for {P_dh1}"
    if exp_ker == 6:
        for vec in ns:
            poly = sum(vec[j]*mon4_uvw[j] for j in range(15))
            assert sp.Poly(poly, w).degree() <= 1, "deg_w > 1 in uv ker"
    if exp_ker == 10:
        for vec in ns:
            poly = sum(vec[j]*mon4_uvw[j] for j in range(15))
            assert sp.rem(poly, w, w) == 0, "w does not divide w^2 ker"
print("  [OK] 1.2 All 6 d_h = 1 orbits verified (smooth: dim 0; uv: dim 6 & deg_w<=1; w^2: dim 10 & w|ker)")

# 1.3 All 5 surviving d_h = 0 orbits in D_q = L1 L2 L3 L4: deg(W_q) == 6 and deg(Z_{q^2}) == 18 != 15
for name, P_orb in [
    ("(1,1,1,1) Complete Quad", x*u**2 + y*v**2 + z*w**2),
    ("(2,1,1)   x^2*y*z",       y*v**2 + z*w**2),
    ("(2,2)     x^2*y^2 c=1/2", w*(v*y - u*x)),
    ("(3,1)     x^3*y",         x*w**2 + y*v**2),
    ("(4)       x^4 (0,1)",     v*(x*w + z*v)),
]:
    ns = alpha_q2_matrix(P_orb).nullspace()
    assert len(ns) == 5, f"Expected ker dim 5 for {name}, got {len(ns)}"
    dW, dZ = deg_W_and_Zq2(P_orb)
    assert dW == 6 and dZ == 18, f"Expected (6, 18) for {name}, got ({dW}, {dZ})"
print("  [OK] 1.3 All 5 surviving d_h = 0 orbits verified: ker=5, deg(W_q)=6, deg(Z_{q^2})=18 != 15")

# 1.4 Exact minors for (2,2) Subcase 5A and (4) Branch 6B
pa, pb, pc = sp.symbols('pa pb pc')
M_5A = alpha_q2_matrix(w*(v*y + (pa*x + pb*y + pc*z)*w))
M_5A_num = M_5A.subs({pa: 7, pb: 11, pc: 13})
assert M_5A_num.rank() == 12
_, pc5 = M_5A_num.rref(); _, pr5 = M_5A_num.T.rref()
det_5A = sp.factor(M_5A.extract(list(pr5), list(pc5)).det())
assert sp.expand(det_5A - (-11943936*pc**4*(pc - 1)**4*(2*pc - 1)**2*(3*pc - 2)*(3*pc - 1)*(6*pc**2 - 6*pc + 1))) == 0
for c_root in [sp.Rational(1, 3), sp.Rational(2, 3), (3 + sp.sqrt(3))/6, (3 - sp.sqrt(3))/6]:
    Mc = M_5A.subs(pc, c_root)
    Mc_n = Mc.subs({pa: 7, pb: 11})
    assert Mc_n.rank() == 11
    _, pcc = Mc_n.rref(); _, prc = Mc_n.T.rref()
    d_root = sp.simplify(Mc.extract(list(prc), list(pcc)).det())
    assert d_root != 0 and len(d_root.free_symbols) == 0
# c=0 and c=1 minors in (pa, pb)
Mc0 = M_5A.subs(pc, 0); Mc0_n = Mc0.subs({pa: 7, pb: 11}); assert Mc0_n.rank() == 12
_, pc0 = Mc0_n.rref(); _, pr0 = Mc0_n.T.rref()
assert sp.expand(Mc0.extract(list(pr0), list(pc0)).det() - 23887872*pa**4) == 0
Mc1 = M_5A.subs(pc, 1); Mc1_n = Mc1.subs({pa: 7, pb: 11}); assert Mc1_n.rank() == 12
_, pc1 = Mc1_n.rref(); _, pr1 = Mc1_n.T.rref()
assert sp.expand(Mc1.extract(list(pr1), list(pc1)).det() + 23887872*pb**4) == 0

M_6B = alpha_q2_matrix(v*(x*w + (pb*z - pa*y)*v))
M_6B_n = M_6B.subs({pa: 7, pb: 11}); assert M_6B_n.rank() == 12
_, pc6 = M_6B_n.rref(); _, pr6 = M_6B_n.T.rref()
assert sp.expand(M_6B.extract(list(pr6), list(pc6)).det() + 2579890176*pa**6*pb**8) == 0
assert alpha_q2_matrix(v*(x*w - y*v)).rank() == 12
print("  [OK] 1.4 Exact symbolic 12x12 & 11x11 minors verified for (2,2) Subcase 5A and (4) Branch 6B")

# ==============================================================================
# PART 2: EXACT VERIFICATION OF REMARK 3.3 (a = 5 INDEPENDENT PROOF)
# ==============================================================================
print("\n=== PART 2: Verifying a = 5 Independent Elimination (Remark 3.3) ===")

# 2.1 Exact 6x6 SL_2 skew matrix M(f, c) on Sym^5(W): rank in {4, 6} for ALL (f, c) != (0, 0)
f0, f1, f2, f3, f4, c_s, m_s = sp.symbols('f0 f1 f2 f3 f4 c_s m_s')
basis5 = [s**(5 - k) * t**k for k in range(6)]
M5 = sp.zeros(6, 6)
for i in range(6):
    for j in range(6):
        h = sp.Poly(transvectant(basis5[i], basis5[j], 3), s, t)
        hc = [h.coeff_monomial(s**(4 - k) * t**k) for k in range(5)]
        M3_ij = sp.expand(f0*hc[4] - f1*hc[3] + f2*hc[2] - f3*hc[1] + f4*hc[0]) / 24
        M5_ij = sp.expand(transvectant(basis5[i], basis5[j], 5)) / 1440
        M5[i, j] = M3_ij + c_s * M5_ij

assert M5 + M5.T == sp.zeros(6, 6)
pf6 = sp.expand(sum(((-1)**(j + 1)) * M5[0, j] * pf4(M5.extract([k for k in range(1, 6) if k != j],
                                                                 [k for k in range(1, 6) if k != j]))
                    for j in range(1, 6)))
I2 = sp.expand(f0*f4 - 4*f1*f3 + 3*f2**2)
I3 = sp.expand(f0*f2*f4 + 2*f1*f2*f3 - f0*f3**2 - f1**2*f4 - f2**3)
assert sp.expand(pf6 - (-20*c_s**3 + 1260*c_s*I2 + 10800*I3)) == 0

for subs_orb, exp_sol in [
    ({f0: 1, f1: 0, f2: m_s, f3: 0, f4: 1}, []),
    ({f0: 0, f1: 0, f2: 1, f3: 1, f4: 0}, []),
    ({f0: 0, f1: 0, f2: 1, f3: 0, f4: 0}, []),
    ({f0: 0, f1: 1, f2: 0, f3: 0, f4: 0}, []),
    ({f0: 1, f1: 0, f2: 0, f3: 0, f4: 0}, []),
    ({f0: 0, f1: 0, f2: 0, f3: 0, f4: 0}, [{c_s: 0}]),
]:
    Ms = M5.subs(subs_orb)
    pfs4 = [pf4(Ms.extract([k for k in range(6) if k not in (i, j)],
                           [k for k in range(6) if k not in (i, j)]))
            for i in range(6) for j in range(i + 1, 6)]
    vars_s = [c_s, m_s] if m_s in Ms.free_symbols else [c_s]
    assert sp.solve(pfs4, vars_s, dict=True) == exp_sol
print("  [OK] 2.1 Pf_6(f,c) == -20 c^3 + 1260 c I2 + 10800 I3; NO nonzero (f,c) has rank <= 2 across all 6 SL_2 orbits")

# 2.2 Exact Bezoutiant constant c_1 = 1/8 for Step 2 (alpha_1 == 0 kill)
r1, r2, r3, s1, s2, s3 = sp.symbols('r1 r2 r3 s1 s2 s3')
A1 = r1*x**2 + r2*x*y + r3*y**2
A3 = s1*x**2 + s2*x*y + s3*y**2
L13, rem13 = sp.div(sp.expand(A1.subs({x: -v, y: u})*A3 - A3.subs({x: -v, y: u})*A1), u*x + v*y, x)
assert rem13 == 0
W_xy = sp.expand(A1.diff(x)*A3.diff(y) - A1.diff(y)*A3.diff(x))
W_uv = sp.expand(W_xy.subs({x: -v, y: u}))
p_L2, p_W, p_A1, p_A3 = [sp.Poly(e, x, y) for e in (sp.expand(L13**2), W_xy, A1, A3)]
mons2 = [x**2, x*y, y**2]
M_L = sp.Matrix([[p_A1.coeff_monomial(m), p_A3.coeff_monomial(m), p_L2.coeff_monomial(m)] for m in mons2])
M_W = sp.Matrix([[p_A1.coeff_monomial(m), p_A3.coeff_monomial(m), p_W.coeff_monomial(m)] for m in mons2])
assert sp.simplify(M_L.det() / (W_uv * M_W.det())) == sp.Rational(1, 8)
print("  [OK] 2.2 Exact Bezoutiant identity verified: L13^2 == (1/8) * W(a1,a3)(-v,u) * W(a1,a3)(x,y) mod (a1, a3)")

# 2.3 Exact Wronskian quadratic identity + L'Hopital ratio +4
J = sp.Matrix([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]])
import random
rng = random.Random(42)
def rbin(d): return sum(rng.randint(-4, 4) * u**i * v**(d - i) for i in range(d + 1))
al_p, be_p = rbin(3), rbin(1)
a_p = sp.Matrix([rbin(2) for _ in range(4)])
B0_p = sp.Matrix([[0, rbin(2), rbin(2), rbin(2)],
                  [0, 0, rbin(2), rbin(2)],
                  [0, 0, 0, rbin(2)],
                  [0, 0, 0, 0]])
B0_p = B0_p - B0_p.T
b_p = B0_p * J * a_p
assert sp.expand((a_p.T * J * b_p)[0, 0]) == 0
def brak(U, V):
    return sp.expand((U.diff(u).T * J * V.diff(v) - U.diff(v).T * J * V.diff(u))[0, 0])
Saa = brak(a_p, a_p)
Sbb = brak(b_p, b_p)
psi_ab = sp.quo(sp.expand((a_p.diff(v).T * J * b_p)[0, 0]), u, u)
assert sp.expand(brak(a_p, b_p) + 6 * psi_ab) == 0
w_p = al_p * a_p - be_p * b_p
assert sp.expand(brak(w_p, w_p) - (sp.Rational(5, 2)*Saa*al_p**2 + 20*psi_ab*al_p*be_p + sp.Rational(5, 4)*Sbb*be_p**2)) == 0
k1_z2 = sp.quo(sp.expand((a_p.diff(v).T * J * a_p)[0, 0]), u, u)
k2_z2 = sp.quo(sp.expand((-a_p.diff(v).T * J * b_p)[0, 0]), u, u)
assert sp.simplify(k1_z2 / Saa) == sp.Rational(-1, 4)
assert sp.simplify(k2_z2 / psi_ab) == -1
print("  [OK] 2.3 Wronskian quadratic identity & L'Hopital ratio (+4) verified exactly")

# 2.4 Exhaustive B_1(x,y) * J_4^{-1} * (x^2, -xy, y^2, 0)^T == 0
p12, q12, p13, q13, p14, q14, p23, q23, p24, q24, p34, q34 = sp.symbols(
    'p12 q12 p13 q13 p14 q14 p23 q23 p24 q24 p34 q34'
)
B1_gen = sp.Matrix([
    [0, p12*x + q12*y, p13*x + q13*y, p14*x + q14*y],
    [-(p12*x + q12*y), 0, p23*x + q23*y, p24*x + q24*y],
    [-(p13*x + q13*y), -(p23*x + q23*y), 0, p34*x + q34*y],
    [-(p14*x + q14*y), -(p24*x + q24*y), -(p34*x + q34*y), 0]
])
a0_can = sp.Matrix([x**2, -x*y, y**2, 0])
eqs_B1 = []
for row in range(4):
    eqs_B1.extend(sp.Poly(sp.expand((B1_gen * J * a0_can)[row]), x, y).coeffs())
sol_B1 = sp.solve(eqs_B1, [p12, q12, p13, q13, p14, q14, p23, q23, p24, q24, p34, q34])
assert sol_B1 == {p12: 0, q12: 0, p14: 0, q14: 0, p23: 0, p24: 0, q24: 0, q34: 0, p13: -q23, q13: p34}
print("  [OK] 2.4 B1 * J4^{-1} * a0 == 0 uniquely yields 2-parameter B1(al, be)")

# 2.5 Exact ODE det[a, a', b, b'] == P*b4' - P'*b4 + 2*t^2*b4^2 & exact cofactors f_i = P_i*Qz + R_i*Q2 over Q[14 params]
c_all = sp.symbols('c0:18')
def qt(k): return c_all[3*k] + c_all[3*k + 1]*t + c_all[3*k + 2]*t**2
B0_t = sp.Matrix([
    [0, qt(0), qt(1), qt(2)],
    [-qt(0), 0, qt(3), qt(4)],
    [-qt(1), -qt(3), 0, qt(5)],
    [-qt(2), -qt(4), -qt(5), 0]
])
a_t = sp.Matrix([1, t, t**2, 0])
b_t = B0_t * J * a_t
detV = sp.expand(sp.Matrix.hstack(a_t, a_t.diff(t), b_t, b_t.diff(t)).det())
P_t = sp.expand(b_t[2] - 2*t*b_t[1] + t**2*b_t[0])
b4_t = sp.expand(b_t[3])
assert sp.expand(detV - (P_t*b4_t.diff(t) - P_t.diff(t)*b4_t + 2*t**2*b4_t**2)) == 0

# Solve Branch II: P_t == (2/3 t^3 + C0) * b4_t
C0, al, be = sp.symbols('C0 al be')
c0, c1, c2, c3, c4, c5, c6, c11, c12, c13, c14 = sp.symbols('c0 c1 c2 c3 c4 c5 c6 c11 c12 c13 c14')
cmap = {
    0: c0, 1: c1, 2: c2, 3: c3, 4: c4, 5: c5,
    6: c6, 7: 4*c14, 8: sp.Integer(0),
    9: C0*c12, 10: c3 + C0*(c13 - c6), 11: c11,
    12: c12, 13: c13, 14: c14,
    15: c0 + c11 - c4 + 3*C0*c14,
    16: c1 - c5 + sp.Rational(4, 3)*c12,
    17: c2 + sp.Rational(1, 3)*(4*c13 - c6),
}
assert sp.expand((P_t - (sp.Rational(2, 3)*t**3 + C0)*b4_t).subs({c_all[k]: cmap[k] for k in range(18)})) == 0

def qxy(k): return cmap[3*k]*x**2 - cmap[3*k + 1]*x*y + cmap[3*k + 2]*y**2
A_mat = sp.zeros(5, 5)
A_mat[0, 1] = z**2 + qxy(0);               A_mat[1, 0] = -A_mat[0, 1]
A_mat[0, 2] = z*(al*x + be*y) + qxy(1);    A_mat[2, 0] = -A_mat[0, 2]
A_mat[0, 3] = qxy(2);                      A_mat[3, 0] = -A_mat[0, 3]
A_mat[1, 2] = -z*al*y + qxy(3);            A_mat[2, 1] = -A_mat[1, 2]
A_mat[1, 3] = qxy(4);                      A_mat[3, 1] = -A_mat[1, 3]
A_mat[2, 3] = z**2 + z*be*x + qxy(5);      A_mat[3, 2] = -A_mat[2, 3]
for i in range(4):
    A_mat[i, 4] = a0_can[i]; A_mat[4, i] = -a0_can[i]

fs = [((-1)**skip) * pf4(A_mat.extract([k for k in range(5) if k != skip],
                                       [k for k in range(5) if k != skip]))
      for skip in range(5)]

Q2 = sp.expand(c12*x**2 + (c6 - c13)*x*y - 3*c14*y**2)
Qz = sp.expand(z**2 + be*x*z + (3*C0*c14 + c0 + c11 - c4)*x**2 + (c5 - c1)*x*y + c2*y**2)

cofactors = [
    (-x*y, sp.Rational(1, 3)*y**2),
    (-x**2, sp.Rational(4, 3)*x*y),
    (sp.Integer(0), x**2),
    (-y**2, -C0*x**2),
    (z**2 + c0*x**2 - (c1 + sp.Rational(4, 3)*c12)*x*y + (c2 + sp.Rational(1, 3)*(4*c13 - c6))*y**2,
     -al*x*z + sp.Rational(1, 3)*be*y*z - (c3 - C0*c6)*x**2 + sp.Rational(1, 3)*(4*c11 - c4)*x*y + sp.Rational(1, 3)*c5*y**2),
]
for i, (Pi, Ri) in enumerate(cofactors):
    assert sp.expand(fs[i] - (Pi * Qz + Ri * Q2)) == 0, f"Cofactor identity failed for f_{i+1}"
print("  [OK] 2.5 Exact ODE & all 5 denominator-free polynomial cofactors f_i = P_i*Qz + R_i*Q2 verified over Q[14 params]!")

# ==============================================================================
# PART 3: TAMPER TESTS (Verify that mutating key conditions FAILS assertions!)
# ==============================================================================
print("\n=== PART 3: Built-in Tamper Checks ===")
# Tamper 1: Perturb c8 from 0 to 1 in Branch II => f_3 no longer in (Qz, Q2)
A_tamper = A_mat.copy()
A_tamper[0, 3] = A_tamper[0, 3] + y**2
A_tamper[3, 0] = -A_tamper[0, 3]
f3_tamper = pf4(A_tamper.extract([0, 1, 3, 4], [0, 1, 3, 4]))
assert sp.expand(f3_tamper - x**2 * Q2) != 0, "Tamper 1 failed to break identity!"

# Tamper 2: Perturb a=4 complete quad to 5-pt generic ratio (2*P1 + P2) => deg(Z_{q^2}) == 15, ker == 2 != 5
P_5pt = 2*(y - x)*u*v + (-u*w*x + u*w*z - v*w*y + v*w*z)
ns_5pt = alpha_q2_matrix(P_5pt).nullspace()
assert len(ns_5pt) == 2 != 5, "Tamper 2 expected ker=2"
dW5, dZ5 = deg_W_and_Zq2(P_5pt)
assert dW5 == 5 and dZ5 == 15, f"Tamper 2 expected (5, 15), got ({dW5}, {dZ5})"
print("  [OK] 3.1 Both tamper tests behave as expected (c8=1 breaks f3=x^2*Q2; 5-pt a=4 has deg=15, ker=2!=5)")

print(f"\nALL ASSERTIONS PASSED ({time.time() - t0:.2f}s)!")
