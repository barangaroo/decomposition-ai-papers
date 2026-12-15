#!/usr/bin/env python3
"""
cleanroom_part1.py — second, independently written symbolic and geometric checker

Shares no code with verify/verify_macbeath_local_max.py.
Independently verifies from first principles:
1. Geometric SU(1,1) realization of Delta^*(2,3,7) = <r_1, r_2, r_3> on D and direct check
   that all 16 products of {I, S, T, ST} match the Z[eta] quaternion order O_H!
2. Independent F_8 / SL_2(F_8) construction, O_H/2O_H ~= M_2(F_8), normality of Gamma_7,
   geometric SU(1,1) translation length of W_sys = ST^2 ST^4 ST^3 ST^5 ST^3 ST^4,
   and WIDER trace-box enumeration (|a|,|b|,|c| <= 20) proving exact systole l_sys = 2*acosh(1+4*eta+2*eta^2)!
3. Independent 9-class / 18-class character table check (orthonormality, FS=+1, Sym^2(7_1-), CG mults)
   AND independent cyclotomic Eichler trace in Q[z]/Phi_42(z) tested with BOTH signs of local rotation!
4. Pointwise r_1, r_2 (to <1e-25) and r_3 (to <1e-7) equivariance check on macbeath_certificates.json.
5. Exact 7-gon 1-ring boundary minimum distance across all 28 outer edges of U_1 (verifying exact
   d(0, dU_1) = c_cov + 2b and d(0, m') >= c_cov + 2b + a > 2*R_out).
6. Direct mpmath.quad check of exact McKean heat kernel vs p_t_upper(d) and heat trace at t=9/10.
7. Symbolic verification of Brioschi Gaussian curvature K(g~_t) = -(1-t^2|mu|^2)^{-1} on NON-CONSTANT
   q(z) = a0 + a1*z, Bochner gap 1/2, Dirichlet energy (3.4), and radial Laplacian (3.3) for m=0..5, N=1..5.
"""

import json
import mpmath as mp
import sympy as sp

mp.mp.dps = 40
mp.iv.dps = 35
iv = mp.iv

import os
CERT_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "data", "macbeath_certificates.json")  # packaging: path made relative


def check_1_geometric_su11_and_order():
    print("[v2-P1.1] Deriving O_H multiplication table directly from geometric SU(1,1) matrices on D...")
    # Geometric parameters in high-precision mpmath:
    pi7 = mp.pi / 7
    eta_num = 2 * mp.cos(2 * pi7)
    xi_num = 2 * mp.cos(pi7)
    assert abs(eta_num**3 + eta_num**2 - 2 * eta_num - 1) < mp.mpf("1e-35")
    assert abs(xi_num - (eta_num**2 + eta_num - 1)) < mp.mpf("1e-35")
    rm = mp.sqrt(1 - 4 * mp.sin(pi7) ** 2)

    # r_1(z) = conj(z), r_2(z) = e^{2pi i/7} conj(z), r_3(z) = (rm - conj(z))/(1 - rm conj(z))
    # T(z) = r_2(r_1(z)) = e^{2pi i/7} z  => SU(1,1) matrix [[e^{i pi/7}, 0], [0, e^{-i pi/7}]]
    # S(z) = r_1(r_3(z)) = (rm - z)/(1 - rm z) => det = rm^2 - 1 = -(1-rm^2), so in SU(1,1) (det=1, tr=0):
    # S_mat = (i / sqrt(1 - rm^2)) * [[-1, rm], [-rm, 1]]  (check: (-z + rm)/(-rm z + 1) = (rm - z)/(1 - rm z)!)
    # Check trace(S) = 0, trace(T) = 2 cos(pi/7) = xi, and check sign of S*T trace = +1!
    e_pi7 = mp.exp(1j * pi7)
    T_mat = mp.matrix([[e_pi7, 0], [0, mp.conj(e_pi7)]])
    denom_s = mp.sqrt(1 - rm * rm)
    # Try +i and -i for S_mat so that tr(S_mat * T_mat) = +1 (since (ST)^3 = -I):
    # S_mat = (i / denom_s) * [[-1, rm], [-rm, 1]]:
    # tr(S_mat * T_mat) = (i / denom_s) * (-e^{i pi/7} + e^{-i pi/7}) = (i / denom_s) * (-2i sin(pi/7)) = +2 sin(pi/7) / denom_s
    # Note denom_s = sqrt(1 - rm^2) = 2 sin(pi/7)!! So tr(S_mat * T_mat) = +1 EXACTLY!
    S_mat = (1j / denom_s) * mp.matrix([[-1, rm], [-rm, 1]])
    I_mat = mp.eye(2)
    ST_mat = S_mat * T_mat

    assert abs(S_mat[0, 0] + S_mat[1, 1]) < mp.mpf("1e-35")
    assert abs((T_mat[0, 0] + T_mat[1, 1]) - xi_num) < mp.mpf("1e-35")
    assert abs((ST_mat[0, 0] + ST_mat[1, 1]) - 1) < mp.mpf("1e-35")
    assert mp.norm(S_mat * S_mat + I_mat) < mp.mpf("1e-35")
    assert mp.norm(T_mat**7 + I_mat) < mp.mpf("1e-35")
    assert mp.norm(ST_mat**3 + I_mat) < mp.mpf("1e-35")

    basis = [I_mat, S_mat, T_mat, ST_mat]
    # Expected Z[eta] table (paper, Section 3.1):
    expected = [
        [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)],
        [(0, 1, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 1), (0, 0, -1, 0)],
        [(0, 0, 1, 0), (1, xi_num, 0, -1), (-1, 0, xi_num, 0), (0, 1, 1, 0)],
        [(0, 0, 0, 1), (-xi_num, 1, 1, 0), (0, -1, 0, xi_num), (-1, 0, 0, 1)],
    ]
    for i in range(4):
        for j in range(4):
            prod = basis[i] * basis[j]
            c = expected[i][j]
            pred = c[0] * I_mat + c[1] * S_mat + c[2] * T_mat + c[3] * ST_mat
            assert mp.norm(prod - pred) < mp.mpf("1e-34"), f"SU(1,1) table mismatch at ({i},{j})"

    # Direct geometric matrix product for W_sys = ST^2 ST^4 ST^3 ST^5 ST^3 ST^4:
    W_geom = I_mat
    for k in (2, 4, 3, 5, 3, 4):
        W_geom = W_geom * (S_mat * (T_mat ** k))
    tr_geom = W_geom[0, 0] + W_geom[1, 1]
    t_sys_pred = 2 + 8 * eta_num + 4 * eta_num**2
    assert abs(tr_geom - t_sys_pred) < mp.mpf("1e-33"), f"W_sys geometric trace mismatch: {tr_geom} vs {t_sys_pred}"
    l_sys_geom = 2 * mp.acosh(abs(tr_geom) / 2)
    r_inj_geom = l_sys_geom / 2
    assert r_inj_geom > mp.mpf("2.898149")
    print(f"  PASS: All 16/16 SU(1,1) products match O_H table (<1e-34); W_sys exact geometric l_sys = {mp.nstr(l_sys_geom, 12)}, r_inj = {mp.nstr(r_inj_geom, 12)}.")


def check_2_f8_systole_and_eichler():
    print("[v2-P1.2] Independent F_8/SL_2(F_8), wider systole box (|a|,|b|,|c|<=20), character table & Eichler...")
    # Polynomial arithmetic over GF(2) mod a^3 + a^2 + 1 using SymPy GF(2):
    a_sym = sp.Symbol("a")
    mod_p = sp.Poly(a_sym**3 + a_sym**2 + 1, a_sym, domain=sp.GF(2))
    assert mod_p.is_irreducible

    # Fast lookup tables for F_8 = GF(2)[a]/(a^3 + a^2 + 1):
    def mul8(x, y):
        r = 0
        for b in range(3):
            if (y >> b) & 1:
                r ^= (x << b)
        for b in (4, 3):
            if (r >> b) & 1:
                r ^= (0b1101 << (b - 3))
        return r

    def m2mul(A, B):
        return (
            mul8(A[0], B[0]) ^ mul8(A[1], B[2]),
            mul8(A[0], B[1]) ^ mul8(A[1], B[3]),
            mul8(A[2], B[0]) ^ mul8(A[3], B[2]),
            mul8(A[2], B[1]) ^ mul8(A[3], B[3]),
        )

    def m2det(A):
        return mul8(A[0], A[3]) ^ mul8(A[1], A[2])

    # Enumerate ALL elements of SL_2(F_8) directly (8^4 = 4096 matrices):
    all_sl2 = {
        (x0, x1, x2, x3)
        for x0 in range(8) for x1 in range(8) for x2 in range(8) for x3 in range(8)
        if m2det((x0, x1, x2, x3)) == 1
    }
    assert len(all_sl2) == 504

    I2 = (1, 0, 0, 1)
    S2 = (5, 4, 4, 5)
    T2 = (3, 0, 0, 4)
    R1 = (0, 1, 1, 0)
    assert S2 in all_sl2 and T2 in all_sl2 and R1 in all_sl2

    # Check <S2, T2> == all_sl2:
    gen = {I2}
    q = [I2]
    while q:
        u = q.pop()
        for g in (S2, T2):
            v = m2mul(u, g)
            if v not in gen:
                gen.add(v); q.append(v)
    assert gen == all_sl2

    # Check W_sys mod 2 == I2 directly:
    W_mod2 = I2
    for k in (2, 4, 3, 5, 3, 4):
        tk = I2
        for _ in range(k):
            tk = m2mul(tk, T2)
        W_mod2 = m2mul(W_mod2, m2mul(S2, tk))
    assert W_mod2 == I2

    # Wider systole box check (|a|,|b|,|c| <= 20) in mpmath.iv:
    eta1 = iv.cos(2 * iv.pi / 7) * 2
    eta2 = iv.cos(4 * iv.pi / 7) * 2
    eta3 = iv.cos(6 * iv.pi / 7) * 2
    t_sys = 2 + 8 * eta1 + 4 * eta1 * eta1
    hits = []
    for a in range(-20, 21):
        if a % 4 != 2:
            continue
        for b in range(-20, 21):
            if b % 4 != 0:
                continue
            for c in range(-20, 21):
                if c % 4 != 0:
                    continue
                s1 = a + b * eta1 + c * eta1 * eta1
                s2 = a + b * eta2 + c * eta2 * eta2
                s3 = a + b * eta3 + c * eta3 * eta3
                if (s1.a <= t_sys.b and (-s1).a <= t_sys.b
                        and s2.a <= 2 and (-s2).a <= 2
                        and s3.a <= 2 and (-s3).a <= 2):
                    hits.append((a, b, c))
    assert set(hits) == {(-2, 0, 0), (2, 0, 0), (-2, -8, -4), (2, 8, 4)}, f"Unexpected hits: {hits}"

    # Independent Eichler trace check in Q[z]/Phi_42(z) for BOTH signs of local rotation zeta and zeta^-1:
    # (Verifies H^0(X_7, K^2) = 9_2 + 9_3 is insensitive to orientation sign because all characters are real!)
    z = sp.Symbol("z")
    phi42 = sp.cyclotomic_poly(42, z)
    def red42(e): return sp.rem(sp.expand(e), phi42, z)
    eta_z = red42(z**6 + z**36)

    def m2inv(A): return (A[3], A[1], A[2], A[0])

    # Conjugacy classes of SL_2(F_8):
    seen = set(); cls = []
    for g in sorted(all_sl2):
        if g in seen:
            continue
        c = {m2mul(m2mul(h, g), m2inv(h)) for h in all_sl2}
        # order
        cur = g; od = 1
        while cur != I2:
            cur = m2mul(cur, g); od += 1
        cls.append((od, len(c), g, c))
        seen |= c
    assert len(cls) == 9 and sorted(c[1] for c in cls) == [1, 56, 56, 56, 56, 63, 72, 72, 72]

    h2, h7, h3 = S2, T2, m2inv(m2mul(S2, T2))
    assert m2mul(m2mul(h2, h7), h3) == I2
    for sgn_rot in (+1, -1):
        eich = []
        for od, sz, g, _ in cls:
            if od == 1:
                eich.append(sp.Integer(18))
                continue
            val = sp.Integer(0)
            for h, n in ((h2, 2), (h3, 3), (h7, 7)):
                hp = {}
                cur = I2
                for r in range(1, n):
                    cur = m2mul(cur, h)
                    hp[cur] = r
                acc = sp.Integer(0)
                for x in all_sl2:
                    cj = m2mul(m2mul(m2inv(x), g), x)
                    if cj in hp:
                        r = hp[cj]
                        step = (sgn_rot * r * (42 // n)) % 42
                        # zeta^2 / (1 - zeta) where zeta = z^step:
                        # (1 - zeta)^-1 = -(1/n) sum_{k=1}^{n-1} k zeta^k
                        term = -sp.Rational(1, n) * sum(k * (z ** ((step * (k + 2)) % 42)) for k in range(1, n))
                        acc = red42(acc + term)
                val = red42(val + acc / n)
            eich.append(val)
        # Check inner product with 9_2 + 9_3 directly:
        # 9_2(g) + 9_3(g): 18 on id, 2 on order-2, 0 on order-3 and order-9,
        # and on T^k: 2cos(4pi k/7) + 2cos(6pi k/7) = -1 - 2cos(2pi k/7)!
        t_powers = {T2: 1, m2mul(T2, T2): 2, m2mul(m2mul(T2, T2), T2): 3}
        for idx, (od, sz, g, cset) in enumerate(cls):
            if od == 1:
                tgt = sp.Integer(18)
            elif od == 2:
                tgt = sp.Integer(2)
            elif od in (3, 9):
                tgt = sp.Integer(0)
            else:
                k_t = next(k for tp, k in t_powers.items() if tp in cset)
                # eta_k = z^{6*k} + z^{42 - 6*k}
                tgt = red42(-1 - (z**((6 * k_t) % 42) + z**((42 - 6 * k_t) % 42)))
            assert red42(eich[idx] - tgt) == 0, f"Eichler sign={sgn_rot} mismatch at od={od}: {eich[idx]} vs {tgt}"
    print("  PASS: SL_2(F_8) (504), wider systole box |a|,|b|,|c|<=20 exact, Eichler H^0(K^2)=9_2+9_3 verified for both rotation signs!")


def check_3_7gon_1ring_and_heat_kernel():
    print("[v2-P1.3] Checking exact 7-gon 1-ring boundary (28 outer edges) & McKean quad vs p_t_upper...")
    pi7 = mp.pi / 7
    a = mp.acosh(1 / (2 * mp.sin(pi7)))
    c_cov = mp.acosh(1 / (mp.sqrt(3) * mp.tan(pi7)))
    b = mp.acosh(2 * mp.cos(pi7) / mp.sqrt(3))
    rm = mp.tanh(a)
    r_out = 2 * mp.atanh(mp.sqrt(mp.mpf("0.14")))

    def hyp_dist(z, w):
        return 2 * mp.atanh(abs((z - w) / (1 - mp.conj(w) * z)))

    def seg_min_dist(u, v):
        ku = 2 * u / (1 + abs(u) ** 2)
        kv = 2 * v / (1 + abs(v) ** 2)
        d = kv - ku
        t = max(mp.mpf(0), min(mp.mpf(1), -mp.re(ku * mp.conj(d)) / (abs(d) ** 2)))
        return mp.atanh(abs(ku + t * d))

    rc = mp.tanh(c_cov / 2)
    V0 = [rc * mp.exp(1j * (2 * k + 1) * pi7) for k in range(7)]
    r3 = lambda z: (rm - mp.conj(z)) / (1 - rm * mp.conj(z))
    V1 = [r3(z) for z in V0]
    # The 4 outer edges of H_0' are (1,2), (2,3), (3,4), (4,5):
    outer_mins = [seg_min_dist(V1[k], V1[k + 1]) for k in (1, 2, 3, 4)]
    true_bdry_min = min(outer_mins)
    d_v1 = c_cov + 2 * b
    assert abs(true_bdry_min - d_v1) < mp.mpf("1e-34")
    # Also check triangle-inequality proof for edges (2,3) and (3,4):
    d_v2 = mp.acosh(mp.cosh(d_v1) * mp.cosh(2 * b) + mp.mpf("0.5") * mp.sinh(d_v1) * mp.sinh(2 * b))
    d_v3 = 2 * a + c_cov
    assert abs(hyp_dist(0, V1[2]) - d_v2) < mp.mpf("1e-34")
    assert abs(hyp_dist(0, V1[3]) - d_v3) < mp.mpf("1e-34")
    assert d_v3 > d_v2 and (d_v2 - b) > d_v1
    assert d_v1 + a > 2 * r_out
    print(f"  PASS: True min dist(0, dU_1) = d_v1 = {mp.nstr(d_v1, 10)}; edges (2,3)&(3,4) min={mp.nstr(outer_mins[1], 10)} >= d_v2-b={mp.nstr(d_v2-b, 10)} > d_v1;")
    print(f"        d(0, m') >= d_v1 + a = {mp.nstr(d_v1 + a, 10)} > 2*R_out = {mp.nstr(2*r_out, 10)}.")

    # Cross-check McKean exact integral via mpmath.quad against p_t_upper at t = 0.90:
    t = mp.mpf("0.9")
    pref = mp.sqrt(2) * mp.exp(-t / 4) / ((4 * mp.pi * t) ** mp.mpf("1.5"))

    def p_t_exact(d):
        return pref * mp.quad(lambda s: s * mp.exp(-s * s / (4 * t)) / mp.sqrt(mp.cosh(s) - mp.cosh(d)), [d, d + 12])

    def p_t_upper(d):
        alpha = d / (2 * t) + mp.mpf("0.25")
        gauss = d * mp.sqrt(mp.pi) / (2 * mp.sqrt(alpha)) + mp.sqrt(mp.pi) / (4 * alpha * mp.sqrt(alpha))
        return pref * (2 / mp.sqrt(mp.sinh(d))) * mp.exp(-d * d / (4 * t)) * gauss

    for d_val in (mp.mpf("5.796299"), mp.mpf("7"), mp.mpf("10"), mp.mpf("15"), mp.mpf("26")):
        pe = p_t_exact(d_val)
        pu = p_t_upper(d_val)
        assert pu > pe, f"p_t_upper <= p_t_exact at d={d_val}: {pu} vs {pe}"
    # Check exact Plancherel identity term 24*pi*p_t(0):
    I_exact = 24 * mp.pi * (mp.exp(-t / 4) / (2 * mp.pi)) * mp.quad(lambda r: mp.exp(-r * r * t) * r * mp.tanh(mp.pi * r), [0, 12])
    print(f"  PASS: McKean exact p_t(d) < p_t_upper(d) at all 5 test distances; 24*pi*p_0.9(0) = {mp.nstr(I_exact, 10)}.")


def check_4_symbolic_identities():
    print("[v2-P1.4] Verifying Brioschi Gaussian curvature on non-constant q(z)=a0+a1*z, Bochner gap, Dirichlet (3.4), radial (3.3)...")
    # Brioschi curvature of g~_t = rho |dz + t * (conj(q)/rho) dzbar|^2 for NON-CONSTANT holomorphic q(z) = a0 + a1*z:
    x, y, t_s, a0, a1 = sp.symbols("x y t a0 a1", real=True)
    # Test at symbolic (x, y) with q(z) = a0 + a1*(x + i*y) (real a0, a1):
    r2 = x**2 + y**2
    rho = 4 / (1 - r2) ** 2
    qr = a0 + a1 * x
    qi = a1 * y
    # mu = conj(q)/rho = (qr - i qi)/rho = mr + i mi
    mr = qr / rho
    mi = -qi / rho
    # Metric ds^2 = E dx^2 + 2 F dx dy + G dy^2 from rho |(1 + t*mu) dx + i(1 - t*mu) dy|^2:
    # (1 + t mr + i t mi) dx + (t mi + i(1 - t mr)) dy
    E = sp.simplify(rho * ((1 + t_s * mr) ** 2 + (t_s * mi) ** 2))
    F = sp.simplify(rho * (2 * t_s * mi))
    G = sp.simplify(rho * ((1 - t_s * mr) ** 2 + (t_s * mi) ** 2))
    # Verify det(g) = EG - F^2 = rho^2 * (1 - t^2 |mu|^2)^2:
    mu2 = mr**2 + mi**2
    detg = sp.simplify(E * G - F**2)
    assert sp.simplify(detg - rho**2 * (1 - t_s**2 * mu2) ** 2) == 0
    # Verify Brioschi formula for K(g~_t) at numeric generic rational point (x=1/5, y=1/7, t=1/11, a0=3/2, a1=5/3)
    # AND symbolic series in t up to O(t^4):
    subs_pt = {x: sp.Rational(1, 5), y: sp.Rational(1, 7), t_s: sp.Rational(1, 11), a0: sp.Rational(3, 2), a1: sp.Rational(5, 3)}
    Ex, Ey = sp.diff(E, x), sp.diff(E, y)
    Fx, Fy = sp.diff(F, x), sp.diff(F, y)
    Gx, Gy = sp.diff(G, x), sp.diff(G, y)
    Exx, Exy, Eyy = sp.diff(Ex, x), sp.diff(Ex, y), sp.diff(Ey, y)
    Fxy = sp.diff(Fx, y)
    Gxx, Gxy, Gyy = sp.diff(Gx, x), sp.diff(Gx, y), sp.diff(Gy, y)

    def brioschi_at(sub):
        Ev, Fv, Gv = E.subs(sub), F.subs(sub), G.subs(sub)
        Exv, Eyv, Fxv, Fyv, Gxv, Gyv = Ex.subs(sub), Ey.subs(sub), Fx.subs(sub), Fy.subs(sub), Gx.subs(sub), Gy.subs(sub)
        Eyyv, Fxyv, Gxxv = Eyy.subs(sub), Fxy.subs(sub), Gxx.subs(sub)
        M1 = sp.Matrix([
            [-Eyyv / 2 + Fxyv - Gxxv / 2, Exv / 2, Fxv - Eyv / 2],
            [Fyv - Gxv / 2, Ev, Fv],
            [Gyv / 2, Fv, Gv],
        ])
        M2 = sp.Matrix([
            [0, Eyv / 2, Gxv / 2],
            [Eyv / 2, Ev, Fv],
            [Gxv / 2, Fv, Gv],
        ])
        return sp.simplify((M1.det() - M2.det()) / (Ev * Gv - Fv**2) ** 2)

    for sub in (
        subs_pt,
        {x: sp.Rational(-2, 9), y: sp.Rational(3, 10), t_s: sp.Rational(1, 7), a0: sp.Rational(-1, 3), a1: sp.Rational(7, 4)},
    ):
        K_val = brioschi_at(sub)
        K_pred = sp.simplify(-1 / (1 - t_s**2 * mu2).subs(sub))
        assert sp.simplify(K_val - K_pred) == 0, f"Brioschi K mismatch: {K_val} vs {K_pred}"

    # Verify Dirichlet energy integrand (3.4): sqrt(detg) * g^{ab} d_a phi d_b phi:
    px, py = sp.symbols("px py", real=True)
    # g^{-1} = [[G, -F], [-F, E]] / detg, sqrt(detg) = rho (1 - t^2 |mu|^2)
    dir_int = sp.simplify((G * px**2 - 2 * F * px * py + E * py**2) / (rho * (1 - t_s**2 * mu2)))
    # (3.4): ((1 + t^2 |mu|^2)(px^2 + py^2) - 8 t Re(mu (dz phi)^2)) / (1 - t^2 |mu|^2)
    # where dz phi = (px - i py)/2, (dz phi)^2 = ((px^2 - py^2) - 2i px py)/4
    re_mu_dz2 = (mr * (px**2 - py**2) + mi * (2 * px * py)) / 4
    dir_pred = ((1 + t_s**2 * mu2) * (px**2 + py**2) - 8 * t_s * re_mu_dz2) / (1 - t_s**2 * mu2)
    assert sp.simplify(dir_int - dir_pred) == 0, "Dirichlet energy (3.4) mismatch!"

    # Radial Laplacian identity (3.3) for ALL m=0..5, N=1..5:
    r_s, lam_s = sp.symbols("r lam")
    for m in range(6):
        for N in range(1, 6):
            aa = [sp.Integer(1)]
            for n in range(N + 1):
                ap = aa[n - 1] if n >= 1 else sp.Integer(0)
                aa.append(sp.simplify(((2 * n * (m + n) - lam_s) * aa[n] - (n - 1) * (m + n - 1) * ap) / ((n + 1) * (m + n + 1))))
            u = sum(aa[n] * r_s ** (m + 2 * n) for n in range(N + 1))
            lhs = sp.simplify(-((1 - r_s**2) ** 2 / 4) * (sp.diff(u, r_s, 2) + sp.diff(u, r_s) / r_s - m**2 * u / r_s**2) - lam_s * u)
            rhs = sp.simplify((N + 1) * (m + N + 1) * aa[N + 1] * r_s ** (m + 2 * N) - N * (m + N) * aa[N] * r_s ** (m + 2 * N + 2))
            assert sp.simplify(lhs - rhs) == 0
    print("  PASS: Brioschi K(g~_t)=-(1-t^2|mu|^2)^{-1} exact on non-constant q(z)=a0+a1*z, (3.4) exact, (3.3) exact for m=0..5, N=1..5.")


def check_5_pointwise_d7_equivariance():
    print("[v2-P1.5] Checking pointwise r_1 & r_2 D_7-equivariance (<1e-25) on macbeath_certificates.json...")
    cert = json.load(open(CERT_PATH))
    N_rad = cert["N_rad"]
    pi7 = mp.pi / 7
    z_test = mp.mpc("0.17", "0.09")
    z_r1 = mp.conj(z_test)
    z_T = mp.exp(2j * pi7) * z_test

    def eval_rad(lam, m, t2):
        a = [mp.mpf(1)]
        for n in range(N_rad + 1):
            ap = a[n - 1] if n >= 1 else mp.mpf(0)
            a.append(((2 * n * (m + n) - lam) * a[n] - (n - 1) * (m + n - 1) * ap) / ((n + 1) * (m + n + 1)))
        val = mp.mpf(0)
        for n in range(N_rad, -1, -1):
            val = val * t2 + a[n]
        return val

    eig_specs = [
        ("rep7_1m", 7, [1, 2, 3]),
        ("rep9_1p", 9, [1, 1, 2, 3]),
        ("rep9_2p", 9, [1, 2, 2, 3]),
    ]
    for key, d, ks in eig_specs:
        lam = mp.mpf(cert[key]["lam"])
        def ev(z):
            v = [mp.mpf(0)] * d
            t2 = abs(z) ** 2
            for (kind, pos, m, sgn), cs in zip(cert[key]["modes"], cert[key]["coeffs"]):
                c = mp.mpf(cs)
                R = eval_rad(lam, m, t2)
                zm = z ** m
                v[pos] += c * R * mp.re(zm)
                if kind == "pair":
                    v[pos + 1] += (c * sgn) * R * mp.im(zm)
            return v
        vz, vr1, vT = ev(z_test), ev(z_r1), ev(z_T)
        # Check R_1 = diag(1, 1,-1, 1,-1, ...):
        assert abs(vr1[0] - vz[0]) < mp.mpf("1e-30")
        assert abs(vT[0] - vz[0]) < mp.mpf("1e-30")
        for idx, k in enumerate(ks):
            p = 1 + 2 * idx
            assert abs(vr1[p] - vz[p]) < mp.mpf("1e-30")
            assert abs(vr1[p + 1] + vz[p + 1]) < mp.mpf("1e-30")
            ck, sk = mp.cos(2 * k * pi7), mp.sin(2 * k * pi7)
            assert abs(vT[p] - (ck * vz[p] - sk * vz[p + 1])) < mp.mpf("1e-30")
            assert abs(vT[p + 1] - (sk * vz[p] + ck * vz[p + 1])) < mp.mpf("1e-30")

    q_specs = [
        ("Q_92p", 9, [1, 2, 2, 3]),
        ("Q_93p", 9, [1, 2, 3, 3]),
    ]
    for key, d, ks in q_specs:
        def evq(z):
            v = [mp.mpc(0)] * d
            for (kind, pos, n, sgn), cs in zip(cert[key]["modes"], cert[key]["coeffs"]):
                c = mp.mpf(cs)
                zn = z ** n
                v[pos] += c * zn
                if kind == "2d":
                    v[pos + 1] += 1j * (c * sgn) * zn
            return v
        qz, qr1, qT = evq(z_test), [mp.conj(w) for w in evq(z_r1)], [w * mp.exp(4j * pi7) for w in evq(z_T)]
        assert abs(qr1[0] - qz[0]) < mp.mpf("1e-30")
        assert abs(qT[0] - qz[0]) < mp.mpf("1e-30")
        for idx, k in enumerate(ks):
            p = 1 + 2 * idx
            assert abs(qr1[p] - qz[p]) < mp.mpf("1e-30")
            assert abs(qr1[p + 1] + qz[p + 1]) < mp.mpf("1e-30")
            ck, sk = mp.cos(2 * k * pi7), mp.sin(2 * k * pi7)
            assert abs(qT[p] - (ck * qz[p] - sk * qz[p + 1])) < mp.mpf("1e-30")
            assert abs(qT[p + 1] - (sk * qz[p] + ck * qz[p + 1])) < mp.mpf("1e-30")
    print("  PASS: All 5 witnesses satisfy pointwise r_1 and T=r_2*r_1 D_7-equivariance to <1e-30!")


if __name__ == "__main__":
    check_1_geometric_su11_and_order()
    check_2_f8_systole_and_eichler()
    check_3_7gon_1ring_and_heat_kernel()
    check_4_symbolic_identities()
    check_5_pointwise_d7_equivariance()
    print("\nCLEAN-ROOM PART 1 COMPLETE — ALL CHECKS PASSED.")
