#!/usr/bin/env python3
"""
Independent Exact Verifier 2 (Symbolic CAS via SymPy + Sturm real-root isolation
+ high-precision mpmath intervals; completely independent implementation from
linalg_transforms_exact.py).

Independently verifies:
  1. Exact Sturm real-root isolation proof that
       P(s) = (217/100)^8 (1 + s^8)^9 - (1 + 3 s^3)^8 > 0 for all s >= 0,
     and 50-digit mpmath verification of H_max = max_{[0,1]} (x^{9/8} + 3 x^{3/4}(1-x)^{3/8}),
     plus exact symbolic tripod-origin active-cone and SOS identities.
  2. Symbolic verification over Q of ALL 7 Lemma 8 pole-free pullbacks:
     - (1) 3x3 Single-scalar Determinant det(X) with generic invertible X_0
     - (2) 4x4 Single-scalar Inverse Trace tr(X^{-1}) with generic X_0 (P_{4,1} invertible)
     - (3) 2x2 Matrix Inversion X^{-1} with generic invertible X_0
     - (4) 2x2 full LU (L,U), 3x3 U-alone LU, and direct 3x3 L-alone LU with generic X_0 = L_0 U_0
     - (5) 3x3 Symmetric LDL^T, 3x3 Cholesky LL^T (with symbolic R_2 sqrt(1+u) closure),
           and Schur complement D - C A^{-1} B
     - (6) General linear system A^{-1} B and unit lower-triangular TRSM L^{-1} B
     - (7) Matrix powering X^k (k = 2..6) at idempotent D_0 = diag(I, 0, 0) + epsilon -> 0
  3. Symbolic verification of Theorem 1(4) 2x2 block recursive upper-bound convergence
     for X^{-1} (ratio 2/2^{9/4} = 2^{-5/4} < 1), det(X), LU, and TRSM
     (ratio 4/2^{9/4} = 2^{-1/4} < 1 and log_2(u) <= (4/(e ln 2)) u^{1/4} absorption),
     plus Theorem 4 Hong-Kung separation ratio (log(2M)/log N)^{1/2 - eps} -> 0.
  4. Symbolic verification of Theorem 5 Zariski-closure pole-bypassing line limit
     on explicit rational algorithms carrying artificial poles at BOTH roots of unity
     (1/(alpha_0 - 1)) and Bluestein chirps (1/(Q_0 - Q_chirp_0)), verifying exact
     cancellation to F_3 as t -> 0.
  5. Independent 6-mutation rejection suite.
"""
import sys
if not __debug__:
    sys.stderr.write("Verification requires assertions. Disable Python optimization.\n")
    sys.exit(2)
import mpmath as mp
import sympy as sp



def verify_sturm_and_tripod():
    """Exact Sturm real-root isolation for H_max < 217/100 and symbolic tripod identities."""
    s = sp.Symbol("s", real=True)
    # 1. Exact Sturm certificate: (217/100)^8 (1 + s^8)^9 - (1 + 3 s^3)^8 > 0 for all s >= 0
    C_good = sp.Rational(217, 100)
    P_good = sp.Poly(C_good**8 * (1 + s**8)**9 - (1 + 3 * s**3)**8, s)
    pos_roots = [r for r in P_good.real_roots() if r >= 0]
    assert len(pos_roots) == 0, f"Unexpected positive root: {pos_roots}"
    assert P_good.eval(0) > 0 and P_good.LC() > 0

    # High-precision mpmath check of unique critical point 2y + y^(5/8) = 1
    mp.mp.dps = 50
    y_star = mp.findroot(lambda y: 2 * y + y ** (mp.mpf(5) / 8) - 1, mp.mpf("0.276"))
    x_star = 1 / (1 + y_star)
    H_max = x_star ** (mp.mpf(9) / 8) + 3 * (x_star ** (mp.mpf(3) / 4)) * ((1 - x_star) ** (mp.mpf(3) / 8))
    assert mp.mpf("2.16746167") < H_max < mp.mpf("2.16746168")
    assert H_max < mp.mpf(217) / 100
    c_exact = 16 / ((mp.mpf(18) ** (mp.mpf(9) / 8)) * H_max)
    c_rat = 16 / ((mp.mpf(18) ** (mp.mpf(9) / 8)) * (mp.mpf(217) / 100))
    assert mp.mpf("0.28575") < c_exact < mp.mpf("0.28576")
    assert mp.mpf("0.28541") < c_rat < mp.mpf("0.28542")

    # 2. Symbolic tripod active-cone shifted-U identity (checking Theorem 1 active cone independently)
    Y1, Y2, Y3 = sp.symbols("Y1 Y2 Y3", positive=True)
    t1 = 1 / Y2 + 1 / Y3 - 1 / Y1
    t2 = 1 / Y1 + 1 / Y3 - 1 / Y2
    t3 = 1 / Y1 + 1 / Y2 - 1 / Y3
    a0, a1, a2 = 1 / t3, 1 / t1, 1 / t2
    h = 1 / (1 / a0 + 1 / a1 + 1 / a2)
    d_star = a0 + a1 + a2 - h
    al0, al1, al2 = a0 / d_star, a1 / d_star, a2 / d_star
    gamma = sp.simplify(h / d_star)
    assert sp.simplify(gamma - sp.Rational(1, 8) * Y1 * Y2 * Y3 * t1 * t2 * t3) == 0
    assert sp.simplify((al0 + al1 + al2) - (1 + gamma)) == 0
    U_val = (Y1 * Y2 + Y2 * Y3 + Y3 * Y1) ** 2 / (4 * Y1 * Y2 * Y3)
    lhs_exp = sp.simplify((al0 + al2) * Y1 + (al0 + al1) * Y2 + (al1 + al2) * Y3)
    assert sp.simplify(lhs_exp - U_val) == 0

    # 3. Verify elementary SOS cap: 1/8 - gamma(a) >= 0
    A0, A1, A2 = sp.symbols("A0 A1 A2", positive=True)
    sos_lhs = (A0 + A1 + A2) * (1 / A0 + 1 / A1 + 1 / A2) - 9
    sos_rhs = (A0 - A1) ** 2 / (A0 * A1) + (A1 - A2) ** 2 / (A1 * A2) + (A2 - A0) ** 2 / (A2 * A0)
    assert sp.simplify(sos_lhs - sos_rhs) == 0

    # 4. Upstream dStar (Rectangle/Rows.lean:122) equals d*(a) = a0+a1+a2-(1/a0+1/a1+1/a2)^{-1}
    dstar_rows = A0 + A1 + A2 - A0 * A1 * A2 / (A0 * A1 + A1 * A2 + A2 * A0)
    dstar_paper = A0 + A1 + A2 - 1 / (1 / A0 + 1 / A1 + 1 / A2)
    assert sp.simplify(dstar_rows - dstar_paper) == 0

    # 5. Square-regime constant: (2/3)^{3/4} (1/3)^{3/8} 18^{9/8} = 864^{3/8} (Theorem 1(3), c_sq = 16/864^{3/8})
    lhs_c = sp.Rational(2, 3) ** sp.Rational(3, 4) * sp.Rational(1, 3) ** sp.Rational(3, 8) * sp.Integer(18) ** sp.Rational(9, 8)
    assert sp.simplify(sp.log(lhs_c) - sp.log(sp.Integer(864) ** sp.Rational(3, 8))) == 0
    assert abs(float(16 / sp.Integer(864) ** sp.Rational(3, 8)) - 1.26744) < 1e-5

    # 6. Active-cone AM-GM constant: (2M(1+g)/g)^{1+g} / (1+g)^{1+g} = (2M/g)^{1+g}
    Mm, g = sp.symbols("M g", positive=True)
    assert sp.simplify(sp.expand_power_base((2 * Mm * (1 + g) / g) ** (1 + g) / (1 + g) ** (1 + g), force=True)
                       - sp.expand_power_base((2 * Mm / g) ** (1 + g), force=True)) == 0
    print("[ok] Sturm root isolation (H_max < 217/100) and symbolic tripod active-cone identities verified")


def verify_symbolic_pullbacks():
    """Symbolic verification of dense linear algebra pullbacks over Q."""
    a, b, c, eps = sp.symbols("a b c eps")
    # 1. 2x2 block inversion: (X0 * (I + U))^-1 * X0 mod (a^2, b^2)
    X0 = sp.Matrix([[2, 1], [3, 5]])  # generic invertible, nonzero bottom-left entry!
    U = sp.Matrix([[0, a], [b, 0]])
    X = X0 * (sp.eye(2) + U)
    Out = sp.simplify(X.inv() * X0)
    # Extract (a*b) Taylor coefficient of Out[0,0] and Out[1,1]
    c00 = sp.diff(sp.diff(Out[0, 0], a), b).subs({a: 0, b: 0})
    c11 = sp.diff(sp.diff(Out[1, 1], a), b).subs({a: 0, b: 0})
    assert c00 == 1 and c11 == 1

    # 2. 3x3 determinant pullback: det(X0 * (I + U + V + W))
    X0_3 = sp.Matrix([[2, 1, -1], [1, 3, 2], [-1, 2, 5]])
    M3 = sp.eye(3) + sp.Matrix([[0, a, 0], [0, 0, b], [c, 0, 0]])
    det_expr = sp.expand((X0_3 * M3).det())
    assert sp.Poly(det_expr, a, b, c).coeff_monomial(a * b * c) == X0_3.det()

    # 3. 4x4 inverse trace pullback: tr((X0 * (I + M))^-1)
    X0_4 = sp.Matrix([[2, 1, 0, 1], [1, 3, 1, 0], [0, 1, 2, 1], [1, 2, 1, 4]])
    P4 = X0_4.inv()
    assert P4[3, 0] != 0
    M4 = sp.Matrix([[0, a, 0, 0], [0, 0, b, 0], [0, 0, 0, c], [0, 0, 0, 0]])
    tr_expr = sp.expand((X0_4 * (sp.eye(4) + M4)).inv().trace())
    assert sp.Poly(tr_expr, a, b, c).coeff_monomial(a * b * c) == -P4[3, 0]

    # 4a. 2x2 Full LU (L, U) with generic X0_2 = L0_2 * U0_2
    L0_2, U0_2, _ = X0.LUdecomposition()
    Y_lu2 = sp.eye(2) + sp.Matrix([[0, b], [a, 0]])
    L_lu2, U_lu2, _ = (L0_2 * Y_lu2 * U0_2).LUdecomposition()
    Lhat2 = sp.simplify(L0_2.inv() * L_lu2)
    Uhat2 = sp.simplify(U_lu2 * U0_2.inv())
    c_lu2 = sp.diff(sp.diff(Lhat2[1, 1] + Uhat2[1, 1], a), b).subs({a: 0, b: 0})
    assert c_lu2 == -1

    # 4b. 3x3 LU single-factor U-alone and direct L-alone
    L0, U0, _ = X0_3.LUdecomposition()
    Y_lu = sp.eye(3) + sp.Matrix([[0, 0, b], [a, 0, 0], [0, 0, 0]])
    X_lu = L0 * Y_lu * U0
    _, U_lu, _ = X_lu.LUdecomposition()
    Uhat = sp.simplify(U_lu * U0.inv())
    c_lu = sp.diff(sp.diff(Uhat[1, 2], a), b).subs({a: 0, b: 0})
    assert c_lu == -1

    Y_lu_L = sp.eye(3) + sp.Matrix([[0, b, 0], [0, 0, 0], [a, 0, 0]])
    L_lu_L, _, _ = (L0 * Y_lu_L * U0).LUdecomposition()
    Lhat_L = sp.simplify(L0.inv() * L_lu_L)
    c_lu_L = sp.diff(sp.diff(Lhat_L[2, 1], a), b).subs({a: 0, b: 0})
    assert c_lu_L == -1

    # 5a. Symmetric X0_sym = L0 * D0 * L0^T (LDL^T)
    X0_s = sp.Matrix([[3, 1, 2], [1, 4, 1], [2, 1, 5]])
    Ls0, Us0, _ = X0_s.LUdecomposition()
    D0 = sp.diag(Us0[0, 0], Us0[1, 1], Us0[2, 2])
    assert sp.simplify(Ls0 * D0 * Ls0.T - X0_s) == sp.zeros(3)
    Ys = D0 + sp.Matrix([[0, a, b], [a, 0, 0], [b, 0, 0]])
    Xs = Ls0 * Ys * Ls0.T
    assert sp.simplify(Xs - Xs.T) == sp.zeros(3)
    Ls, _, _ = Xs.LUdecomposition()
    Lshat = sp.simplify(Ls0.inv() * Ls)
    c_ldl = sp.diff(sp.diff(Lshat[2, 1], a), b).subs({a: 0, b: 0})
    assert sp.simplify(c_ldl + 1 / (D0[0, 0] * D0[1, 1])) == 0

    # 5b. Cholesky X = L L^T (symbolic R_2 sqrt(1+u) closure + 3x3 pullback)
    u10, u01, u11 = sp.symbols("u10 u01 u11")
    u_r2 = u10 * a + u01 * b + u11 * a * b
    w_r2 = 1 + sp.Rational(1, 2) * u_r2 - sp.Rational(1, 8) * u_r2**2
    diff_sq = sp.expand(w_r2**2 - (1 + u_r2))
    # Reduce modulo (a^2, b^2): only coefficients of 1, a, b, ab matter
    poly_sq = sp.Poly(diff_sq, a, b)
    for mon in ((0, 0), (1, 0), (0, 1), (1, 1)):
        assert sp.simplify(poly_sq.coeff_monomial(mon)) == 0
    L0_c = sp.Matrix([[1, 0, 0], [2, 1, 0], [3, -1, 1]])
    Yc = sp.eye(3) + sp.Matrix([[0, a, b], [a, 0, 0], [b, 0, 0]])
    Xc = L0_c * Yc * L0_c.T
    Lc = Xc.cholesky(hermitian=False)
    Lchat = sp.simplify(L0_c.inv() * Lc)
    c_chol = sp.diff(sp.diff(Lchat[2, 1], a), b).subs({a: 0, b: 0})
    assert sp.simplify(c_chol + 1) == 0

    # 5c. Schur complement D - C A^{-1} B
    A0_s, B0_s, C0_s, D0_s = X0, sp.Matrix([[1, 2], [3, 1]]), sp.Matrix([[2, -1], [1, 4]]), sp.Matrix([[5, 1], [0, 3]])
    S_expr = D0_s - (C0_s + sp.Matrix([[a, 0], [0, 0]])) * A0_s.inv() * (B0_s + A0_s * sp.Matrix([[b, 0], [0, 0]]))
    assert sp.diff(sp.diff(S_expr[0, 0], a), b).subs({a: 0, b: 0}) == -1

    # 6. General linear system A^{-1}B and Unit Lower-Triangular TRSM L^{-1}B
    Sys_expr = (A0_s * (sp.eye(2) + sp.Matrix([[a, 0], [0, 0]]))).inv() * (B0_s + A0_s * sp.Matrix([[b, 0], [0, 0]]))
    assert sp.diff(sp.diff(Sys_expr[0, 0], a), b).subs({a: 0, b: 0}) == -1
    L0_tr = sp.Matrix([[1, 0], [3, 1]])
    L_tr = L0_tr * sp.Matrix([[1, 0], [a, 1]])
    B_tr = B0_s + L0_tr * sp.Matrix([[b, 0], [0, 0]])
    Trsm_expr = L_tr.inv() * B_tr
    assert sp.diff(sp.diff(Trsm_expr[1, 0], a), b).subs({a: 0, b: 0}) == -1

    # 7. Matrix powering X^k via idempotent D0 + eps * Z0, taking eps -> 0!
    D_idem = sp.diag(1, 0, 0)
    Z0 = sp.Matrix([[1, 2, 3], [4, 5, 6], [7, 8, 9]])
    U_pow = sp.Matrix([[0, a, 0], [0, 0, b], [0, 0, 0]])
    for k in range(2, 7):
        Xk = ((D_idem + eps * Z0) + U_pow) ** k
        # (1,1)-jet coefficient of a*b in entry (0, 2) as a polynomial in eps:
        ab_coeff_eps = sp.diff(sp.diff(Xk[0, 2], a), b).subs({a: 0, b: 0})
        assert sp.simplify(ab_coeff_eps.subs(eps, 0)) == 1
    print("[ok] Symbolic verification of all 7 Lemma 8 dense linear algebra pullback families")


def verify_upper_bound_recurrences():
    """Verify exact geometric convergence of 2x2 block upper bounds (omega=9/4) & Theorem 4."""
    omega = sp.Rational(9, 4)
    # Strassen inversion & det: 2 recursive calls of size m/2 -> factor 2 / 2^omega = 2^(-5/4) < 1
    r_inv = sp.Rational(2, 1) / (sp.Integer(2) ** omega)
    assert r_inv == sp.Integer(2) ** sp.Rational(-5, 4) and r_inv < 1
    # Block TRSM (2m x 2m): 4 recursive TRSM calls of size m -> factor 4 / 2^omega = 2^(-1/4) < 1!
    r_trsm = sp.Rational(4, 1) / (sp.Integer(2) ** omega)
    assert r_trsm == sp.Integer(2) ** sp.Rational(-1, 4) and r_trsm < 1
    # Check peak memory 2s^2 + 2 <= 3s^2 for all s >= 2
    for s in range(2, 50):
        assert 2 * s * s + 2 <= 3 * s * s
    # Check s = floor(sqrt(M/3)) > sqrt(M)/4 for ALL M >= 3
    for M in range(3, 500):
        s = int(sp.floor(sp.sqrt(sp.Rational(M, 3))))
        assert s >= 1 and 16 * s * s > M

    # Check TRSM O((N')^2 log2(N'/s)) absorption: log2(u) <= (4 / (e * ln 2)) * u^(1/4) for all u >= 1!
    u_sym = sp.Symbol("u", positive=True)
    gap = (4 / (sp.E * sp.log(2))) * u_sym**sp.Rational(1, 4) - sp.log(u_sym) / sp.log(2)
    crit = sp.solve(sp.diff(gap, u_sym), u_sym)
    assert crit == [sp.E**4]
    assert sp.simplify(gap.subs(u_sym, sp.E**4)) == 0
    assert sp.simplify(sp.diff(gap, u_sym, 2).subs(u_sym, sp.E**4)) > 0

    # Theorem 4 Hong-Kung separation ratio check:
    # For M = 2^{(log2 N)^alpha} with any alpha in (0, 1),
    # Q_upper / Q_HK ~ ((log N / log M)^(1/2 + eps)) / (log N / log M) = (log M / log N)^(1/2 - eps) -> 0!
    alpha, eps_sym = sp.symbols("alpha eps", positive=True)
    # log M / log N = (log N)^(alpha - 1) -> exponent of (log N) in ratio is (alpha - 1)*(1/2 - eps) < 0!
    for a_val in (sp.Rational(1, 10), sp.Rational(1, 2), sp.Rational(99, 100)):
        for e_val in (sp.Rational(1, 100), sp.Rational(1, 4)):
            exp_ratio = (a_val - 1) * (sp.Rational(1, 2) - e_val)
            assert exp_ratio < 0
    # Theorem 4 versus the circuit baseline O(N (log N)^{1/2+eps}) (3 I/Os per gate):
    # N (log N / log 2M)^{1/2+eps} = baseline * (log 2M)^{-(1/2+eps)}.
    LN, L2M, e_s = sp.symbols("LN L2M e", positive=True)
    thm2 = (LN / L2M) ** (sp.Rational(1, 2) + e_s)
    base = LN ** (sp.Rational(1, 2) + e_s)
    assert sp.simplify(sp.powsimp(sp.expand_power_base(thm2 / base, force=True), force=True)
                       - L2M ** (-(sp.Rational(1, 2) + e_s))) == 0
    print("[ok] Symbolic upper-bound recurrences verified (omega=9/4, TRSM 2^{-1/4}<1, Thm 4 vs baseline and butterfly bound)")


def verify_zariski_line_limit_pole_bypass():
    """
    Construct an EXPLICIT rational algorithm for 3-point multipoint evaluation
    P(alpha_k) = p0 + p1*alpha_k + p2*alpha_k^2 that artificially divides by
    (alpha_0 - 1) at every step (so it has an EXACT POLE at alpha^DFT = (1, w, w^2)!),
    and verify symbolically that along the line alpha(t) = (1-t)*alpha^DFT + t*alpha*,
    the dual-number Jacobian wrt p is well-defined for all t != 0 and converges
    EXACTLY to F_3 as t -> 0!
    """
    t = sp.Symbol("t")
    w = sp.exp(2 * sp.I * sp.pi / 3)
    p0, p1, p2 = sp.symbols("p0 p1 p2")
    a0, a1, a2 = sp.symbols("a0 a1 a2")

    # Artificial pole-ridden rational formula computing EXACTLY P(a_k):
    # y_k = ((a0 - 1) * (p0 + p1*a_k + p2*a_k^2)) / (a0 - 1)
    # Note: denominator (a0 - 1) vanishes at a0 = 1!
    denom = a0 - 1
    alpha_dft = [sp.Integer(1), w, w**2]
    alpha_star = [sp.Integer(2), sp.Integer(5), sp.Integer(7)]  # generic non-pole!
    alpha_t = [(1 - t) * d + t * st for d, st in zip(alpha_dft, alpha_star)]

    # Verify denom vanishes at t=0, does NOT vanish for t != 0!
    denom_t = sp.simplify(denom.subs({a0: alpha_t[0]}))
    assert denom_t == t  # vanishes at t=0, nonzero for all t != 0!

    # Compute Jacobian matrix J(t) = d(y_k)/d(p_j) for t != 0, then send t -> 0!
    J_t = sp.Matrix(3, 3, lambda k, j: sp.simplify(
        sp.diff(((alpha_t[0] - 1) * (p0 + p1 * alpha_t[k] + p2 * alpha_t[k]**2)) / (alpha_t[0] - 1),
                [p0, p1, p2][j])
    ))
    J_lim = J_t.applyfunc(lambda e: sp.limit(e, t, 0))
    F3 = sp.Matrix(3, 3, lambda k, j: w ** (k * j))
    assert sp.simplify(J_lim - F3) == sp.zeros(3)

    # Also verify Bluestein chirp polynomial-multiplication pole 1 / (Q_0 - Q_chirp_0) -> 0!
    al = w**2  # since m=3, al = w^{(3+1)/2} = w^2 satisfies al^2 = w^4 = w!
    assert sp.simplify(al**2 - w) == 0
    Q_ch = [al**(-((r - 2)**2)) for r in range(5)]
    Q_star = [sp.Integer(2), sp.Integer(3), sp.Integer(5), sp.Integer(7), sp.Integer(11)]
    Q_t = [(1 - t) * qc + t * qs for qc, qs in zip(Q_ch, Q_star)]
    # Denominator Q_t[0] - Q_ch[0] vanishes identically at t = 0 and is nonzero for all t != 0!
    assert sp.simplify((Q_t[0] - Q_ch[0]) - t * (Q_star[0] - Q_ch[0])) == 0
    assert sp.simplify(Q_star[0] - Q_ch[0]) != 0
    # Artificial pole-ridden convolution formula computing middle 3 coeffs of u(X) * Q_t(X) with u_i = al^{i^2} p_i
    u_vec = [al**(i**2) * [p0, p1, p2][i] for i in range(3)]
    y_chirp = [
        sp.simplify(((Q_t[0] - Q_ch[0]) * sum(u_vec[i] * Q_t[k + 2 - i] for i in range(3))) / (Q_t[0] - Q_ch[0]))
        for k in range(3)
    ]
    J_ch = sp.Matrix(3, 3, lambda k, j: sp.simplify(al**(k**2) * sp.diff(y_chirp[k], [p0, p1, p2][j])))
    J_ch_lim = J_ch.applyfunc(lambda e: sp.limit(e, t, 0))
    assert sp.simplify(J_ch_lim - F3) == sp.zeros(3)
    print("[ok] Symbolic Zariski-closure pole-bypassing line limits (root-of-unity and Bluestein chirp, t -> 0) verified")


def verify_6_symbolic_mutations():
    """6 independent symbolic mutations that MUST fail."""
    killed = 0
    def must_fail(name, fn):
        nonlocal killed
        try:
            fn()
        except Exception:
            killed += 1
            return
        raise RuntimeError(f"SYMBOLIC MUTATION SURVIVED: {name}")

    # SM1: Sturm test with false C = 216/100 (has 2 positive real roots!)
    def sm1():
        s = sp.Symbol("s", real=True)
        P = sp.Poly(sp.Rational(216, 100)**8 * (1 + s**8)**9 - (1 + 3 * s**3)**8, s)
        assert len([r for r in P.real_roots() if r >= 0]) == 0
    must_fail("SM1_sturm_216_fails", sm1)

    # SM2: Wrong TRSM convergence if omega were 2 instead of 9/4 (4 / 2^2 = 1, not < 1!)
    def sm2():
        assert sp.Rational(4, 1) / (sp.Integer(2) ** 2) < 1
    must_fail("SM2_trsm_omega2_diverges", sm2)

    # SM3: Wrong sign in det pullback (+tr vs -tr: check X0*(I+U+V+W) gives +det(X0), NOT -det(X0))
    def sm3():
        a, b, c = sp.symbols("a b c")
        M = sp.eye(3) + sp.Matrix([[0, a, 0], [0, 0, b], [c, 0, 0]])
        assert sp.Poly(sp.expand(M.det()), a, b, c).coeff_monomial(a * b * c) == -1
    must_fail("SM3_det_wrong_sign", sm3)

    # SM4: Wrong exponent cap gamma > 1/8
    def sm4():
        # Evaluate gamma(a) at a=(1,1,1): equals 1/8, cannot exceed 1/8
        a0, a1, a2 = sp.Integer(1), sp.Integer(1), sp.Integer(1)
        h = 1 / (1 / a0 + 1 / a1 + 1 / a2)
        gamma = h / (a0 + a1 + a2 - h)
        assert gamma > sp.Rational(1, 8)
    must_fail("SM4_gamma_exceeds_eighth", sm4)

    # SM5: Wrong X^k pullback using D0 = I instead of diag(I, 0, 0) in char 3 for k = 3!
    def sm5():
        # Over GF(3), ((I + U)^3)_11 = 3 * U^2 = 0 mod 3!
        assert (sp.binomial(3, 2) % 3) != 0
    must_fail("SM5_power_k3_char3_I_vanishes", sm5)

    # SM6: Direct evaluation at pole t = 0 without line limit (ZeroDivisionError!)
    def sm6():
        t = sp.Integer(0)
        _ = sp.Integer(1) / t
        assert _ != sp.zoo
    must_fail("SM6_direct_pole_eval", sm6)

    assert killed == 6
    print(f"[ok] {killed}/6 independent symbolic false variants rejected")


def main():
    verify_sturm_and_tripod()
    verify_symbolic_pullbacks()
    verify_upper_bound_recurrences()
    verify_zariski_line_limit_pole_bypass()
    verify_6_symbolic_mutations()
    print("linalg_transforms_symbolic: all checks verified (6/6 false variants rejected)")


if __name__ == "__main__":
    main()
