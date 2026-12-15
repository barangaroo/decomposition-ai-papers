#!/usr/bin/env python3
"""
Independent Exact Verifier #1 (SymPy exact rational, symbolic, and cyclotomic algebra)
for Minimal-Depth Diagonal-Circulant and Diagonal-DFT Matrix Factorizations (Theorems 1, 3, 4, 5).

Zero floating-point tolerances in all exact assertions.
Includes five adversarial tamper tests that must trigger failures.
"""
import time
import sympy as sp


def shift_mat(N, r=1):
    M = sp.zeros(N, N)
    for i in range(N):
        M[(i + r) % N, i] = 1
    return M


def diag_mat(v):
    return sp.diag(*v)


def circ_mat(c):
    N = len(c)
    return sp.Matrix(N, N, lambda i, j: c[(i - j) % N])


def build_actual_jacobian_Q(N, eps_val, T_val, S_val, start_type="D", num_factors=None):
    """Build the exact right-translated differential of B_1 ... B_L over Q at the Theorem 1 basepoint."""
    if num_factors is None:
        num_factors = N + 1
    c = (N + 1) // 2
    q = N // 2
    if N == 2:
        Deltas = [[sp.Integer(1), sp.Integer(2)]]
    elif N == 3:
        if start_type == "D":
            Deltas = [[sp.Integer(1), sp.Integer(1), sp.Integer(1)],
                      [sp.Integer(1), sp.Integer(2), sp.Integer(3)]]
        else:
            Deltas = [[sp.Integer(1), sp.Integer(2), sp.Integer(5)],
                      [sp.Integer(1), sp.Integer(4), sp.Integer(15)]]
    else:
        Deltas = []
        for m in range(c):
            vec = [sp.Integer(1)] * N
            vec[2 * m] = T_val * S_val
            if m < q:
                vec[2 * m + 1] = S_val
            Deltas.append(vec)
    Ds = [Deltas[0]]
    for m in range(1, len(Deltas)):
        Ds.append([Deltas[m][i] / Deltas[m - 1][i] for i in range(N)])
    while len(Ds) < num_factors:
        Ds.append([sp.Integer(1)] * N)

    C = circ_mat([1 + eps_val] + [eps_val] * (N - 1))
    alpha = eps_val / (1 + N * eps_val)
    Cinv = circ_mat([1 - alpha] + [-alpha] * (N - 1))
    assert sp.simplify(C * Cinv - sp.eye(N)) == sp.zeros(N, N)

    D_full = [diag_mat([1 if i == r else 0 for i in range(N)]) for r in range(N)]
    # Omit a_m = 0 for small N (matching standard basis)
    D_zero = [diag_mat([1 if i == r else 0 for i in range(N)]) for r in range(1, N)]
    C_full = [shift_mat(N, r) for r in range(N)]
    C_zero = [shift_mat(N, r) for r in range(1, N)]

    P = sp.eye(N)
    Pinv = sp.eye(N)
    cols = []
    d_idx = 0
    for k in range(num_factors):
        is_D = (k % 2 == 0) if start_type == "D" else (k % 2 == 1)
        if k == 0:
            basis = D_full if is_D else C_full
        else:
            basis = D_zero if is_D else C_zero
        for H in basis:
            M = P * H * Pinv
            cols.append([M[i, j] for i in range(N) for j in range(N)])
        if k < num_factors - 1:
            if is_D:
                dk = Ds[d_idx]
                d_idx += 1
                Bk = diag_mat(dk)
                Bkinv = diag_mat([1 / x for x in dk])
            else:
                Bk, Bkinv = C, Cinv
            P = P * Bk
            Pinv = Bkinv * Pinv
    return sp.Matrix(cols).T


def czero(M):
    return M.applyfunc(lambda e: sp.simplify(sp.expand(e.rewrite(sp.cos)))) == sp.zeros(*M.shape)


def check_theorem1_exact():
    print("[1/6] Checking Theorem 1 (generic minimal depth N+1 over GL_N) exact algebra...")
    # 1a. Explicit N=2 and symbolic 3-variable N=3 leading matrices M_2 and M_3(r0, r1, r2)
    # Standard lexicographic off-diagonal row ordering: (i, j) with i != j
    # N = 2: rows [(0,1), (1,0)], cols [v^(0,1), w^(0,1)] at Delta_0 = diag(1, 2), a_0 = 0
    M2 = sp.Matrix([[sp.Rational(1, 2), sp.Rational(1, 2)], [2, -2]])
    assert M2.det() == -2, f"det(M2) mismatch: {M2.det()}"

    # N = 3: rows [(0,1), (0,2), (1,0), (1,2), (2,0), (2,1)],
    #        cols [v^(0,1), v^(0,2), v^(1,1), v^(1,2), w^(0,1), w^(0,2)]
    #        at Delta_0 = I_3, Delta_1 = diag(r0, r1, r2), a_0 = 0
    r0, r1, r2 = sp.symbols("r0 r1 r2")
    off3 = [(i, j) for i in range(3) for j in range(3) if i != j]
    D0 = diag_mat([1, 1, 1])
    D1 = diag_mat([r0, r1, r2])
    D1inv = diag_mat([1 / r0, 1 / r1, 1 / r2])
    E0 = sp.ones(3, 3)
    cols3 = [
        D0 * shift_mat(3, 1) * D0,
        D0 * shift_mat(3, 2) * D0,
        D1 * shift_mat(3, 1) * D1inv,
        D1 * shift_mat(3, 2) * D1inv,
        E0 * diag_mat([0, 1, 0]) - diag_mat([0, 1, 0]) * E0,
        E0 * diag_mat([0, 0, 1]) - diag_mat([0, 0, 1]) * E0,
    ]
    M3 = sp.Matrix([[col[i, j] for col in cols3] for (i, j) in off3])
    expected_det_M3 = (
        -3 * (r2**2 - r0 * r1) * (r1**2 - r0 * r2) * (r0**2 - r1 * r2)
        / (r0**2 * r1**2 * r2**2)
    )
    assert sp.simplify(M3.det() - expected_det_M3) == 0, f"det(M3) symbolic mismatch: {sp.factor(M3.det())}"
    det_M3_123 = sp.simplify(M3.det().subs({r0: 1, r1: 2, r2: 3}))
    assert det_M3_123 == sp.Rational(35, 12), f"det(M3(1,2,3)) mismatch: {det_M3_123}"
    print("  N=2: det(M_2) = -2; N=3: symbolic det(M_3(r0,r1,r2)) exact, det(M_3(1,2,3)) = 35/12.")

    # Cross-check leading eps-order of actual product Jacobian at N=2, 3
    eps = sp.Symbol("eps")
    for N, exp_val in [(2, sp.Integer(-2)), (3, sp.Rational(35, 12))]:
        J = build_actual_jacobian_Q(N, eps, sp.Integer(1), sp.Integer(1), "D", N + 1)
        detJ = sp.cancel(J.det())
        num, den = sp.fraction(detJ)
        poly_n = sp.Poly(sp.expand(num), eps)
        low_deg = min(poly_n.monoms())[0]
        lead = sp.Rational(poly_n.nth(low_deg), den.subs(eps, 0))
        assert low_deg == (N // 2) * (N - 1), f"N={N}: unexpected eps-deg {low_deg}"
        assert abs(lead) == abs(exp_val), f"N={N}: expected |lead|={abs(exp_val)}, got {lead}"
        print(f"  N={N}: actual product leading eps^{low_deg} coeff of det(J) = {lead} (|lead| = {abs(exp_val)}).")

    # 1b. Exact actual-product Jacobian full rank over Q for N=2..6 (both start='D' and start='C')
    for N in [2, 3, 4, 5, 6]:
        for st in ["D", "C"]:
            J = build_actual_jacobian_Q(N, sp.Rational(1, 7), sp.Integer(11), sp.Integer(5), st, N + 1)
            rk = J.to_DM().to_field().rank()
            assert rk == N * N, f"Actual product rank failed at N={N} start={st}: {rk}/{N*N}"
        print(f"  N={N}: exact Q-rank of actual product dPsi_{{N+1}} (start D and C) = {N*N}/{N*N}.")

    # 1c. Exact symbolic Step 3 (S -> oo cancellation and Q_N = -N(J_q - I_q)) for N=4..10
    S = sp.Symbol("S")
    for N in range(4, 11):
        q = N // 2
        B = [2 * m + 1 for m in range(q)]
        idx = {}
        cnt = 0
        for i in B:
            for j in range(N):
                if j != i:
                    idx[(i, j)] = cnt
                    cnt += 1
        rows = []
        for m in range(q):
            a, b = 2 * m, 2 * m + 1
            z = [S if k == b else sp.Integer(1) for k in range(N)]
            for r in range(N):
                if r == a:
                    continue
                row = [sp.Integer(0)] * cnt
                for i in B:
                    if i != r:
                        row[idx[(i, r)]] += z[i] / z[r]
                if r in B:
                    for j in range(N):
                        if j != r and j != a:
                            row[idx[(r, j)]] -= z[r] / z[j]
                sh = (a - r) % N
                for i in B:
                    j = (i - sh) % N
                    if j != a:
                        row[idx[(i, j)]] -= z[i] / z[j]
                rows.append(row)
        W = sp.Matrix(rows)
        Q = sp.zeros(q, q)
        for m in range(q):
            a, b = 2 * m, 2 * m + 1
            r_to_row = {}
            pos = m * (N - 1)
            for r in range(N):
                if r != a:
                    r_to_row[r] = pos
                    pos += 1
            zeta = W.row(r_to_row[b])
            for t in range(1, N - 1):
                zeta = zeta + (1 + t) * W.row(r_to_row[(b + t) % N])
            for entry in zeta:
                if entry != 0:
                    num, den = sp.fraction(sp.cancel(entry))
                    assert sp.degree(num, S) <= sp.degree(den, S), f"O(S) did not cancel at N={N}, m={m}"
            for k in range(q):
                Q[m, k] = sp.limit(zeta[idx[(2 * k + 1, 2 * k)]], S, sp.oo)
        expected_Q = -N * (sp.ones(q, q) - sp.eye(q))
        assert Q == expected_Q, f"N={N}: Q mismatch"
        assert Q.det() == -(N**q) * (q - 1), f"N={N}: det(Q) mismatch"
    print("  N=4..10: exact symbolic O(S) cancellation and Q_N = -N(J_q - I_q), det = -N^q(q-1).")

    # 1d. Exact DFT-circulant intertwining for N=2, 3, 4
    for N in [2, 3, 4]:
        w = sp.exp(-2 * sp.pi * sp.I / N)
        F = sp.Matrix(N, N, lambda j, k: w**(j * k)) / sp.sqrt(N)
        J_rev = (F * F).applyfunc(lambda e: sp.simplify(sp.expand(e.rewrite(sp.cos))))
        assert czero(J_rev * J_rev - sp.eye(N))
        ds = sp.symbols(f"l0:{N}")
        C_sym = (F * diag_mat(ds) * F.H).applyfunc(lambda e: sp.simplify(sp.expand(e.rewrite(sp.cos))))
        for i in range(N):
            for j in range(N):
                assert sp.simplify(sp.expand((C_sym[i, j] - C_sym[(i - j) % N, 0]).rewrite(sp.cos))) == 0
    print("  N=2,3,4: exact DFT-circulant intertwining identities F^2 = P_rev and F D F^H circulant.")


def check_theorem3_exact():
    print("[2/6] Checking Theorem 3 (L_min(3, F_3) = 5) exact symbolic identities...")
    # 2a. Exact cube-root ray identity z_1 = r * w^k
    r = sp.Symbol("r", real=True, positive=True)
    w = sp.exp(2 * sp.pi * sp.I / 3)
    for k in [0, 1, 2]:
        z1 = r * w**k
        z2 = sp.simplify((sp.conjugate(z1) - z1**2) / (z1 * sp.conjugate(z1) - 1))
        z2_exp = -r / (r + 1) * w**(-k)
        assert sp.simplify(z2 - z2_exp) == 0, f"z2 ray formula failed for k={k}"
        expr = (-1) + (r / (r + 1))**2 - (r / (r + 1)) * (r - 1 / r)
        expected = -r * (r**2 + r + 1) / (r + 1)**2
        assert sp.simplify(expr - expected) == 0, "Ray cancellation identity failed"

    # 2b. Degenerate endpoint z1 = w^j, z2(y) = w^{-j}(-1/2 + i y)
    y = sp.Symbol("y", real=True)
    for j in [0, 1, 2]:
        z1 = w**j
        z2 = w**(-j) * (-sp.Rational(1, 2) + sp.I * y)
        circ_eq = sp.simplify(z1 + sp.conjugate(z1) * z2 + sp.conjugate(z2))
        assert circ_eq == 0, f"Degenerate circulant orthogonality failed at j={j}"
    print("  Exact ray cancellation and degenerate z1 = w^j line orthogonality confirmed.")

    # 2c. Exact Circulant-Modulus Rigidity assembly in U(3)
    r0, r1, r2, alpha, beta = sp.symbols("r0 r1 r2 alpha beta", real=True)
    phi2 = (-alpha - beta) / 3
    phi1 = -alpha - phi2
    c0, c1, c2 = r0, r1 * sp.exp(sp.I * phi1), r2 * sp.exp(sp.I * phi2)
    Cmid = sp.Matrix([[c0, c1, c2], [c2, c0, c1], [c1, c2, c0]])
    A1 = diag_mat([1, sp.exp(-sp.I * phi2), sp.exp(-sp.I * phi1)])
    A2 = diag_mat([1, sp.exp(-sp.I * phi1), sp.exp(-sp.I * phi2)])
    Mn = sp.simplify(A1 * Cmid * A2)
    assert sp.simplify(Mn[0, 0] - r0) == 0
    assert sp.simplify(Mn[0, 1] - r1) == 0
    assert sp.simplify(Mn[0, 2] - r2) == 0
    assert sp.simplify(Mn[1, 0] - r2) == 0
    assert sp.simplify(Mn[2, 0] - r1) == 0
    assert sp.simplify(Mn[1, 1] - r0 * sp.exp(sp.I * alpha)) == 0
    assert sp.simplify(Mn[2, 2] - r0 * sp.exp(sp.I * alpha)) == 0
    assert sp.simplify(Mn[1, 2] - r1 * sp.exp(sp.I * beta)) == 0
    assert sp.simplify(Mn[2, 1] - r2 * sp.exp(sp.I * (alpha - beta))) == 0

    # 2d. Exact symbolic 5-mask Fourier assembly matching the paper's formula verbatim
    # in the exact cyclotomic ring Q[w]/(w^2 + w + 1) (where w = exp(2*pi*i/3), F3 = [[1,1,1],[1,w^2,w],[1,w,w^2]]/sqrt(3)):
    # D5 = L (F3 C1^dagger F3^dagger), D4 = Lam1, D3 = J3 (F3 Cmid F3^dagger) J3,
    # D2 = J3 Lam2 J3, D1 = R  =>  D5 F3 D4 F3 D3 F3 D2 F3 D1 == L F3 (C1^dagger Lam1 Cmid Lam2) F3^dagger R
    w3 = sp.Symbol("w3")
    cyc3 = w3**2 + w3 + 1

    def red3(M):
        return M.applyfunc(lambda e: sp.rem(sp.expand(e), cyc3, w3))

    F3u = sp.Matrix([[1, 1, 1], [1, w3**2, w3], [1, w3, w3**2]])  # sqrt(3) * F3
    F3du = sp.Matrix([[1, 1, 1], [1, w3, w3**2], [1, w3**2, w3]])  # sqrt(3) * F3^dagger
    assert red3(F3u * F3du - 3 * sp.eye(3)) == sp.zeros(3, 3)
    J3 = sp.Matrix([[1, 0, 0], [0, 0, 1], [0, 1, 0]])
    assert red3(F3u * F3u - 3 * J3) == sp.zeros(3, 3)
    L_sym = diag_mat(sp.symbols("L0:3"))
    R_sym = diag_mat(sp.symbols("R0:3"))
    Lam1 = diag_mat(sp.symbols("p0:3"))
    Lam2 = diag_mat(sp.symbols("q0:3"))
    C1dag = circ_mat(sp.symbols("u0:3"))
    Cmid_sym = circ_mat(sp.symbols("v0:3"))
    # F3 C F3^dagger = (1/3) F3u C F3du
    D5_full = red3(L_sym * (F3u * C1dag * F3du) * sp.Rational(1, 3))
    D4_full = Lam1
    D3_full = red3(J3 * (F3u * Cmid_sym * F3du) * J3 * sp.Rational(1, 3))
    D2_full = J3 * Lam2 * J3
    D1_full = R_sym
    # Verify D5_full and D3_full are identically diagonal in Q[w3]/(w3^2+w3+1)
    for i in range(3):
        for j in range(3):
            if i != j:
                assert D5_full[i, j] == 0, f"D5 not diagonal at ({i},{j}): {D5_full[i, j]}"
                assert D3_full[i, j] == 0, f"D3 not diagonal at ({i},{j}): {D3_full[i, j]}"
    # Compare 9 * (D5 F3 D4 F3 D3 F3 D2 F3 D1) == 9 * (L F3 C1^dagger Lam1 Cmid Lam2 F3^dagger R)
    # Note: LHS has four F3 factors -> 9 * LHS = D5 F3u D4 F3u D3 F3u D2 F3u D1;
    # RHS has F3 and F3^dagger -> 9 * RHS = 3 * L F3u C1dag Lam1 Cmid Lam2 F3du R.
    lhs_full = red3(D5_full * F3u * D4_full * F3u * D3_full * F3u * D2_full * F3u * D1_full)
    rhs_full = red3(3 * L_sym * F3u * (C1dag * Lam1 * Cmid_sym * Lam2) * F3du * R_sym)
    assert red3(lhs_full - rhs_full) == sp.zeros(3, 3), "Full 5-mask assembly identity failed"
    print("  Exact Circulant-Modulus Rigidity and full symbolic 5-mask Fourier assembly confirmed.")

    # 2e. Exact Depth-4 lower bound at N=3: 1 - sqrt(2)/(3 sin(pi/6)) == (2 - sqrt(2))^2 / 6
    val3 = 1 - sp.sqrt(2) / (3 * sp.sin(sp.pi / 6))
    assert sp.simplify(val3 - (2 - sp.sqrt(2))**2 / 6) == 0
    assert sp.simplify(val3) > 0
    print(f"  Exact N=3 depth-4 Frobenius^2 lower bound = {sp.simplify(val3)} = (2-sqrt(2))^2/6 > 0.")


def check_theorem4a_exact():
    print("[3/6] Checking Theorem 4(a) (2-DFT pure-state ceiling in Q[z]/(z^(2N)+1))...")
    z = sp.Symbol("z")
    for N in [2, 3, 4, 5, 6, 7, 8, 9, 10, 12]:
        mod_poly = z**(2 * N) + 1

        def red(expr):
            p = sp.Poly(sp.expand(expr), z)
            return sp.rem(p.as_expr(), mod_poly, z)

        def inv_z(k):
            k = k % (4 * N)
            if k == 0:
                return sp.Integer(1)
            if k <= 2 * N:
                return -z**(2 * N - k) if k < 2 * N else sp.Integer(-1)
            return z**(4 * N - k)

        S0 = red(-z**(N + 1) * sum(z**(2 * j) for j in range(N)))
        S0_bar = red(-inv_z(N + 1) * sum(inv_z(2 * j) for j in range(N)))
        S1 = red(-z**(N + 1) * sum(inv_z(2 * j) for j in range(N)))
        S1_bar = red(-inv_z(N + 1) * sum(z**(2 * j) for j in range(N)))
        neg4sin2 = red((z - inv_z(1))**2)
        assert red(S0 * S0_bar * neg4sin2 + 4) == 0, f"N={N}: |S0|^2 cyclotomic check failed"
        assert red(S1 * S1_bar * neg4sin2 + 4) == 0, f"N={N}: |S1|^2 cyclotomic check failed"
        assert red(S0 - S0_bar) == 0, f"N={N}: S0 not real"
        assert red(S1 * inv_z(2 * N + 2) - S0) == 0, f"N={N}: S1 phase alignment failed"
    print("  N=2..10,12: exact cyclotomic Q[z]/(z^(2N)+1) attainment of 2/(N^2 sin^2(pi/(2N))).")


def check_theorem4b_exact():
    print("[4/6] Checking Theorem 4(b) (N=3 3-DFT pure-state universality identities)...")
    a0, a1, a2 = sp.symbols("a0 a1 a2", real=True, nonnegative=True)
    x2 = (a0 + a1 + a2)**2 / 3
    y2 = (a0**2 + a1**2 + a2**2 - a0 * a1 - a1 * a2 - a2 * a0) / 3
    assert sp.simplify(x2 + 2 * y2 - (a0**2 + a1**2 + a2**2)) == 0
    diff = sp.expand(4 * x2 - y2)
    assert sp.simplify(diff - (a0**2 + a1**2 + a2**2 + 3 * (a0 * a1 + a1 * a2 + a2 * a0))) == 0
    y, dlt = sp.symbols("y dlt", real=True, positive=True)
    x = y / 2 + dlt
    c_al = -y / (2 * x)
    s_al = sp.sqrt(4 * dlt * (y + dlt)) / (2 * x)
    ea = c_al + sp.I * s_al
    F3 = sp.Matrix(3, 3, lambda j, k: sp.exp(-2 * sp.pi * sp.I * j * k / 3)) / sp.sqrt(3)
    v = sp.Matrix([x, y * ea, y * ea])
    u = F3.H * v
    for k in range(3):
        mod2 = sp.simplify(sp.expand((u[k] * sp.conjugate(u[k])).rewrite(sp.cos)))
        assert sp.simplify(mod2 - (x**2 + 2 * y**2) / 3) == 0, f"3-DFT flat check failed at k={k}: {mod2}"
    print("  Exact N=3 identity 4x^2 - y^2 >= 1 and exact flat |F3^H v|^2 = (x^2+2y^2)/3 confirmed.")


def check_theorem5_exact():
    print("[5/6] Checking Theorem 5 (N=4 3-DFT pure-state universality identities)...")
    a0, a1, a2, a3 = sp.symbols("a0 a1 a2 a3", real=True, nonnegative=True)
    p, q, u, s = a0 + a2, a1 + a3, a0 - a2, a1 - a3
    I = sp.I
    F4d = sp.Rational(1, 2) * sp.Matrix([
        [1, 1, 1, 1],
        [1, I, -1, -I],
        [1, -1, 1, -1],
        [1, -I, -1, I],
    ])
    assert sp.simplify(F4d.H * F4d - sp.eye(4)) == sp.zeros(4, 4)
    w = sp.simplify(F4d * sp.Matrix([a0, a1, -a2, -a3]))
    assert sp.simplify(w[0] - (u + s) / 2) == 0
    assert sp.simplify(w[1] - (p + I * q) / 2) == 0
    assert sp.simplify(w[2] - (u - s) / 2) == 0
    assert sp.simplify(w[3] - (p - I * q) / 2) == 0
    norm_sq = a0**2 + a1**2 + a2**2 + a3**2
    assert sp.expand(p**2 + q**2 - (norm_sq + 2 * (a0 * a2 + a1 * a3))) == 0
    assert sp.expand((p**2 + q**2) - (u**2 - s**2) - (4 * a0 * a2 + 2 * a1**2 + 2 * a3**2)) == 0
    assert sp.expand((p**2 + q**2) - (s**2 - u**2) - (4 * a1 * a3 + 2 * a0**2 + 2 * a2**2)) == 0

    r0, r2, y, eta = sp.symbols("r0 r2 y eta", real=True, positive=True)
    v = sp.Matrix([r0, I * y * sp.exp(I * eta), r2, I * y * sp.exp(-I * eta)])
    u_vec = sp.simplify(F4d * v)
    subs_trig = {
        sp.cos(eta)**2: (1 - r0 * r2 / y**2) / 2,
        sp.sin(eta)**2: (1 + r0 * r2 / y**2) / 2,
    }
    for k in range(4):
        uk = sp.expand_complex(u_vec[k])
        mod2 = sp.trigsimp(sp.re(uk)**2 + sp.im(uk)**2)
        mod2_sub = sp.simplify(mod2.subs(subs_trig))
        assert sp.simplify(4 * mod2_sub - (r0**2 + r2**2 + 2 * y**2)) == 0
    print("  Exact N=4 half-period sign mask, inequality |u^2-s^2| <= p^2+q^2, and flat |F4^H v|^2 confirmed.")


def check_adversarial_tampers():
    print("[6/6] Running five adversarial tamper checks (each must detect corruption)...")
    # Tamper 1: Drop 1 factor (L = N instead of N + 1) at N = 4
    J_short = build_actual_jacobian_Q(4, sp.Rational(1, 7), sp.Integer(11), sp.Integer(5), "D", num_factors=4)
    rk_short = J_short.to_DM().to_field().rank()
    assert rk_short < 16, "Tamper 1 failed: N factors should not have rank N^2"
    print(f"  Tamper 1 caught: N=4 with L=4 factors has rank {rk_short}/16 < 16.")

    # Tamper 2: Clock matrix D = diag(1, w, w^2) at N=3 collapses rank
    w = sp.exp(2 * sp.pi * sp.I / 3)
    Z3, Z3inv = diag_mat([1, w, w**2]), diag_mat([1, w**2, w])
    C = circ_mat([sp.Rational(8, 7), sp.Rational(1, 7), sp.Rational(1, 7)])
    Cinv = C.inv()
    P, Pinv, cols = sp.eye(3), sp.eye(3), []
    D_full = [diag_mat([1 if i == r else 0 for i in range(3)]) for r in range(3)]
    C_full = [shift_mat(3, r) for r in range(3)]
    for k in range(4):
        for H in (D_full if k % 2 == 0 else C_full):
            M = sp.simplify(P * H * Pinv)
            cols.append([M[i, j] for i in range(3) for j in range(3)])
        if k < 3:
            Bk, Bkinv = (Z3, Z3inv) if k % 2 == 0 else (C, Cinv)
            P = sp.simplify(P * Bk)
            Pinv = sp.simplify(Bkinv * Pinv)
    rk_clock = sp.Matrix(cols).T.rank()
    assert rk_clock < 9, "Tamper 2 failed: clock matrix should drop rank"
    print(f"  Tamper 2 caught: N=3 clock matrix drops rank to {rk_clock}/9 < 9.")

    # Tamper 3: Perturb (1 + t) -> (2 + t) in Step 3 zeta^(0) at N = 4
    S = sp.Symbol("S")
    N, B = 4, [1, 3]
    idx = {(i, j): k for k, (i, j) in enumerate((i, j) for i in B for j in range(N) if j != i)}
    rows = []
    for r in [1, 2, 3]:
        row = [sp.Integer(0)] * 6
        z = [1, S, 1, 1]
        for i in B:
            if i != r:
                row[idx[(i, r)]] += z[i] / z[r]
        if r in B:
            for j in range(N):
                if j != r and j != 0:
                    row[idx[(r, j)]] -= z[r] / z[j]
        sh = (0 - r) % N
        for i in B:
            j = (i - sh) % N
            if j != 0:
                row[idx[(i, j)]] -= z[i] / z[j]
        rows.append(row)
    W0 = sp.Matrix(rows)
    zeta_bad = W0.row(0) + 3 * W0.row(1) + 4 * W0.row(2)
    caught = any(
        sp.degree(sp.fraction(sp.cancel(e))[0], S) > sp.degree(sp.fraction(sp.cancel(e))[1], S)
        for e in zeta_bad if e != 0
    )
    assert caught, "Tamper 3 failed: perturbed zeta should have uncanceled O(S) terms"
    print("  Tamper 3 caught: perturbed zeta coefficient leaves uncanceled O(S) terms.")

    # Tamper 4: Dropping J3 conjugation on D2 breaks 5-mask assembly
    F3 = sp.Matrix(3, 3, lambda j, k: sp.exp(-2 * sp.pi * sp.I * j * k / 3)) / sp.sqrt(3)
    J3 = sp.Matrix([[1, 0, 0], [0, 0, 1], [0, 1, 0]])
    L_m, R_m = diag_mat([1, 2, 3]), diag_mat([1, 5, 7])
    Lam1, Lam2 = diag_mat([1, 11, 13]), diag_mat([1, 17, 19])
    C1d, Cmid = circ_mat([2, 3, 5]), circ_mat([7, 11, 13])
    D5 = L_m * (F3 * C1d * F3.H)
    D3 = J3 * (F3 * Cmid * F3.H) * J3
    lhs_bad = D5 * F3 * Lam1 * F3 * D3 * F3 * Lam2 * F3 * R_m  # missing J3 on Lam2
    rhs_true = L_m * F3 * (C1d * Lam1 * Cmid * Lam2) * F3.H * R_m
    assert not czero(lhs_bad - rhs_true), "Tamper 4 failed: missing J3 should break 5-mask assembly"
    print("  Tamper 4 caught: omitting J3 conjugation on D2 breaks 5-mask assembly.")

    # Tamper 5: Flipping sign of cos(2*eta) in Theorem 5 breaks flatness
    r0, r2, y = sp.Rational(3, 5), sp.Rational(1, 5), sp.sqrt(sp.Rational(3, 10))
    I = sp.I
    F4d = sp.Rational(1, 2) * sp.Matrix([[1, 1, 1, 1], [1, I, -1, -I], [1, -1, 1, -1], [1, -I, -1, I]])
    eta = sp.Symbol("eta", real=True)
    v = sp.Matrix([r0, I * y * sp.exp(I * eta), r2, I * y * sp.exp(-I * eta)])
    u0 = sp.expand_complex((F4d * v)[0])
    mod2_0 = sp.trigsimp(sp.re(u0)**2 + sp.im(u0)**2)
    bad_val = sp.simplify(mod2_0.subs({sp.cos(eta)**2: (1 + r0 * r2 / y**2) / 2}))
    assert bad_val != sp.Rational(1, 4), "Tamper 5 failed: flipped cos(2*eta) sign should break flatness"
    print(f"  Tamper 5 caught: flipped cos(2*eta) sign gives |u_0|^2 = {bad_val} != 1/4.")


if __name__ == "__main__":
    t0 = time.perf_counter()
    check_theorem1_exact()
    check_theorem3_exact()
    check_theorem4a_exact()
    check_theorem4b_exact()
    check_theorem5_exact()
    check_adversarial_tampers()
    dt = time.perf_counter() - t0
    print(f"\nALL 6 SYMPY EXACT VERIFICATION SUITES + 5 ADVERSARIAL TAMPER CHECKS COMPLETED ({dt:.2f}s).")
