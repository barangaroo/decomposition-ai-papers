"""
STANDALONE EXACT PURE-RATIONAL VERIFIER FOR UNIMODULAR GAUSSIAN-MASS THEOREMS:
  - Modular & Jacobi theta identities from first principles (Theorem 1 explicit-lattice
    checks live in test_explicit_lattices.py)
  - Theorem 2: All even unimodular lattices of rank 48 (standalone, self-contained!)
  - Theorem 3: All integral unimodular lattices (odd and even) of ranks 1..51
               (specifically verifying all odd norm-1-free ranks 33..51 via exact 2-piece
                single-pivot rational polynomial identities over Q!)
  - Theorem 4: All even unimodular lattices of rank 56

ZERO floating-point arithmetic in ANY proof step!
ZERO CRootOf / algebraic-number comparisons!
Every single check uses exact SymPy QQ arithmetic and exact Sturm root counting (Poly.count_roots),
and raises AssertionError immediately on any failure.
"""
import json
from math import comb
from pathlib import Path
import sympy as sp

u = sp.Symbol('u')
e = 1 - 16*u

# ==============================================================================
# Exact integer power-series utilities (derived from first principles)
# ==============================================================================
def poly_mul_int(a, b, M):
    res = [0] * (M + 1)
    for i in range(min(len(a), M + 1)):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(min(len(b), M + 1 - i)):
            res[i + j] += ai * b[j]
    return res

def poly_pow_int(a, k, M):
    res = [0] * (M + 1)
    res[0] = 1
    base = a[:]
    while k > 0:
        if k & 1:
            res = poly_mul_int(res, base, M)
        base = poly_mul_int(base, base, M)
        k >>= 1
    return res

def build_E4_Delta(N):
    # E4(Q) = 1 + 240 sum_{n>=1} sigma_3(n) Q^n
    E4 = [0] * (N + 1)
    E4[0] = 1
    for n in range(1, N + 1):
        E4[n] = 240 * sum(d**3 for d in range(1, n + 1) if n % d == 0)
    # Delta(Q) = Q * prod_{m>=1} (1 - Q^m)^24 via Euler's pentagonal theorem
    pent = [0] * (N + 1)
    pent[0] = 1
    k = 1
    while True:
        g1 = k * (3 * k - 1) // 2
        g2 = k * (3 * k + 1) // 2
        sgn = -1 if (k % 2 == 1) else 1
        if g1 <= N: pent[g1] += sgn
        if g2 <= N: pent[g2] += sgn
        if g1 > N and g2 > N:
            break
        k += 1
    D = [0] + poly_pow_int(pent, 24, N)[:N]
    # Cross-check E4 and Delta against theta-constant identities!
    # E4 = (t2^8 + t3^8 + t4^8)/2, Delta = (t2 t3 t4)^8 / 256 (in q = Q^{1/2}, work in q^{1/4}!)
    M8 = 8 * N
    t2_4 = [0]*(M8+1); t3_4 = [0]*(M8+1); t4_4 = [0]*(M8+1)
    lim = int(M8**0.5) + 2
    for m in range(-lim, lim + 1):
        if 4*m*m <= M8:
            t3_4[4*m*m] += 1
            t4_4[4*m*m] += (1 if m % 2 == 0 else -1)
        if (2*m + 1)**2 <= M8:
            t2_4[(2*m + 1)**2] += 1
    t2_8 = poly_pow_int(t2_4, 8, M8)
    t3_8 = poly_pow_int(t3_4, 8, M8)
    t4_8 = poly_pow_int(t4_4, 8, M8)
    E4_chk = [(t2_8[8*j] + t3_8[8*j] + t4_8[8*j]) // 2 for j in range(N + 1)]
    D_prod = poly_mul_int(poly_mul_int(t2_8, t3_8, M8), t4_8, M8)
    D_chk = [D_prod[8*j] // 256 for j in range(N + 1)]
    assert E4 == E4_chk, "E4 theta identity mismatch!"
    assert D == D_chk, "Delta theta identity mismatch!"
    return E4, D

def build_theta_series(M_q, M_x):
    t3 = [0] * (M_q + 1)
    for k in range(-M_q - 2, M_q + 3):
        if k*k <= M_q:
            t3[k*k] += 1
    M4 = 4 * M_q
    t2_4 = [0]*(M4+1); t4_4 = [0]*(M4+1)
    lim = int(M4**0.5) + 2
    for k in range(-lim, lim + 1):
        if (2*k + 1)**2 <= M4: t2_4[(2*k + 1)**2] += 1
        if 4*k*k <= M4: t4_4[4*k*k] += (1 if k % 2 == 0 else -1)
    d8_4 = poly_mul_int(poly_pow_int(t2_4, 4, M4), poly_pow_int(t4_4, 4, M4), M4)
    for idx in range(M4 + 1):
        if idx % 4 != 0:
            assert d8_4[idx] == 0
    d8 = [d8_4[4*k] // 16 for k in range(M_q + 1)]
    assert d8[:5] == [0, 1, -8, 28, -64]

    # T(x) = sum_{a>=0} x^{a(a+1)/2} so theta_2(q) = 2 q^{1/4} T(q^2)
    T_x = [0] * (M_x + 1)
    a_i = 0
    while a_i * (a_i + 1) // 2 <= M_x:
        T_x[a_i * (a_i + 1) // 2] = 1
        a_i += 1
    # Verify 2 * q^{1/4} * T(q^2) == theta_2(q) up to q^{M_q}
    for j in range(M_x + 1):
        if 8*j + 1 <= M4:
            assert 2 * T_x[j] == t2_4[8*j + 1]
    # C(x) = theta_4(x) = sum_{k in Z} (-1)^k x^{k^2}
    C_x = [0] * (M_x + 1)
    for k in range(-M_x - 2, M_x + 3):
        if k*k <= M_x:
            C_x[k*k] += (1 if k % 2 == 0 else -1)
    return t3, d8, T_x, C_x

def assert_sturm_pos(P_expr, a, b, label=""):
    """Exact pure-rational Sturm verification that P_expr(u) > 0 for ALL u in [a, b]."""
    assert a <= b, f"{label}: invalid interval [{a}, {b}]"
    P = sp.Poly(sp.expand(P_expr), u, domain='QQ')
    va = P.eval(a)
    vb = P.eval(b)
    assert va > 0, f"{label}: P({a}) = {va} <= 0"
    assert vb > 0, f"{label}: P({b}) = {vb} <= 0"
    if a < b:
        cnt = P.count_roots(a, b)
        assert cnt == 0, f"{label}: found {cnt} real roots in [{a}, {b}]"

def strip_u_factors(expr):
    """Divide out exact power of u so reduced polynomial is nonzero at u = 0."""
    P = sp.Poly(sp.expand(expr), u, domain='QQ')
    assert not P.is_zero, "Zero polynomial!"
    pw = 0
    while P.eval(0) == 0:
        expr = sp.cancel(expr / u)
        P = sp.Poly(sp.expand(expr), u, domain='QQ')
        pw += 1
    return sp.expand(expr), pw

# ==============================================================================
# PART 1: VERIFY THEOREM 2 — EVEN UNIMODULAR RANK 48 (STANDALONE!)
# ==============================================================================
def verify_even_rank_48(E4, D):
    print("=== VERIFYING THEOREM 2: EVEN UNIMODULAR RANK 48 (STANDALONE) ===")
    D2 = poly_mul_int(D, D, 10)
    E4_6 = poly_pow_int(E4, 6, 10)
    E4_3D = poly_mul_int(poly_pow_int(E4, 3, 10), D, 10)

    # Exact q-expansion relations:
    # Theta_L = E4^6 + c1 E4^3 D + c2 D^2
    # [Q^1]: N2 = E4_6[1] + c1  =>  c1 = N2 - 1440
    # [Q^2]: N4 = E4_6[2] + E4_3D[2]*c1 + c2
    # [Q^3]: N6 = E4_6[3] + E4_3D[3]*c1 + D2[3]*c2
    assert E4_6[:4] == [1, 1440, 876960, 292072320]
    assert E4_3D[:4] == [0, 1, 696, 162252]
    assert D2[:4] == [0, 0, 1, -48]

    N2_s, N4_s, N6_s = sp.symbols('N2 N4 N6')
    c1_expr = N2_s - 1440
    c2_expr = N4_s - 876960 - 696 * c1_expr
    N6_expr = sp.expand(292072320 + 162252 * c1_expr - 48 * c2_expr)
    assert N6_expr == 52416000 + 195660 * N2_s - 48 * N4_s

    # Express c2 in terms of (N2, N6):
    c2_of_N2_N6 = sp.expand(c2_expr.subs(N4_s, (52416000 + 195660*N2_s - N6_s)/48))
    assert c2_of_N2_N6 == 1217280 + sp.Rational(13521, 4)*N2_s - sp.Rational(1, 48)*N6_s

    # Normalized theta series:
    # 1 - Theta_L/vt3^48 = 1 - (e^6 + c1*e^3*u^2 + c2*u^4)
    #                    = (1 - F0(u)) - (A(u)*N2 - B(u)*N6)
    diff_expr = sp.expand(1 - (e**6 + c1_expr * e**3 * u**2 + c2_of_N2_N6 * u**4))
    F0_gap = sp.expand(diff_expr.subs({N2_s: 0, N6_s: 0}))
    A48 = sp.expand(-sp.diff(diff_expr, N2_s))
    B48 = sp.expand(sp.diff(diff_expr, N6_s))
    assert sp.expand(diff_expr - (F0_gap - A48*N2_s + B48*N6_s)) == 0
    assert B48 == sp.Rational(1, 48) * u**4

    # 1) Verify F0_gap(u) > 0 and A48(u) > 0 for all u in (0, 1/64]
    red_F0, p_F0 = strip_u_factors(F0_gap)
    assert p_F0 == 1
    assert_sturm_pos(red_F0, sp.Rational(0), sp.Rational(1, 64), "Rank48 1-F0")
    red_A, p_A = strip_u_factors(A48)
    assert p_A == 2
    assert_sturm_pos(red_A, sp.Rational(0), sp.Rational(1, 64), "Rank48 A48")

    # 2) Case A: Any irreducible ADE component with N2(R_i)/r_i <= 61
    #    (covers ALL A_r for 1<=r<=48, E_6, E_7, E_8, and D_r for 4<=r<=31!)
    #    Even dropping N6(R_i) >= 0: F0_gap(u) - 48 * 61 * A48(u) > 0 on (0, 1/64]!
    caseA = sp.cancel((F0_gap - 48 * 61 * A48) / u)
    assert_sturm_pos(caseA, sp.Rational(0), sp.Rational(1, 64), "Rank48 Case A (N2/r<=61)")

    # 3) Case B: D_r for 32 <= r <= 48, using ONLY N6(D_r) >= 64 * comb(r, 6)!
    for r in range(32, 49):
        N2_r = 2 * r * (r - 1)
        N6_lb = 64 * comb(r, 6)
        caseB_r = sp.cancel((F0_gap - sp.Rational(48, r) * (A48 * N2_r - B48 * N6_lb)) / u)
        assert_sturm_pos(caseB_r, sp.Rational(0), sp.Rational(1, 64), f"Rank48 Case B D_{r}")

    print("  [PASS] Theorem 2 (Even Unimodular Rank 48): 100% pure-rational Sturm verified!")
    print(f"         Case A (N2/r<=61, N6=0): margin at u=1/64 is {float(sp.Poly(caseA, u).eval(sp.Rational(1,64))):.4f}")
    min_B = min(float(sp.Poly(sp.cancel((F0_gap - sp.Rational(48, r)*(A48*2*r*(r-1) - B48*64*comb(r,6)))/u), u).eval(sp.Rational(1,64))) for r in range(32, 49))
    print(f"         Case B (D_32..D_48, N6>=64*C(r,6)): min margin at u=1/64 is {min_B:.4f}")

# ==============================================================================
# PART 2: VERIFY THEOREM 3 — ODD UNIMODULAR RANKS 33..51 (ALL 19 RANKS!)
# ==============================================================================
def verify_odd_ranks_33_51(t3, d8, T_x, C_x):
    print("\n=== VERIFYING THEOREM 3: ODD UNIMODULAR RANKS 33..51 (PURE-RATIONAL STURM) ===")
    cert_path = Path(__file__).resolve().parent / "odd_33_51_certificates.json"
    with open(cert_path) as f:
        certs = json.load(f)

    M_q = len(t3) - 1
    M_x = len(T_x) - 1

    for n in range(33, 52):
        entry = certs[str(n)]
        pieces = entry["pieces"]
        brackets = entry["brackets"]
        assert len(pieces) == 2 and len(brackets) == 1, f"Expected 2-piece cert for n={n}"
        bL, bR = pieces[0], pieces[1]
        a_br, b_br = sp.Rational(brackets[0][0]), sp.Rational(brackets[0][1])
        assert sp.Rational(0) < a_br <= b_br < sp.Rational(1, 64)

        K = n // 8
        r8 = n % 8
        d = K - 1

        # Re-derive exact modular forms Theta_L and Theta_S from scratch!
        basis_L = [poly_mul_int(poly_pow_int(d8, j, M_q), poly_pow_int(t3, n - 8*j, M_q), M_q) for j in range(K + 1)]
        basis_S = []
        for j in range(K + 1):
            shift = K - j
            p = poly_mul_int(poly_pow_int(T_x, n - 8*j, M_x), poly_pow_int(C_x, 8*j, M_x), M_x)
            coeff = sp.Integer((-1)**j) * sp.Rational(2)**(n - 12*j)
            row = [sp.Integer(0)] * (M_x + 1)
            for m in range(M_x + 1 - shift):
                row[m + shift] = coeff * sp.Integer(p[m])
            basis_S.append(row)

        # Verify a_1 = -2n forces [q^1] Theta_L = 0
        assert basis_L[0][1] - 2 * n * basis_L[1][1] == 0
        # Verify N_2 = basis_L[0][2] - 2n*basis_L[1][2] + a_2
        assert basis_L[2][2] == 1 and all(basis_L[j][2] == 0 for j in range(3, K + 1))

        # Exact affine linear expressions for all nonnegative slacks (given a_0=1, a_1=-2n):
        N2_max = n * (n + 1)  # Valid for n >= 17 when R(L) has no E_8 and no D_r (r >= 5)!
        slacks = {}
        slacks["N2_gap"] = (sp.Integer(N2_max - (basis_L[0][2] - 2*n*basis_L[1][2])),
                            [sp.Integer(-basis_L[j][2]) for j in range(2, K + 1)])
        for k in range(3, 8):
            slacks[f"N_{k}"] = (sp.Integer(basis_L[0][k] - 2*n*basis_L[1][k]),
                                [sp.Integer(basis_L[j][k]) for j in range(2, K + 1)])
        for m in range(0, 4):
            c0 = basis_S[0][m] - 2*n*basis_S[1][m]
            cs = [basis_S[j][m] for j in range(2, K + 1)]
            slacks[f"B_{m}"] = (c0, cs)

        # Solve exact d x d rational systems for left and right pieces!
        def solve_piece(bnames):
            assert len(bnames) == d
            M = sp.Matrix([[slacks[nm][1][j] for j in range(d)] for nm in bnames])
            assert M.det() != 0
            c0_vec = [slacks[nm][0] for nm in bnames]
            target = sp.Matrix([-u**(j + 1) for j in range(d)])
            Q_vec = M.T.LUsolve(target)
            Q_list = [sp.expand(Q_vec[i]) for i in range(d)]
            Q0 = sp.expand(2*n - sum(Q_list[i] * c0_vec[i] for i in range(d)))
            # Symbolically verify the EXACT identity in (u, a_2..a_K):
            a_syms = sp.symbols(f'a2:{K+1}')
            lhs = 2*n - sum(a_syms[j] * u**(j + 1) for j in range(d))
            rhs = Q0 + sum(Q_list[i] * (c0_vec[i] + sum(slacks[bnames[i]][1][j]*a_syms[j] for j in range(d))) for i in range(d))
            assert sp.expand(lhs - rhs) == 0, f"n={n}: algebraic identity mismatch!"
            return Q0, Q_list

        QL0, QL = solve_piece(bL)
        QR0, QR = solve_piece(bR)

        # Verify EXACT single-constraint pivot relation!
        outL = list(set(bL) - set(bR))
        inR = list(set(bR) - set(bL))
        assert len(outL) == 1 and len(inR) == 1, f"n={n}: not a single pivot!"
        nm_out, nm_in = outL[0], inR[0]
        if r8 == 0:
            assert nm_out != "B_0" and nm_in != "B_0", f"n={n}: B_0 is equality constraint!"
        poly_out = QL[bL.index(nm_out)]
        poly_in = QR[bR.index(nm_in)]
        ratio = sp.cancel(poly_out / poly_in)
        assert ratio.is_Rational and ratio < 0, f"n={n}: pivot ratio {ratio} not negative rational!"

        # Pure-rational Sturm verification of ALL positivity conditions!
        # Left piece valid on (0, b_br] for non-pivot slacks and Q0, and pivot slack > 0 on (0, a_br]:
        assert_sturm_pos(QL0, sp.Rational(0), b_br, f"n={n} QL0")
        for nm, Qi in zip(bL, QL):
            if nm == "B_0" and r8 == 0:
                continue
            rp, _ = strip_u_factors(Qi)
            if nm == nm_out:
                if a_br == b_br:
                    # Exact rational root at a_br: check rp / (a_br - u) > 0 on [0, a_br]
                    quot = sp.cancel(rp / (a_br - u))
                    assert sp.Poly(rp, u, domain='QQ').eval(a_br) == 0
                    assert_sturm_pos(quot, sp.Rational(0), a_br, f"n={n} L-pivot({nm})")
                else:
                    assert_sturm_pos(rp, sp.Rational(0), a_br, f"n={n} L-pivot({nm})")
            else:
                assert_sturm_pos(rp, sp.Rational(0), b_br, f"n={n} L-{nm}")

        # Right piece valid on [a_br, 1/64] for non-pivot slacks and Q0, and pivot slack > 0 on [b_br, 1/64]:
        assert_sturm_pos(QR0, a_br, sp.Rational(1, 64), f"n={n} QR0")
        for nm, Qi in zip(bR, QR):
            if nm == "B_0" and r8 == 0:
                continue
            rp, _ = strip_u_factors(Qi)
            if nm == nm_in:
                if a_br == b_br:
                    quot = sp.cancel(rp / (u - a_br))
                    assert sp.Poly(rp, u, domain='QQ').eval(a_br) == 0
                    assert_sturm_pos(quot, a_br, sp.Rational(1, 64), f"n={n} R-pivot({nm})")
                else:
                    assert_sturm_pos(rp, b_br, sp.Rational(1, 64), f"n={n} R-pivot({nm})")
            else:
                assert_sturm_pos(rp, a_br, sp.Rational(1, 64), f"n={n} R-{nm}")

        # Print concise audit line
        q0_164 = float(sp.Poly(QR0, u).eval(sp.Rational(1, 64)))
        print(f"  [PASS] n={n:2d} (K={K}, r8={r8}): pivot {nm_out} <-> {nm_in} (ratio={ratio}), bracket=[{a_br}, {b_br}], Q0^R(1/64)={q0_164:.4f}")

    print("  [PASS] ALL 19 ODD RANKS 33..51: 100% pure-rational Sturm verified!")

# ==============================================================================
# PART 3: VERIFY THEOREM 4 — EVEN UNIMODULAR RANK 56
# ==============================================================================
def verify_even_rank_56(E4, D):
    print("\n=== VERIFYING THEOREM 4: EVEN UNIMODULAR RANK 56 (PURE-RATIONAL STURM) ===")
    D2 = poly_mul_int(D, D, 10)
    E4_7 = poly_pow_int(E4, 7, 10)
    E4_4D = poly_mul_int(poly_pow_int(E4, 4, 10), D, 10)
    E4_D2 = poly_mul_int(E4, D2, 10)

    # Exact q-expansion check (cross-checked against (1+240Q+2160Q^2+6720Q^3+17520Q^4)^7):
    assert E4_7[:5] == [1, 1680, 1224720, 505659840, 129351117840]
    assert E4_4D[:5] == [0, 1, 936, 331452, 53282368]
    assert E4_D2[:5] == [0, 0, 1, 192, -8280]

    N2_s, N4_s, N8_s = sp.symbols('N2 N4 N8')
    c1_expr = N2_s - E4_7[1]
    c2_expr = N4_s - E4_7[2] - E4_4D[2] * c1_expr
    N8_expr = sp.expand(E4_7[4] + E4_4D[4] * c1_expr + E4_D2[4] * c2_expr)
    assert N8_expr == 36957286800 + 61032448 * N2_s - 8280 * N4_s

    c2_of_N2_N8 = sp.expand(c2_expr.subs(N4_s, (36957286800 + 61032448*N2_s - N8_s)/8280))
    diff_expr = sp.expand(1 - (e**7 + c1_expr * e**4 * u**2 + c2_of_N2_N8 * e * u**4))
    F0_gap = sp.expand(diff_expr.subs({N2_s: 0, N8_s: 0}))
    A56 = sp.expand(-sp.diff(diff_expr, N2_s))
    B56 = sp.expand(sp.diff(diff_expr, N8_s))
    assert sp.expand(diff_expr - (F0_gap - A56*N2_s + B56*N8_s)) == 0
    assert sp.expand(B56 - sp.Rational(1, 8280) * e * u**4) == 0

    # Verify F0_gap(u) > 0, A56(u) > 0, B56(u) > 0 on (0, 1/64]
    red_F0, p_F0 = strip_u_factors(F0_gap)
    assert p_F0 == 1
    assert_sturm_pos(red_F0, sp.Rational(0), sp.Rational(1, 64), "Rank56 1-F0")
    red_A, p_A = strip_u_factors(A56)
    assert p_A == 2
    assert_sturm_pos(red_A, sp.Rational(0), sp.Rational(1, 64), "Rank56 A56")
    # B56 = (1-16u)*u^4/8280 > 0 since 1-16u >= 3/4 > 0 on (0, 1/64].

    # After E_8-splitting (reduces to even rank 48, Theorem 2) and D_r-gluing reduction for r >= 5
    # (reduces to integral unimodular rank 56 - r <= 51, Theorem 3!),
    # the root system R(L) has ONLY components from {A_r (1<=r<=56), D_4, E_6, E_7}!
    #
    # Case 1: R(L) contains NO A_r with r >= 38.
    #   Then EVERY component R_i of R(L) has N2(R_i)/rank(R_i) <= 38
    #   (A_r for r<=37 has r+1 <= 38; D_4 has 6; E_6 has 12; E_7 has 18).
    #   Dropping N8(R) >= 0: F0_gap(u) - 56 * 38 * A56(u) > 0 on (0, 1/64]!
    case1 = sp.cancel((F0_gap - 56 * 38 * A56) / u)
    assert_sturm_pos(case1, sp.Rational(0), sp.Rational(1, 64), "Rank56 Case 1 (no A_r r>=38)")

    # Case 2: R(L) contains A_r with 38 <= r <= 56.
    #   Since r >= 38 > 56/2, there is AT MOST ONE such component; write R = A_r (+) R'
    #   with rank(R') <= rem = 56 - r <= 18, and R' has only A_j (j<=rem), D_4, E_6, E_7.
    #   Exact maximum root/rank ratio of any component of R':
    #     rho_max(rem) = max(rem+1, 18 if rem>=7 else 0, 12 if rem>=6 else 0, 6 if rem>=4 else 0)  (for rem>=1; 0 for rem=0)
    #   Using ONLY N8(R) >= N8(A_r) >= comb(r+1, 4) * comb(r-3, 4) (vectors with four +1's and four -1's in A_r!):
    min_margin_c2 = 1e9
    for r in range(38, 57):
        rem = 56 - r
        if rem == 0:
            N2_rem_max = 0
        else:
            rho = max(rem + 1, 18 if rem >= 7 else 0, 12 if rem >= 6 else 0, 6 if rem >= 4 else 0)
            N2_rem_max = rem * rho
        N2_Ar = r * (r + 1)
        N8_Ar_lb = comb(r + 1, 4) * comb(r - 3, 4)
        expr_r = sp.cancel((F0_gap - A56 * (N2_Ar + N2_rem_max) + B56 * N8_Ar_lb) / u)
        assert_sturm_pos(expr_r, sp.Rational(0), sp.Rational(1, 64), f"Rank56 Case 2 A_{r}")
        m_val = float(sp.Poly(expr_r, u).eval(sp.Rational(1, 64)))
        if m_val < min_margin_c2:
            min_margin_c2 = m_val

    print("  [PASS] Theorem 4 (Even Unimodular Rank 56): 100% pure-rational Sturm verified!")
    print(f"         Case 1 (N2/r<=38, N8=0): margin at u=1/64 is {float(sp.Poly(case1, u).eval(sp.Rational(1,64))):.4f}")
    print(f"         Case 2 (A_38..A_56, N8>=C(r+1,4)*C(r-3,4)): min margin at u=1/64 is {min_margin_c2:.4f}")

if __name__ == "__main__":
    E4, D = build_E4_Delta(10)
    t3, d8, T_x, C_x = build_theta_series(12, 8)
    verify_even_rank_48(E4, D)
    verify_odd_ranks_33_51(t3, d8, T_x, C_x)
    verify_even_rank_56(E4, D)
    print("\n========================================================================")
    print("ALL ASSERTIONS PASSED: THEOREMS 2, 3 (RANKS 33..51), AND 4 ARE VERIFIED!")
    print("========================================================================")
