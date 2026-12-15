import numpy as np
from fractions import Fraction
from itertools import combinations, product

def exact_rank(M):
    A = [[Fraction(int(x)) for x in row] for row in M]
    m, n = len(A), len(A[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i; break
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        for i in range(r + 1, m):
            if A[i][c] != 0:
                fac = A[i][c] / pv
                for j in range(c, n):
                    A[i][j] -= fac * A[r][j]
        r += 1
    return r

def all_01_in_rowspan(M):
    # Find a d x d nonsingular submatrix B of M, enumerate all 2^d vectors in {0,1}^d on basis cols,
    # check if extension to all n cols is in {0,1}!
    n, m = M.shape
    # Exact RREF to find pivot rows and cols
    A = [[Fraction(int(x)) for x in row] for row in M]
    piv_cols = []
    piv_rows = []
    r = 0
    for c in range(m):
        piv = None
        for i in range(r, n):
            if A[i][c] != 0:
                piv = i; break
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        for j in range(c, m): A[r][j] /= pv
        for i in range(n):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                for j in range(c, m): A[i][j] -= fac * A[r][j]
        piv_cols.append(c)
        r += 1
    d = r
    # Find d independent rows using columns piv_cols
    sub = M[:, piv_cols]
    # RREF on sub.T
    B = [[Fraction(int(x)) for x in row] for row in sub.T]
    r2 = 0
    for c in range(n):
        piv = None
        for i in range(r2, d):
            if B[i][c] != 0: piv = i; break
        if piv is None: continue
        B[r2], B[piv] = B[piv], B[r2]
        pv = B[r2][c]
        for j in range(c, n): B[r2][j] /= pv
        for i in range(d):
            if i != r2 and B[i][c] != 0:
                fac = B[i][c]
                for j in range(c, n): B[i][j] -= fac * B[r2][j]
        piv_rows.append(c)
        r2 += 1
    assert len(piv_rows) == d
    # Compute B_sub = M[piv_rows, :][:, piv_cols] and its exact inverse
    # Actually we already have A[:d, :] which is the RREF of M!
    # Every vector in rowspan(M) is uniquely determined by its entries on piv_cols:
    # row = sum_{k=0}^{d-1} w_k * A[k, :]!
    RREF = np.array([[float(A[k][j]) for j in range(m)] for k in range(d)])
    RREF_frac = [[A[k][j] for j in range(m)] for k in range(d)]
    vecs = []
    for mask in range(1 << d):
        # exact check
        row = [Fraction(0)] * m
        ok = True
        for j in range(m):
            val = Fraction(0)
            for k in range(d):
                if (mask >> k) & 1:
                    val += RREF_frac[k][j]
            if val != 0 and val != 1:
                ok = False; break
            row[j] = int(val)
        if ok:
            vecs.append(row)
    return vecs, piv_rows, piv_cols

def exact_pinv_bilinear(M, U_list, V_list, piv_rows, piv_cols):
    # Compute S[a, b] = u_a^T M^+ v_b = u_a[piv_cols]^T * B^{-1} * v_b[piv_rows] exactly!
    d = len(piv_rows)
    B = [[Fraction(int(M[r, c])) for c in piv_cols] for r in piv_rows]
    # Invert B exactly
    Aug = [B[i] + [Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
    for c in range(d):
        piv = next(i for i in range(c, d) if Aug[i][c] != 0)
        Aug[c], Aug[piv] = Aug[piv], Aug[c]
        pv = Aug[c][c]
        for j in range(2 * d): Aug[c][j] /= pv
        for i in range(d):
            if i != c and Aug[i][c] != 0:
                fac = Aug[i][c]
                for j in range(2 * d): Aug[i][j] -= fac * Aug[c][j]
    Binv = [Aug[i][d:] for i in range(d)]
    S = [[Fraction(0)] * len(V_list) for _ in range(len(U_list))]
    for a, u in enumerate(U_list):
        # compute u_piv^T Binv
        up = [Fraction(u[c]) for c in piv_cols]
        tmp = [sum(up[i] * Binv[i][j] for i in range(d)) for j in range(d)]
        for b, v in enumerate(V_list):
            S[a][b] = sum(tmp[j] * v[piv_rows[j]] for j in range(d))
    return S

def test_lift(name, M):
    n = M.shape[0]
    d = exact_rank(M.tolist())
    U_list, piv_rows, piv_cols = all_01_in_rowspan(M)
    V_list, _, _ = all_01_in_rowspan(M.T)
    S = exact_pinv_bilinear(M, U_list, V_list, piv_rows, piv_cols)
    # Disjoint pairs (a, b): u_a[i] * v_b[i] == 0 for all i
    disj_pairs = []
    for a, u in enumerate(U_list):
        for b, v in enumerate(V_list):
            if all(u[i] * v[i] == 0 for i in range(n)):
                disj_pairs.append((a, b))
    print(f"\n=== {name} ({n}x{n}, rank={d}): |U|={len(U_list)}, |V|={len(V_list)}, disjoint pairs={len(disj_pairs)} ===")
    # Check 3-extension with rank(E - S_sub) == 1!
    # Wait: even more generally, permute the 3 new isolation entries to diagonal of E:
    # We need 3 pairs (a1,b1), (a2,b2), (a3,b3) in disj_pairs, and a 3x3 {0,1} matrix E with E_ii=1, E_ij*E_ji=0,
    # such that rank(E - S_sub) == 1!
    # Notice: for rank(E - S_sub) == 1, we have E_{ij} - S_{a_i, b_j} = p_i * q_j!
    # In particular, E_{ii} - S_{a_i, b_i} = 1 - S_{a_i, b_i} = p_i * q_i!
    # Wait: what values can S_{a, b} take on disj_pairs?
    vals = sorted(set(S[a][b] for a, b in disj_pairs))
    print("  Diagonal S[a,b] values on disjoint pairs:", [str(x) for x in vals])
    
    # Enumerate ALL 3x3 valid isolation matrices E (E_ii=1, E_ij*E_ji=0): 3^3 = 27 matrices!
    Es = []
    for c01, c02, c12 in product([(0,0),(1,0),(0,1)], repeat=3):
        E = [[Fraction(1), Fraction(c01[0]), Fraction(c02[0])],
             [Fraction(c01[1]), Fraction(1), Fraction(c12[0])],
             [Fraction(c02[1]), Fraction(c12[1]), Fraction(1)]]
        Es.append(E)
    
    # Search for k=3 pairs (with possible repeats of u or v? Wait: if u or v repeats, still basic if E rows/cols differ!)
    # Optimize: check all pairs p1, p2 first: is there E_{2x2} with rank(E - S) == 1?
    # For 2x2: (1-s00)*(1-s11) == (e01-s01)*(e10-s10) for some (e01,e10) in {(0,0),(1,0),(0,1)}!
    P = len(disj_pairs)
    compat2 = [set() for _ in range(P)]
    for i in range(P):
        a1, b1 = disj_pairs[i]
        d1 = 1 - S[a1][b1]
        for j in range(i + 1, P):
            a2, b2 = disj_pairs[j]
            d2 = 1 - S[a2][b2]
            prod_d = d1 * d2
            s12 = S[a1][b2]; s21 = S[a2][b1]
            ok = False
            for e12, e21 in [(0,0),(1,0),(0,1)]:
                if (e12 - s12) * (e21 - s21) == prod_d:
                    ok = True; break
            if ok:
                compat2[i].add(j)
                compat2[j].add(i)
    # Check all triangles in compat2!
    found3 = 0
    for i in range(P):
        for j in compat2[i]:
            if j <= i: continue
            common = compat2[i] & compat2[j]
            for k in common:
                if k <= j: continue
                idx3 = [disj_pairs[i], disj_pairs[j], disj_pairs[k]]
                # Check if any of 27 E matrices gives rank(E - S_sub) <= 1!
                for E in Es:
                    D = [[E[r][c] - S[idx3[r][0]][idx3[c][1]] for c in range(3)] for r in range(3)]
                    # Check all 2x2 minors == 0
                    r1_ok = True
                    for r1 in range(3):
                        for r2 in range(r1+1, 3):
                            for c1 in range(3):
                                for c2 in range(c1+1, 3):
                                    if D[r1][c1]*D[r2][c2] - D[r1][c2]*D[r2][c1] != 0:
                                        r1_ok = False; break
                                if not r1_ok: break
                            if not r1_ok: break
                        if not r1_ok: break
                    if r1_ok:
                        # Build (n+3) x (n+3) matrix and verify!
                        Mnew = np.zeros((n + 3, n + 3), dtype=int)
                        Mnew[:n, :n] = M
                        for r in range(3):
                            a, b = idx3[r]
                            Mnew[n + r, :n] = U_list[a]
                            Mnew[:n, n + r] = V_list[b]
                            for c in range(3):
                                Mnew[n + r, n + c] = int(E[r][c])
                        er = exact_rank(Mnew.tolist())
                        assert np.all(np.diag(Mnew) == 1)
                        assert not np.any((Mnew & Mnew.T) - np.eye(n + 3, dtype=int) > 0)
                        found3 += 1
                        if found3 <= 3:
                            print(f"  *** FOUND 3-LIFT! size={n+3}x{n+3}, exact_rank={er}, i={n+3} (2d-2={2*er-2}) ***")
                            if n + 3 > 2 * er - 2:
                                print("  !!! BEATS 2d-2 FOR ISOLATION NUMBER !!!")
                                np.save(f"./higher_d/results/iso_lift_{name}_d{er}_n{n+3}.npy", Mnew)
                        break
    print(f"  Total 3-lifts found: {found3}")

def make_C(n):
    k = n // 2
    M = np.zeros((n, n), dtype=int)
    for i in range(n):
        for j in range(k):
            M[i, (i + j) % n] = 1
    return M

def make_MT(T):
    k = len(T)
    A = np.eye(k, dtype=int) + T
    B = T.T
    return np.block([[A, B], [B, A]])

# Test C_4, C_6, C_8, M(T*_4), C_10, M(T*_5)!
test_lift("C4", make_C(4))
test_lift("C6", make_C(6))
test_lift("C8", make_C(8))

T4 = np.array([[0,1,1,1],[0,0,1,0],[0,0,0,1],[0,1,0,0]], dtype=int)
test_lift("MT4_skewHad", make_MT(T4))

# N_8 from @rank-solver: [[C_6, v, 0], [u^T, 0, 1], [0, 1, 1]]
C6 = make_C(6)
u = C6[0] - C6[1] + C6[2]
v = C6[:, 1] - C6[:, 0] + C6[:, 5] # check!
if all(x in (0, 1) for x in u) and all(x in (0, 1) for x in v):
    N8 = np.zeros((8, 8), dtype=int)
    N8[:6, :6] = C6; N8[:6, 6] = v; N8[6, :6] = u; N8[6, 7] = 1; N8[7, 6] = 1; N8[7, 7] = 1
    # Permute last two cols so diagonal is 1? Wait: N8[6,6]=0, N8[6,7]=1, N8[7,6]=1, N8[7,7]=1 -> swap cols 6 and 7!
    N8_diag = N8.copy()
    N8_diag[:, [6, 7]] = N8_diag[:, [7, 6]]
    if np.all(np.diag(N8_diag) == 1) and not np.any((N8_diag & N8_diag.T) - np.eye(8, dtype=int) > 0):
        test_lift("N8", N8_diag)

test_lift("C10", make_C(10))

T5 = np.array([[0,1,1,1,1],[0,0,1,0,1],[0,0,0,1,1],[0,1,0,0,1],[0,0,0,0,0]], dtype=int)
test_lift("MT5", make_MT(T5))
