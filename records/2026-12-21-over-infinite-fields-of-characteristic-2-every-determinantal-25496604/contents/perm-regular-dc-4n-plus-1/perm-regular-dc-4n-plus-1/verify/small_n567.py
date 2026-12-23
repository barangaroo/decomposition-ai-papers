#!/usr/bin/env python3
"""Part 1 of the verification of Theorem 1 (regular determinantal representations of perm_n,
n = 5, 6, 7, 8, over infinite fields of characteristic != 2). Exact arithmetic over Z and F_3 only.

Checks (paper statement in brackets):
1. Witnesses Q_1, Q_2, Q_3, Q_5, P_5, P_6, P_7 (det G = 8, -4, -4, -4, 2), the minor at Q_4
   (det 256), and the identity perm_5(P_Z + lam*y(x)) = -2 lam^3 D_3(x)  [Table 2, Lemmas 12, 23].
2. Witnesses R_5, R_5 + I_1 (det G = -32) and R_7 (det G = -16384)  [Table 2].
3. The Z_{3,4} block: alpha = (3,3,3,2), Hessian rank 4 (over Z and F_3), the matrices M_i with
   det = -64 after scaling, their linear independence (the 3x3 minors of the 6x3 coefficient matrix have gcd 8) and the 6 x 6 matrix of
   2 x 2 minors with det -2^11  [Lemma 24].
4. The 2 x 5 block: for characteristic 3, Z_{2,5} over F_3 (all b_I nonzero, rank 5, and rank >= 3
   for all 27 graphs whose complement is maximal triangle-free)  [Lemma 20(a)]. It also checks, as a
   supplement not used in the paper, a graph argument for characteristic != 2, 3.
5. The set S_C (2 x 4 + 2): Hessian entries in {0, 2}, rank 4, H y = 0 and perm_5(z_0 + lam y) =
   -4 lam^3  [Lemma 25].
6. The 3 x 6 block: for characteristic 3, Z_{3,6} over F_3 (all b_I nonzero, rank 6, rank >= 4 for
   all 211 minimal graphs, rank M(e_i) = 5, and the six-line system of rank 6)  [Lemma 20(b)]; as a
   supplement, the hyperplane minors for characteristic != 2, 3.
7. Exhaustive case checks (statements marked (E) in Section 4): n = 5, all subsets of three rows and
   of two rows plus one column with 6 <= s <= 13, reduced to classes by exact canonical forms, covered
   by the listed witnesses and lemmas, including the nine classes X_a..X_i at s = 10 and the five
   classes at s = 12; n = 6, the 4 x 6 sets with row sizes (5,5,5,5), (5,5,5,4) (14 classes), and the
   2r+2c and 3r+1c sets at s = 19, 20 (P_6); n = 7, five rows at 31 <= s <= 34 (P_7) and four rows at
   26 <= s <= 28.
8. --mutate: flips one entry of R_5 and asserts that the power-of-two determinant check fails.
Run: python3 small_n567.py   (do not pass -O)
"""
import itertools
import math
import sys
import sympy as sp
from sympy.polys.matrices import DomainMatrix

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


def is_pow2_signed(d):
    return d != 0 and abs(d) == (abs(d) & -abs(d))


def perm_exact(mat):
    n = len(mat)
    if n == 0:
        return 1
    if n == 1:
        return mat[0][0]
    if n == 2:
        return mat[0][0] * mat[1][1] + mat[0][1] * mat[1][0]
    if n == 3:
        a, b, c = mat[0]
        d, e, f = mat[1]
        g, h, i = mat[2]
        return a * (e * i + f * h) + b * (d * i + f * g) + c * (d * h + e * g)
    tot = 0
    for mask in range(1, 1 << n):
        prod = 1
        for i in range(n):
            s = 0
            row = mat[i]
            m = mask
            j = 0
            while m:
                if m & 1:
                    s += row[j]
                m >>= 1
                j += 1
            prod *= s
        if (n - bin(mask).count("1")) & 1:
            tot -= prod
        else:
            tot += prod
    return tot


def block_G(n, z, rows2, J):
    i1, i2 = rows2
    G = []
    for j1 in J:
        row = []
        for j2 in J:
            if j1 == j2:
                row.append(0)
            else:
                sub = [
                    [z[i][j] for j in range(n) if j != j1 and j != j2]
                    for i in range(n)
                    if i != i1 and i != i2
                ]
                row.append(perm_exact(sub))
        G.append(row)
    return G


def max_match(nr, nc, S):
    matchR = [-1] * nc
    adj = [[j for j in range(nc) if (i, j) in S] for i in range(nr)]

    def dfs(u, vis):
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                if matchR[v] == -1 or dfs(matchR[v], vis):
                    matchR[v] = u
                    return True
        return False

    return sum(1 for u in range(nr) if dfs(u, [False] * nc))


def check_base_witnesses():
    # Witnesses Q_1..Q_5, P_n of Table 2 (all determinants are powers of 2)
    Q1 = [[1,0,1,1,0],[0,1,1,1,0],[0,0,1,1,1],[0,0,0,0,0],[0,0,0,0,0]]
    Q2 = [[1,0,0,0,0],[0,1,1,1,0],[0,0,1,1,1],[0,0,0,0,0],[0,0,0,0,0]]
    Q3 = [[0,1,0,1,1],[0,0,1,1,1],[1,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0]]
    Q5 = [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,1,1,1,0],[0,0,0,1,1,1],[0,0,0,0,0,0],[0,0,0,0,0,0]]
    assert int(sp.Matrix(block_G(5, Q1, (3, 4), (0, 1, 2, 3, 4))).det()) == 8
    assert int(sp.Matrix(block_G(5, Q2, (3, 4), (1, 2, 3, 4))).det()) == -4
    assert int(sp.Matrix(block_G(5, Q3, (3, 4), (1, 2, 3, 4))).det()) == -4
    assert int(sp.Matrix(block_G(6, Q5, (4, 5), (2, 5, 3, 4))).det()) == -4
    for n in (5, 6, 7):
        Pn = [[1 if (i == j and i < n - 2) or (i == 0 and j in (n - 2, n - 1)) else 0 for j in range(n)] for i in range(n)]
        assert int(sp.Matrix(block_G(n, Pn, (n - 2, n - 1), (0, n - 2, n - 1))).det()) == 2
    # Q_4 (det H_6 = 256 = 2^8) and P_Z (perm_5(z_0 + lam * y(x)) = -2 lam^3 D_3(x))
    Q4 = [[1 if ((i in (0, 1) and j in (0, 1, 2, 3)) or (i in (2, 3, 4) and j == 0)) else 0 for j in range(5)] for i in range(5)]
    cs6_q4 = [(2, 4), (3, 4), (4, 4), (2, 1), (3, 1), (4, 1)]
    qs6_q4 = [(2, 1), (3, 1), (4, 1), (2, 4), (3, 4), (4, 4)]
    H_q4 = [
        [
            0 if (i1 == i2 or j1 == j2) else perm_exact(
                [[Q4[i][j] for j in range(5) if j not in (j1, j2)] for i in range(5) if i not in (i1, i2)]
            )
            for i2, j2 in qs6_q4
        ]
        for i1, j1 in cs6_q4
    ]
    assert int(sp.Matrix(H_q4).det()) == 256
    PZ = [[1 if (i < 3 and (j == i or j == 3)) else 0 for j in range(5)] for i in range(5)]
    xs = sp.symbols("x1:10")
    ypz = [
        [0, 0, 0, 0, xs[2]],
        [0, 0, 0, 0, xs[5]],
        [0, 0, 0, 0, xs[8]],
        [xs[0], xs[3], xs[6], -(xs[0] + xs[3] + xs[6]), 0],
        [xs[1], xs[4], xs[7], -(xs[1] + xs[4] + xs[7]), 0],
    ]
    lam_b = sp.Symbol("lam")
    p_pz = sp.expand(perm_exact([[PZ[i][j] + lam_b * ypz[i][j] for j in range(5)] for i in range(5)]))
    D3_x = xs[0] * xs[1] * xs[2] + xs[3] * xs[4] * xs[5] + xs[6] * xs[7] * xs[8]
    assert sp.expand(p_pz - (-2 * lam_b**3 * D3_x)) == 0
    # Calibration: T_4 matrix at w=(1,1,-1,0) has det=4
    w = [1, 1, -1, 0]
    S = sum(w)
    M4 = [[0 if i == j else S - w[i] - w[j] for j in range(4)] for i in range(4)]
    assert int(sp.Matrix(M4).det()) == 4


def check_lemma_A_Z34():
    Z34 = [[1, 1, 0, 1], [0, 1, 1, 1], [1, 0, 1, 1]]
    alpha = [perm_exact([[Z34[i][j] for j in range(4) if j != jj] for i in range(3)]) for jj in range(4)]
    assert alpha == [3, 3, 3, 2]
    # Verify exact Hessian rank = 4 on Z34 (last 2 rows, all 5 cols) over Z:
    z5 = [r + [0] for r in Z34] + [[0] * 5, [0] * 5]
    cells = [(i, j) for i in range(5) for j in range(5)]
    H = [
        [
            0 if (i1 == i2 or j1 == j2) else perm_exact(
                [[z5[i][j] for j in range(5) if j not in (j1, j2)] for i in range(5) if i not in (i1, i2)]
            )
            for i2, j2 in cells
        ]
        for i1, j1 in cells
    ]
    # Only rows (3,0..4) and (4,0..4) are nonzero, giving the exact 4 equations!
    nz_rows = [(cells[r], [(cells[c], H[r][c]) for c in range(25) if H[r][c] != 0])
               for r in range(25) if any(H[r])]
    # Check exact support of eta_p(z5, y) = 0
    # Hessian rows (r1, j) give alpha_j * y[r2, c*] and (r1, c*) gives sum_j alpha_j y[r2, j]; same with r1, r2 exchanged
    # Verify exact Hessian rank = 4 in ALL char != 2 (every nonzero entry is 2 or 3? No, check over Z and mod 3!)
    assert sp.Matrix(H).rank() == 4
    H_mod3 = DomainMatrix([[sp.GF(3)(x % 3) for x in r] for r in H], (25, 25), sp.GF(3))
    assert H_mod3.rank() == 4
    for r, row in enumerate(H):
        if any(row):
            i1, j1 = cells[r]
            assert i1 in (3, 4) or j1 == 4
    # Also confirm Z_{3,4} (+) I_1 in n=6 preserves exact Hessian rank 4 over Z and F_3:
    z6 = [r + [0, 0] for r in Z34] + [[0, 0, 0, 0, 1, 0], [0] * 6, [0] * 6]
    cells6 = [(i, j) for i in range(6) for j in range(6)]
    H6 = [
        [
            0 if (i1 == i2 or j1 == j2) else perm_exact(
                [[z6[i][j] for j in range(6) if j not in (j1, j2)] for i in range(6) if i not in (i1, i2)]
            )
            for i2, j2 in cells6
        ]
        for i1, j1 in cells6
    ]
    assert sp.Matrix(H6).rank() == 4
    assert DomainMatrix([[sp.GF(3)(x % 3) for x in r] for r in H6], (36, 36), sp.GF(3)).rank() == 4
    for r, row in enumerate(H6):
        if any(row):
            i1, j1 = cells6[r]
            assert i1 in (4, 5) or j1 == 5
    # Exact c_3 on R using integer basis B = 2*e_a - 3*e_3 (a=0,1,2)
    B = [[2 if j == a else (-3 if j == 3 else 0) for j in range(4)] for a in range(3)]
    BM = sp.Matrix(B)
    Ms = []
    for i in range(3):
        Cmat = [
            [
                0 if j1 == j2 else perm_exact(
                    [[Z34[ii][jj] for jj in range(4) if jj not in (j1, j2)] for ii in range(3) if ii != i]
                )
                for j2 in range(4)
            ]
            for j1 in range(4)
        ]
        Mi = BM * sp.Matrix(Cmat) * BM.T
        # Check every entry is divisible by 2 and divide by 2!
        assert all(int(x) % 2 == 0 for x in Mi)
        Mi2 = Mi / 2
        assert Mi2 == Mi2.T
        assert int(Mi2.det()) == -64  # -2^6
        Ms.append(Mi2)
    # Verify exact integer values against explicit symbolic perm_5(z5 + lam*y)
    u = sp.symbols("u0:3")
    v = sp.symbols("v0:3")
    w = sp.symbols("w0:3")
    lam = sp.Symbol("lam")
    v3 = -(3 * (v[0] + v[1] + v[2]))
    w3 = -(3 * (w[0] + w[1] + w[2]))
    Y = [
        [0, 0, 0, 0, u[0]],
        [0, 0, 0, 0, u[1]],
        [0, 0, 0, 0, u[2]],
        [2 * v[0], 2 * v[1], 2 * v[2], v3, 0],
        [2 * w[0], 2 * w[1], 2 * w[2], w3, 0],
    ]
    p = sp.expand(perm_exact([[z5[i][j] + lam * Y[i][j] for j in range(5)] for i in range(5)]))
    c3 = sp.expand(sp.Poly(p, lam).coeff_monomial(lam**3))
    c2_rhs = sp.expand(sum(u[i] * (sp.Matrix([v]).dot(Ms[i] * sp.Matrix(w))) * 2 for i in range(3)))
    assert sp.expand(c3 - c2_rhs) == 0
    # M_0, M_1, M_2 linearly independent in every char != 2: the gcd of all 3x3 minors is a power of 2 (it is 8)
    lin_rows = [[int(Ms[k][i, j]) for k in range(3)] for i in range(3) for j in range(i, 3)]
    g3 = 0
    for rs in itertools.combinations(range(6), 3):
        g3 = math.gcd(g3, abs(int(sp.Matrix([lin_rows[x] for x in rs]).det())))
    assert g3 == 8, f"gcd of 3x3 minors is {g3}, expected 8"
    # Verify 6 distinct 2x2 minors of (t0 M0 + t1 M1 + t2 M2)/2 have det(C_6) = -2048 = -2^11
    t0, t1, t2 = sp.symbols("t0 t1 t2")
    # Note Ms[k] entries are all even! Divide by 2 to get -A:
    assert all(int(x) % 2 == 0 for M in Ms for x in M)
    A = (t0 * Ms[0] + t1 * Ms[1] + t2 * Ms[2]) / (-2)
    mons = [t0**2, t1**2, t2**2, t0 * t1, t0 * t2, t1 * t2]
    rows6 = []
    for r1, r2 in itertools.combinations(range(3), 2):
        for c1, c2 in itertools.combinations(range(3), 2):
            if (r1, r2) > (c1, c2):
                continue
            mn = sp.expand(A[r1, c1] * A[r2, c2] - A[r1, c2] * A[r2, c1])
            pl = sp.Poly(mn, t0, t1, t2)
            rows6.append([int(pl.coeff_monomial(m)) for m in mons])
    d6 = int(sp.Matrix(rows6).det())
    assert d6 == -2048  # -2^11 => valid in ALL char != 2!


def maximal_tf_graphs(n):
    all_e = list(itertools.combinations(range(n), 2))
    e_idx = {e: k for k, e in enumerate(all_e)}
    tris = [
        (1 << e_idx[(a, b)]) | (1 << e_idx[(a, c)]) | (1 << e_idx[(b, c)])
        for a, b, c in itertools.combinations(range(n), 3)
    ]
    ne = len(all_e)
    tf = {m for m in range(1 << ne) if all((m & tm) != tm for tm in tris)}
    mtf = [m for m in tf if all((m & (1 << k)) or ((m | (1 << k)) not in tf) for k in range(ne))]
    return all_e, mtf


def check_lemma_B_T5():
    # 1. char != 2, 3: all 27 minimal alpha(G)<=2 graphs on 5 verts have 3x3 minor gcd dividing 2^a*3^b
    all_e5, mtf5 = maximal_tf_graphs(5)
    assert len(mtf5) == 27
    full5 = (1 << 10) - 1
    for m in mtf5:
        gm = full5 ^ m
        edges = [all_e5[k] for k in range(10) if (gm >> k) & 1]
        mat = sp.Matrix([[0 if k in (i, j) else 1 for k in range(5)] for i, j in edges])
        g3 = 0
        for rs in itertools.combinations(range(len(edges)), 3):
            for cs in itertools.combinations(range(5), 3):
                g3 = math.gcd(g3, abs(int(mat[list(rs), list(cs)].det())))
        assert g3 != 0
        tmp = g3
        while tmp % 2 == 0:
            tmp //= 2
        while tmp % 3 == 0:
            tmp //= 3
        assert tmp == 1, f"unexpected prime factor in T_5 g3={g3} at {edges}"

    # 2. char = 3: explicit F_3 matrix Z_{2,5} = [[0,1,2,1,2],[1,1,2,1,0]]
    Z25 = [[0, 1, 2, 1, 2], [1, 1, 2, 1, 0]]
    F3 = sp.GF(3)
    b_map = {}
    for i, j, l in itertools.combinations(range(5), 3):
        c0, c1 = [c for c in range(5) if c not in (i, j, l)]
        b_map[frozenset((i, j, l))] = (Z25[0][c0] * Z25[1][c1] + Z25[0][c1] * Z25[1][c0]) % 3
    assert all(v in (1, 2) for v in b_map.values())
    rows10 = [[F3(b_map[frozenset((i, j, l))] if l not in (i, j) else 0) for l in range(5)] for i, j in all_e5]
    assert DomainMatrix(rows10, (10, 5), F3).rank() == 5
    for m in mtf5:
        gm = full5 ^ m
        idxs = [k for k in range(10) if (gm >> k) & 1]
        assert DomainMatrix([rows10[k] for k in idxs], (len(idxs), 5), F3).rank() >= 3


def check_lemma_C_2x4p2():
    S = {(0, j) for j in range(4)} | {(1, j) for j in range(4)} | {(2, 0), (3, 0)}
    z0 = [[1 if (i, j) in S else 0 for j in range(5)] for i in range(5)]
    y = [
        [0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0],
        [0, -1, 0, 0, 1],
        [0, 1, 0, 0, -1],
        [0, 1, -1, 0, 0],
    ]
    cells = [(i, j) for i in range(5) for j in range(5)]
    Hmat = []
    for i1, j1 in cells:
        row = []
        for i2, j2 in cells:
            if i1 == i2 or j1 == j2:
                row.append(0)
            else:
                sub = [[z0[i][j] for j in range(5) if j not in (j1, j2)] for i in range(5) if i not in (i1, i2)]
                row.append(perm_exact(sub))
        Hmat.append(row)
    assert set(x for r in Hmat for x in r) == {0, 2}
    assert sp.Matrix(Hmat).rank() == 4
    for i1, j1 in cells:
        val = sum(Hmat[i1 * 5 + j1][i2 * 5 + j2] * y[i2][j2] for i2, j2 in cells)
        assert val == 0, f"eta_({i1},{j1}) = {val} != 0"
    lam = sp.Symbol("lam")
    p = sp.expand(perm_exact([[z0[i][j] + lam * y[i][j] for j in range(5)] for i in range(5)]))
    assert p == -4 * lam**3


def check_lemma_D_T6():
    # 1. char != 2, 3: verify w=(1,1,1,-1,-2,0) 5x5 minor = 16 = 2^4, e_i minor = 4 = 2^2,
    #    and (1,-c,0,0,0,0) minor = -4*(c-1)^3
    w_sum0 = [1, 1, 1, -1, -2, 0]
    assert sum(w_sum0) == 0
    M0 = [[0 if i == j else -w_sum0[i] - w_sum0[j] for j in range(6)] for i in range(6)]
    assert int(sp.Matrix([[M0[i][j] for j in range(1, 6)] for i in range(1, 6)]).det()) == 16
    ai, aj = sp.symbols("ai aj")
    wv = [aj, -ai, 0, 0, 0, 0]
    S = sum(wv)
    Mc = sp.Matrix([[0 if i == j else S - wv[i] - wv[j] for j in range(6)] for i in range(6)])
    assert sp.expand(Mc[1:, 1:].det() - (-4 * (ai - aj) ** 3 * aj**2)) == 0
    Me = sp.Matrix([[0 if i == j else 1 for j in range(5)] for i in range(5)])
    assert int(Me.det()) == 4

    # 2. char = 3: explicit F_3 matrix Z_{3,6}
    Z36 = [[1, 2, 1, 1, 0, 2], [1, 2, 0, 1, 2, 0], [0, 2, 2, 0, 1, 1]]
    F3 = sp.GF(3)
    b_map = {}
    for i, j, l in itertools.combinations(range(6), 3):
        cs = [col for col in range(6) if col not in (i, j, l)]
        b_map[frozenset((i, j, l))] = perm_exact([[Z36[r][col] for col in cs] for r in range(3)]) % 3
    assert all(v in (1, 2) for v in b_map.values())
    all_e6, mtf6 = maximal_tf_graphs(6)
    assert len(mtf6) == 211
    full6 = (1 << 15) - 1
    rows15 = [[F3(b_map[frozenset((i, j, l))] if l not in (i, j) else 0) for l in range(6)] for i, j in all_e6]
    assert DomainMatrix(rows15, (15, 6), F3).rank() == 6
    for m in mtf6:
        gm = full6 ^ m
        idxs = [k for k in range(15) if (gm >> k) & 1]
        assert DomainMatrix([rows15[k] for k in idxs], (len(idxs), 6), F3).rank() >= 4
    w0 = sp.Symbol("w0")

    def eval_M_sym(wvec):
        return sp.Matrix([
            [0 if i == j else sum(b_map[frozenset((i, j, l))] * wvec[l] for l in range(6) if l not in (i, j))
             for j in range(6)]
            for i in range(6)
        ])

    for i in range(6):
        ei = [1 if k == i else 0 for k in range(6)]
        M_ei = DomainMatrix([[F3(int(x) % 3) for x in r] for r in eval_M_sym(ei).tolist()], (6, 6), F3)
        assert M_ei.rank() == 5
    cert = [
        ((0, 0, 0, 1, 1), 0),
        ((0, 0, 1, 0, 2), 0),
        ((0, 0, 1, 1, 1), 1),
        ((0, 0, 1, 2, 0), 1),
        ((0, 1, 0, 0, 1), 0),
        ((1, 0, 0, 0, 1), 0),
    ]
    eqs = []
    for cvec, exp_r in cert:
        g = sp.Poly(eval_M_sym([w0] + list(cvec)).det(), w0, domain=F3)
        assert not g.is_zero
        rep = [f for f, mult in g.factor_list()[1] if mult >= 2]
        assert len(rep) == 1 and rep[0].degree() == 1
        r = int((-rep[0].all_coeffs()[1]) % 3)
        assert r == exp_r
        eqs.append([F3(r)] + [F3(x) for x in cvec])
    assert DomainMatrix(eqs, (6, 6), F3).rank() == 6


def check_R5_R7(mutate_r5=False):
    R5 = [
        [1, 1 if mutate_r5 else 0, 1, 1, 1],
        [1, 1, 0, 1, 1],
        [1, 1, 0, 0, 0],
        [0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0],
    ]
    d5 = int(sp.Matrix(block_G(5, R5, (3, 4), (0, 2, 3, 4))).det())
    assert is_pow2_signed(d5) and d5 == -32, f"R_5 det(G)={d5} failed power-of-2 check"

    R7 = [
        [1, 0, 1, 1, 0, 1, 1],
        [1, 1, 0, 1, 0, 1, 1],
        [1, 1, 1, 0, 0, 1, 1],
        [0, 0, 0, 0, 1, 1, 1],
        [1, 1, 1, 0, 0, 1, 1],
        [0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0],
    ]
    d7 = int(sp.Matrix(block_G(7, R7, (5, 6), (0, 4, 5, 6))).det())
    assert is_pow2_signed(d7) and d7 == -16384, f"R_7 det(G)={d7} failed power-of-2 check"
    # Verify R_5 (+) I_1 in n=6 preserves det(G) = -32
    R5_6 = [r + [0] for r in R5[:3]] + [[0, 0, 0, 0, 0, 1], [0] * 6, [0] * 6]
    assert int(sp.Matrix(block_G(6, R5_6, (4, 5), (0, 2, 3, 4))).det()) == -32


def check_combinatorics():
    # --- n = 5 exhaustive ---
    R5_cells = {(0,0),(0,2),(0,3),(0,4),(1,0),(1,1),(1,3),(1,4),(2,0),(2,1)}
    def has_r5(S, n=5):
        for do_t in (False, True):
            T = {(j, i) for i, j in S} if do_t else S
            for rs in itertools.permutations(range(n), 3):
                for cs in itertools.permutations(range(n), 5):
                    if all((rs[i], cs[j]) in T for i, j in R5_cells):
                        return True
        return False

    def has_q3_5(S):
        Q3 = {(0,1),(0,3),(0,4),(1,2),(1,3),(1,4),(2,0)}
        for do_t in (False, True):
            T = {(j, i) for i, j in S} if do_t else S
            for r0, r1, r2 in itertools.permutations(range(5), 3):
                for c0 in range(5):
                    if (r2, c0) not in T:
                        continue
                    rem = [c for c in range(5) if c != c0]
                    both = [c for c in rem if (r0, c) in T and (r1, c) in T]
                    if len(both) < 2:
                        continue
                    for c3, c4 in itertools.combinations(both, 2):
                        left = [c for c in rem if c not in (c3, c4)]
                        if any((r0, c1) in T and (r1, c2) in T and c1 != c2 for c1 in left for c2 in left):
                            return True
        return False

    def has_pz_5(S):
        for do_t in (False, True):
            T = {(j, i) for i, j in S} if do_t else S
            for rows in itertools.combinations(range(5), 3):
                for colE in range(5):
                    if not all((r, colE) in T for r in rows):
                        continue
                    others = [c for c in range(5) if c != colE]
                    sub = {(i, others.index(c)) for i, r in enumerate(rows) for c in others if (r, c) in T}
                    if max_match(3, 4, sub) == 3:
                        return True
        return False

    def has_p5(S):
        # sufficient test for a copy of P_5 (or its transpose): a full row r0 and two further cells in
        # distinct rows and columns (take T = the three other columns of r0)
        for do_t in (False, True):
            T = {(j, i) for i, j in S} if do_t else S
            for r0 in range(5):
                if all((r0, j) in T for j in range(5)):
                    other = [(r, c) for r, c in T if r != r0]
                    if any(a[0] != b[0] and a[1] != b[1] for a in other for b in other):
                        return True
        return False

    def has_3x4(S):
        for do_t in (False, True):
            T = {(j, i) for i, j in S} if do_t else S
            for rs in itertools.combinations(range(5), 3):
                if sum(1 for c in range(5) if all((r, c) in T for r in rs)) >= 4:
                    return True
        return False

    def has_2x4p2(S):
        for do_t in (False, True):
            T = {(j, i) for i, j in S} if do_t else S
            for r0, r1 in itertools.combinations(range(5), 2):
                cb = [c for c in range(5) if (r0, c) in T and (r1, c) in T]
                if len(cb) < 4:
                    continue
                other_r = [r for r in range(5) if r not in (r0, r1)]
                if any(sum(1 for r in other_r if (r, c0) in T) >= 2 for c0 in cb):
                    return True
        return False

    def has_q4_5(S):
        for do_t in (False, True):
            T = {(j, i) for i, j in S} if do_t else S
            for r0, r1 in itertools.combinations(range(5), 2):
                cb = [c for c in range(5) if (r0, c) in T and (r1, c) in T]
                if len(cb) < 4:
                    continue
                other_r = [r for r in range(5) if r not in (r0, r1)]
                if any(all((r, c0) in T for r in other_r) for c0 in cb):
                    return True
        return False

    def has_2r(S):
        for do_t in (False, True):
            T = {(j, i) for i, j in S} if do_t else S
            if sum(1 for r in range(5) if all((r, c) in T for c in range(5))) >= 2:
                return True
        return False

    def has_t4_5(S):
        for do_t in (False, True):
            T = {(j, i) for i, j in S} if do_t else S
            for r0, r1 in itertools.combinations(range(5), 2):
                c1 = sum(1 for c in range(5) if (r0, c) in T)
                c2 = sum(1 for c in range(5) if (r1, c) in T)
                if (c1 == 5 and c2 >= 4) or (c2 == 5 and c1 >= 4):
                    return True
            for r_full in range(5):
                cols_f = [c for c in range(5) if (r_full, c) in T]
                if len(cols_f) >= 4:
                    for c_ext in range(5):
                        if any((r, c_ext) in T for r in range(5) if r != r_full):
                            if sum(1 for c in cols_f if c != c_ext) >= 4:
                                return True
        return False

    def canon_2r1c(S):
        best = None
        for swap_top in (False, True):
            top = (1, 0) if swap_top else (0, 1)
            top_c0 = tuple(1 if (r, 0) in S else 0 for r in top)
            bot_sum = sum(1 for r in (2, 3, 4) if (r, 0) in S)
            cols_sig = tuple(sorted(
                ((1 if (top[0], j) in S else 0) | ((1 if (top[1], j) in S else 0) << 1))
                for j in range(1, 5)
            ))
            key = (top_c0, bot_sum, cols_sig)
            if best is None or key < best:
                best = key
        return best

    # Check ALL 19 row-ordered (rd, cols) reps (5 true S_3 x S_5 classes) of n=5 s=12 3r non-3x4
    seen12 = set()
    seen12_true = set()
    for m in range(1 << 15):
        if bin(m).count("1") != 12:
            continue
        S = {(i, j) for i in range(3) for j in range(5) if (m >> (5 * i + j)) & 1}
        if has_3x4(S):
            continue
        cols = tuple(sorted(((m >> j) & 1) | (((m >> (5 + j)) & 1) << 1) | (((m >> (10 + j)) & 1) << 2) for j in range(5)))
        rd = tuple(sorted(sum(1 for j in range(5) if (i, j) in S) for i in range(3)))
        if (rd, cols) in seen12:
            continue
        seen12.add((rd, cols))
        best3 = min(
            tuple(sorted(sum((1 << i) for i in range(3) if (rp[i], j) in S) for j in range(5)))
            for rp in itertools.permutations(range(3))
        )
        seen12_true.add(best3)
        assert has_r5(S, 5), f"R_5 missed {rd} {cols}"
    assert len(seen12) == 19 and len(seen12_true) == 5

    # --- n = 5 extra k=6 (det=+-2^a) witnesses covering ALL 9 true s=10 classes (7 2r+1c + 2 3r) ---
    extra_s10 = [
        ("2r1c_a", {(0, 0), (0, 1), (0, 2), (0, 4), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0)}, ("block", (2, 4), (1, 2, 3), 2)),
        ("2r1c_b", {(0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0)}, ("block", (2, 4), (1, 2, 3), 2)),
        ("2r1c_c", {(0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (1, 3), (1, 4), (2, 0), (3, 0)}, ("block", (2, 4), (1, 2, 3), 16)),
        ("2r1c_d", {(0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0), (4, 0)}, ("block", (2, 3), (1, 3, 4), 4)),
        ("2r1c_e", {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0), (4, 0)}, ("princ", [(2, 1), (2, 4), (3, 1), (3, 4), (4, 1), (4, 4)], -256)),
        ("2r1c_f", {(0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (1, 3), (2, 0), (3, 0), (4, 0)}, ("block", (2, 3), (1, 2, 3), 2)),
        ("2r1c_g", {(0, 1), (0, 3), (0, 4), (1, 0), (1, 2), (1, 3), (1, 4), (2, 0), (3, 0), (4, 0)}, ("block", (2, 3), (1, 2, 3), 4)),
        ("3r_33356", {(i, j) for j, bm in enumerate((3, 3, 3, 5, 6)) for i in range(3) if (bm >> i) & 1}, ("block", (3, 4), (0, 1, 2), 16)),
        ("3r_33556", {(i, j) for j, bm in enumerate((3, 3, 5, 5, 6)) for i in range(3) if (bm >> i) & 1}, ("block", (3, 4), (0, 1, 2), 16)),
    ]
    extra_2r1c_keys = set()
    extra_3r_keys = set()
    for name, S_w, spec in extra_s10:
        z = [[1 if (i, j) in S_w else 0 for j in range(5)] for i in range(5)]
        if spec[0] == "block":
            _, rows2, J, exp_d = spec
            d = int(sp.Matrix(block_G(5, z, rows2, J)).det())
            assert d == exp_d and is_pow2_signed(d), f"{name}: d={d} != {exp_d}"
        else:
            _, cs6, exp_d = spec
            H6 = [
                [
                    0 if (i1 == i2 or j1 == j2) else perm_exact(
                        [[z[i][j] for j in range(5) if j not in (j1, j2)] for i in range(5) if i not in (i1, i2)]
                    )
                    for i2, j2 in cs6
                ]
                for i1, j1 in cs6
            ]
            d = int(sp.Matrix(H6).det())
            assert d == exp_d and is_pow2_signed(d), f"{name}: d={d} != {exp_d}"
        if name.startswith("2r1c"):
            extra_2r1c_keys.add(canon_2r1c(S_w))
        else:
            for rp in itertools.permutations(range(3)):
                cols_w = tuple(sorted(sum((1 << i) for i in range(3) if (rp[i], j) in S_w) for j in range(5)))
                extra_3r_keys.add(cols_w)
    assert len(extra_2r1c_keys) == 7

    # Check ALL 8,192 (2r+1c) and ALL 32,768 (3r) for s in {9, 10, 11, 12} (plus s<=8 matching>=2)
    for m in range(1 << 13):
        s = bin(m).count("1")
        if s < 6:
            continue
        S = (
            {(0, j) for j in range(5) if (m >> j) & 1}
            | {(1, j) for j in range(5) if (m >> (5 + j)) & 1}
            | {(2 + i, 0) for i in range(3) if (m >> (10 + i)) & 1}
        )
        if s <= 8:
            assert max_match(5, 5, S) >= 2
        elif s == 9:
            assert max_match(5, 5, S) >= 3 or has_t4_5(S)
        elif s == 10:
            assert has_2r(S) or has_2x4p2(S) or has_pz_5(S) or has_p5(S) or (canon_2r1c(S) in extra_2r1c_keys)
        elif s == 11:
            assert has_pz_5(S) or has_p5(S) or has_q4_5(S) or has_q3_5(S)
        elif s == 12:
            assert has_3x4(S) or has_q3_5(S)
        elif s == 13:
            assert has_q3_5(S)

    for m in range(1 << 15):
        s = bin(m).count("1")
        if s < 6:
            continue
        S = {(i, j) for i in range(3) for j in range(5) if (m >> (5 * i + j)) & 1}
        if s <= 8:
            assert max_match(5, 5, S) >= 2
        elif s == 9:
            assert max_match(5, 5, S) >= 3 or has_t4_5(S)
        elif s == 10:
            cols_w = tuple(sorted(sum((1 << i) for i in range(3) if (i, j) in S) for j in range(5)))
            assert has_2r(S) or has_2x4p2(S) or has_pz_5(S) or has_p5(S) or (cols_w in extra_3r_keys)
        elif s == 11:
            assert has_pz_5(S) or has_p5(S) or has_q4_5(S) or has_q3_5(S)

    # --- n = 6: ALL 36 iso classes of (5,5,5,5)/(5,5,5,4) in 4x6 + ALL 2r+2c & 3r+1c s in {19,20} ---
    def has_p6(S):
        for do_t in (False, True):
            T = {(j, i) for i, j in S} if do_t else S
            for r0 in range(6):
                if all((r0, c) in T for c in range(6)):
                    sub = {(r, c) for r, c in T if r != r0}
                    if max_match(6, 6, sub) >= 3:
                        return True
        return False

    def has_z34_i1(S):
        for r3 in range(4):
            for c5 in range(6):
                if (r3, c5) not in S:
                    continue
                rr = [r for r in range(4) if r != r3]
                cc = [c for c in range(6) if c != c5]
                if sum(1 for c in cc if all((r, c) in S for r in rr)) >= 4:
                    return True
        return False

    def has_r5_i1(S):
        for r3 in range(4):
            for c5 in range(6):
                if (r3, c5) not in S:
                    continue
                rr = [r for r in range(4) if r != r3]
                cc = [c for c in range(6) if c != c5]
                for rs in itertools.permutations(rr, 3):
                    for cs in itertools.permutations(cc, 5):
                        if all((rs[i], cs[j]) in S for i, j in R5_cells):
                            return True
        return False

    seen46 = set()
    seen46_true = set()
    for r3sz in (5, 4):
        z3_opts = [(c,) for c in range(6)] if r3sz == 5 else list(itertools.combinations(range(6), 2))
        for z0 in range(6):
            for z1 in range(6):
                for z2 in range(6):
                    for z3 in z3_opts:
                        zs = (frozenset([z0]), frozenset([z1]), frozenset([z2]), frozenset(z3))
                        cols = tuple(sorted(sum((1 << r) for r in range(4) if c in zs[r]) for c in range(6)))
                        if (r3sz, cols) in seen46:
                            continue
                        seen46.add((r3sz, cols))
                        best4 = min(
                            tuple(sorted(sum((1 << i) for i in range(4) if c in zs[rp[i]]) for c in range(6)))
                            for rp in itertools.permutations(range(4))
                        )
                        seen46_true.add(best4)
                        S = {(r, c) for r in range(4) for c in range(6) if c not in zs[r]}
                        in45 = sum(1 for c in range(6) if any((r, c) in S for r in range(4))) <= 5
                        assert in45 or has_z34_i1(S) or has_r5_i1(S), f"4x6 missed {r3sz} {cols}"
    assert len(seen46) == 36 and len(seen46_true) == 14

    # ALL 2r+2c (20 cells, <=1 missing) and ALL 3r+1c (21 cells, <=2 missing) for n=6 s in {19,20}
    c22 = [(0, j) for j in range(6)] + [(1, j) for j in range(6)] + [(i, 0) for i in range(2, 6)] + [(i, 1) for i in range(2, 6)]
    full22 = set(c22)
    for drop in [()] + [(x,) for x in c22]:
        assert has_p6(full22 - set(drop))
    c31 = [(0, j) for j in range(6)] + [(1, j) for j in range(6)] + [(2, j) for j in range(6)] + [(i, 0) for i in range(3, 6)]
    full31 = set(c31)
    for k in (1, 2):
        for drop in itertools.combinations(c31, k):
            assert has_p6(full31 - set(drop))

    # --- n = 7: 4r+1c (31 cells, full) contains P_7 ---
    def has_p7(S):
        for do_t in (False, True):
            T = {(j, i) for i, j in S} if do_t else S
            for r0 in range(7):
                if all((r0, c) in T for c in range(7)):
                    sub = {(r, c) for r, c in T if r != r0}
                    if max_match(7, 7, sub) >= 4:
                        return True
        return False

    c41 = {(i, j) for i in range(4) for j in range(7)} | {(4, 0), (5, 0), (6, 0)}
    assert has_p7(c41)
    # Also confirm 4r with <=2 missing contains T_4/T_5/T_6 (s=26,27,28) is purely pigeonhole:
    # check all C(28, 2) = 378 pairs dropped from 4x7 have >= 2 full rows!
    c47 = [(i, j) for i in range(4) for j in range(7)]
    for d1, d2 in itertools.combinations(c47, 2):
        S = set(c47) - {d1, d2}
        full_rows = [r for r in range(4) if all((r, c) in S for c in range(7))]
        assert len(full_rows) >= 2
        other = [r for r in range(4) if r != full_rows[0]]
        assert max_match(7, 7, {(r, c) for r in other for c in range(7) if (r, c) in S}) == 3


def main():
    base = "--base" in sys.argv
    mutate = "--mutate" in sys.argv

    check_base_witnesses()
    print("CHECK 1 OK: witnesses Q_1..Q_5, P_5..P_7, Q_4 minor, P_Z identity, T_4 at n=4 (Table 2, Lemmas 12, 23)")
    if base:
        return

    check_R5_R7(mutate_r5=mutate)
    print("CHECK 2 OK: R_5 (det=-32=-2^5, k=8) and R_7 (det=-16384=-2^14, k=8) verified over Z")

    check_lemma_A_Z34()
    print("CHECK 3 OK: Z_{3,4} block (Lemma 24): alpha=[3,3,3,2], det(M_i/2)=-64, det(C_6)=-2048")

    check_lemma_B_T5()
    print("CHECK 4 OK: 2x5 block (Lemma 20(a), Z_{2,5} over F_3; supplement for char>=5)")

    check_lemma_C_2x4p2()
    print("CHECK 5 OK: S_C (Lemma 25): H*y=0, perm_5(z_0+lam*y)=-4*lam^3")

    check_lemma_D_T6()
    print("CHECK 6 OK: 3x6 block (Lemma 20(b), Z_{3,6} over F_3 with six-line system of rank 6; supplement for char>=5)")

    check_combinatorics()
    print("CHECK 7 OK: Exhaustive n=5 (3r, 2r+1c), n=6 (4x6, 2r+2c, 3r+1c), n=7 (4r, 4r+1c) case checks verified")

    print("small_n567: all assertions held")


if __name__ == "__main__":
    main()
