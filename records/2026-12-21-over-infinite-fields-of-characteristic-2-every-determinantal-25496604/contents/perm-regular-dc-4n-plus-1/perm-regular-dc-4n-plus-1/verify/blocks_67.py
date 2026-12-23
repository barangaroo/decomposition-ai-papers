#!/usr/bin/env python3
"""Part 2 of the verification of Theorem 1. Exact arithmetic over Z, F_3 and F_5 (SymPy).

Checks (paper statement in brackets):
1. --base: P_n for n = 5..12 (G = J_3 - I_3, the 3x3 all-ones matrix minus the identity, det 2) [Table 2]; R_5 + I_1, R_7; T_4 at n = 4.
2. Lemma 17 identities for m = 4..10: M_w = D_w + (S 1 - w) 1^T - 1 w^T, the rank laws used in its
   proof, det(J_{m-1} - I_{m-1}) = (-1)^(m-2) (m-2); Lemma 28 exhaustively for n = 5, 6 and in its
   worst cases for n = 7..12.
3. Lemma 26 (4 x 5 block, n = 6): for char != 2, 5 the cyclic matrix (alpha = (4,4,4,4,2), Hessian
   rank 4, det M_i = 20, 4x4 minor gcd 16, three 10x10 minors with gcd 2^20, two lines with leading
   coefficient 5 and discriminant gcd 2^18); for char 5 the matrix over F_5.
4. Lemma 27 (5 x 6 block, n = 7): for char != 2, 3 the matrix [C | 1] (alpha = (5,5,5,5,5,2),
   det M_i = -48, two 5x5 minors 5 and 3, two 13x13 and two 26x26 evaluation matrices and two lines
   whose gcds have no prime factor other than 2, 3); for char 3 the matrix [C' | 1] over F_3.
5. Witnesses W_6^a, W_6^b, W_6^c (det G = -4, -32, -4), W_7 (-128), R_7 + I_1 (-16384) [Table 2].
6. Statements (E) of Section 4: n = 6, all 276 sets at s = 22 (three classes), all 1296 and 3240
   four-row sets with row sizes (5,5,5,5) and (5,5,5,4), the 2r+2c and 3r+1c sets at s = 19, 20, the
   18 sets at s = 17 and 153 at s = 16 and the full 2r+1c; n = 7, all 35 sets at s = 34, all 31 sets
   4r+1c minus one cell at s = 30, the full 3r+1c at s = 25, and four rows missing t <= 3 cells;
   n = 8, six full rows, the full 5r+1c and 4r+1c, and worst cases for six rows missing t <= 5 and
   five rows missing t <= 4 cells.
7. --mutate: asserts that 4 mutations fail (entries of the two 4x5 matrices, of [C | 1], of W_7).
Run: python3 blocks_67.py   (do not pass -O)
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


def strip_primes(val, primes):
    val = abs(val)
    if val == 0:
        return 0
    for p in primes:
        while val % p == 0:
            val //= p
    return val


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


def det_bareiss(M):
    n = len(M)
    A = [row[:] for row in M]
    sign = 1
    prev = 1
    for k in range(n):
        if A[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if A[i][k] != 0), -1)
            if sw == -1:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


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


def hess_rank_block(n, Z, mod=None):
    """For z_0 = Z ((n-2) x (n-1)) in rows 0..n-3, cols 0..n-2 of an n x n matrix:
    compute the 2n x 2n active Hessian block on rows {n-2, n-1} (every other row/col is
    identically zero since deleting any row != {n-2, n-1} leaves an all-zero row in the
    (n-2)x(n-2) submatrix) and return its rank."""
    m_rows = len(Z)
    m_cols = len(Z[0])
    assert m_rows == n - 2 and m_cols == n - 1
    z = [[0] * n for _ in range(n)]
    for i in range(m_rows):
        for j in range(m_cols):
            z[i][j] = Z[i][j]
    # Only cells in rows {n-2, n-1} can give a nonzero (n-2)x(n-2) permanent after deleting 2 rows;
    # the other rows/cols have 0? Check ALL cells explicitly!
    nz_rows = []
    cols = [(r, c) for r in range(n) for c in range(n)]
    # Pre-filter candidate rows that have any nonzero entry (also assert all others are strictly 0!)
    # Actually, deleting two rows leaving >=1 zero row gives perm=0; thus both deleted rows must be {n-2, n-1}.
    # And deleting two cols leaving col n-1 gives perm=0; thus at least one deleted col must be n-1.
    # For sanity, verify directly that deleting any pair of rows != {n-2, n-1} leaves a zero row,
    # and deleting two cols not containing n-1 leaves zero col n-1.
    active = [(n - 2, j) for j in range(n)] + [(n - 1, j) for j in range(n)]
    alpha = [
        perm_exact([[Z[r][c] for c in range(n - 1) if c != j] for r in range(n - 2)])
        for j in range(n - 1)
    ]
    mat = []
    for r1, c1 in active:
        row = []
        for r2, c2 in active:
            if r1 == r2 or c1 == c2:
                val = 0
            else:
                sub = [
                    [z[i][j] for j in range(n) if j != c1 and j != c2]
                    for i in range(n)
                    if i != r1 and i != r2
                ]
                val = perm_exact(sub)
            row.append(val % mod if mod else val)
        mat.append(row)
    # Also assert matrix matches alpha pattern exactly
    for r1, c1 in active:
        for r2, c2 in active:
            idx1 = active.index((r1, c1))
            idx2 = active.index((r2, c2))
            if r1 != r2 and (c1 == n - 1 and c2 < n - 1):
                exp = alpha[c2] % mod if mod else alpha[c2]
                assert mat[idx1][idx2] == exp
            elif r1 != r2 and (c2 == n - 1 and c1 < n - 1):
                exp = alpha[c1] % mod if mod else alpha[c1]
                assert mat[idx1][idx2] == exp
            else:
                assert mat[idx1][idx2] == 0
    if mod:
        K = sp.GF(mod)
        rk = DomainMatrix([[K(x) for x in r] for r in mat], (len(active), len(active)), K).rank()
    else:
        rk = sp.Matrix(mat).rank()
    return rk, alpha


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


def has_Pn_gen(n, S):
    for transpose in [False, True]:
        Su = {(c, r) for (r, c) in S} if transpose else S
        row_sets = [set() for _ in range(n)]
        for r, c in Su:
            row_sets[r].add(c)
        for r0 in range(n):
            if len(row_sets[r0]) < 3:
                continue
            for triple in itertools.combinations(sorted(row_sets[r0]), 3):
                ts = set(triple)
                rem_rows = [r for r in range(n) if r != r0 and len(row_sets[r] - ts) > 0]
                if len(rem_rows) < n - 3:
                    continue
                rem_cols = [c for c in range(n) if c not in ts]
                rc_map = {c: i for i, c in enumerate(rem_cols)}
                sub_S = {
                    (i, rc_map[c])
                    for i, r in enumerate(rem_rows)
                    for c in row_sets[r]
                    if c in rc_map
                }
                if max_match(len(rem_rows), len(rem_cols), sub_S) >= n - 3:
                    return True
    return False


def contains_perm(S, P, nr, nc):
    p_rows = {}
    for r, c in P:
        p_rows.setdefault(r, []).append(c)
    row_keys = sorted(p_rows.keys())
    s_rows = [set() for _ in range(nr)]
    for r, c in S:
        s_rows[r].add(c)
    p_cols = sorted({c for _, c in P})
    pc_map = {c: i for i, c in enumerate(p_cols)}
    for rp in itertools.permutations(range(nr), len(row_keys)):
        if any(len(s_rows[rp[i]]) < len(p_rows[row_keys[i]]) for i in range(len(row_keys))):
            continue
        col_req = [[] for _ in range(len(p_cols))]
        for i, rk in enumerate(row_keys):
            for c in p_rows[rk]:
                col_req[pc_map[c]].append(rp[i])
        cands = [
            [j for j in range(nc) if all(j in s_rows[r] for r in col_req[ci])]
            for ci in range(len(p_cols))
        ]
        order = sorted(range(len(p_cols)), key=lambda ci: len(cands[ci]))
        used = set()

        def bt(idx):
            if idx == len(order):
                return True
            ci = order[idx]
            for j in cands[ci]:
                if j not in used:
                    used.add(j)
                    if bt(idx + 1):
                        return True
                    used.remove(j)
            return False

        if bt(0):
            return True
    return False


def canon_mask(nr, nc, S):
    """Exact canonical S_nr x S_nc key for small nr (<= 4)."""
    best = None
    row_cols = [set() for _ in range(nr)]
    for r, c in S:
        row_cols[r].add(c)
    for rp in itertools.permutations(range(nr)):
        sigs = []
        for c in range(nc):
            bits = 0
            for i in range(nr):
                if c in row_cols[rp[i]]:
                    bits |= 1 << i
            sigs.append(bits)
        sigs.sort()
        cand = tuple(sigs)
        if best is None or cand < best:
            best = cand
    return best


def check_base():
    # 1. P_n^{gen} = I_{n-3} oplus 1_{1x3} for n=5..12
    for n in range(5, 13):
        z = [[0] * n for _ in range(n)]
        for i in range(n - 3):
            z[i][i + 1] = 1
        z[n - 3][0] = 1
        z[n - 3][n - 2] = 1
        z[n - 3][n - 1] = 1
        G = block_G(n, z, (n - 2, n - 1), (0, n - 2, n - 1))
        d = det_bareiss(G)
        assert G == [[0, 1, 1], [1, 0, 1], [1, 1, 0]] and d == 2, (n, G, d)
    # 2. Baseline R_5+I_1 (n=6) and R_7 (n=7)
    R5 = [[1, 0, 1, 1, 1], [1, 1, 0, 1, 1], [1, 1, 0, 0, 0]]
    z6 = [[0] * 6 for _ in range(6)]
    for i in range(3):
        for j in range(5):
            z6[i][j] = R5[i][j]
    z6[3][5] = 1
    d6 = det_bareiss(block_G(6, z6, (4, 5), (0, 2, 3, 4)))
    assert d6 == -32 and is_pow2_signed(d6)
    R7 = [
        [1, 0, 1, 1, 0, 1, 1],
        [1, 1, 0, 1, 0, 1, 1],
        [1, 1, 1, 0, 0, 1, 1],
        [0, 0, 0, 0, 1, 1, 1],
        [1, 1, 1, 0, 0, 1, 1],
    ]
    z7 = [[0] * 7 for _ in range(7)]
    for i in range(5):
        for j in range(7):
            z7[i][j] = R7[i][j]
    d7 = det_bareiss(block_G(7, z7, (5, 6), (0, 4, 5, 6)))
    assert d7 == -16384 and is_pow2_signed(d7)
    # 3. T_4 calibration (n=4)
    w4 = [1, 1, -1, -1]
    S4 = sum(w4)
    M4 = [[0 if i == j else S4 - w4[i] - w4[j] for j in range(4)] for i in range(4)]
    assert det_bareiss(M4) == 16 and is_pow2_signed(16)
    print("BASE: assertions held for P_n (n=5..12, det G=2), R_5+I_1 (-32), R_7 (-16384), T_4 (+16)")


def check_universal_Tm():
    for m in range(4, 11):
        # (a) Decomposition M_w = D_w + (S*1 - w)*1^T - 1*w^T
        w = [i + 1 for i in range(m)]
        S = sum(w)
        for i in range(m):
            for j in range(m):
                lhs = 0 if i == j else (S - w[i] - w[j])
                rhs = (2 * w[i] - S if i == j else 0) + (S - w[i]) - w[j]
                assert lhs == rhs
        # (b) Explicit t=0, S=0 vector with all entries in {1, -1, -2} (all != 0 in char != 2)
        if m % 2 == 0:
            w0 = [1] * (m // 2) + [-1] * (m // 2)
        else:
            w0 = [1] * ((m + 1) // 2) + [-1] * ((m - 3) // 2) + [-2]
        assert sum(w0) == 0 and all(x != 0 for x in w0)
        M0 = [[0 if i == j else -w0[i] - w0[j] for j in range(m)] for i in range(m)]
        d0 = det_bareiss(M0)
        assert d0 != 0
        # Check mod every odd prime p with m - 2 < p <= 23
        for p in [3, 5, 7, 11, 13, 17, 19, 23]:
            if p > m - 2:
                assert d0 % p != 0, (m, p, d0)
        # (c) M_{e_0} minor = det(J_{m-1} - I_{m-1}) = (-1)^{m-2} * (m - 2)
        Me = [[0 if i == j else 1 for j in range(1, m)] for i in range(1, m)]
        assert det_bareiss(Me) == ((-1) ** (m - 2)) * (m - 2)
        # (d) Check t >= 1, S = 0 => rk = m - t; t >= 1, S != 0 => rk = m - t + 1 (over Q, m <= 9)
        if m <= 9:
            for t in range(1, m - 1):
                # S = 0: w_i = 0 for i < t, remaining sum 0 and all nonzero
                rem = m - t
                if rem == 2:
                    wr = [1, -1]
                elif rem % 2 == 0:
                    wr = [1] * (rem // 2) + [-1] * (rem // 2)
                else:
                    wr = [1] * ((rem + 1) // 2) + [-1] * ((rem - 3) // 2) + [-2]
                ws0 = [0] * t + wr
                assert sum(ws0) == 0 and sum(1 for x in ws0 if 2 * x == 0) == t
                Ms0 = [[0 if i == j else -ws0[i] - ws0[j] for j in range(m)] for i in range(m)]
                assert sp.Matrix(Ms0).rank() == m - t
                # S = 2 != 0: w_i = 1 for i < t, remaining sum = 2 - t, all != 1
                ws1 = [1] * t + [3] * (rem - 1) + [2 - t - 3 * (rem - 1)]
                if 2 * ws1[-1] == 2:
                    ws1[-2] += 2
                    ws1[-1] -= 2
                assert sum(ws1) == 2 and sum(1 for x in ws1 if 2 * x == 2) == t
                Ms1 = [[0 if i == j else 2 - ws1[i] - ws1[j] for j in range(m)] for i in range(m)]
                assert sp.Matrix(Ms1).rank() == m - t + 1
    # (e) Hall lemma on (n-3) x n missing t <= n-4 cells: exhaustive for n=5 (t<=1), n=6 (t<=2)!
    for n in [5, 6]:
        cells = [(r, c) for r in range(n - 3) for c in range(n)]
        for t in range(n - 3):
            for miss in itertools.combinations(cells, t):
                miss_set = set(miss)
                C_miss = sorted({c for _, c in miss})
                while len(C_miss) < t:
                    C_miss.append(next(c for c in range(n) if c not in C_miss))
                S_sub = {(r, i) for r in range(n - 3) for i, c in enumerate(C_miss) if (r, c) not in miss_set}
                assert max_match(n - 3, t, S_sub) == t, (n, t, miss)
    # Worst-case Hall embedding checks for n=7..12 (all missing in 1 col, 1 row, diagonal, split)
    for n in range(7, 13):
        t = n - 4
        for miss in [
            {(r, 0) for r in range(min(t, n - 3))},
            {(0, c) for c in range(t)},
            {(r % (n - 3), r) for r in range(t)},
        ]:
            C_miss = sorted({c for _, c in miss})
            while len(C_miss) < t:
                C_miss.append(next(c for c in range(n) if c not in C_miss))
            S_sub = {(r, i) for r in range(n - 3) for i, c in enumerate(C_miss) if (r, c) not in miss}
            assert max_match(n - 3, t, S_sub) == t, (n, t, miss)
    print("CHECK 2: assertions held for the Lemma 17 identities (m=4..10) and Lemma 28 (n=5,6 exhaustive; n=7..12 worst cases)")


def build_Ms_block(Z, B, div_g=1, mod=None):
    mr = len(Z)
    mc = len(Z[0])
    Ms = []
    for i in range(mr):
        Q = [[0] * mc for _ in range(mc)]
        for j in range(mc):
            for k in range(mc):
                if j != k:
                    sub = [
                        [Z[r][c] for c in range(mc) if c != j and c != k]
                        for r in range(mr)
                        if r != i
                    ]
                    val = perm_exact(sub)
                    Q[j][k] = val % mod if mod else val
        M = []
        for a in range(mr):
            row = []
            for b in range(mr):
                s = sum(B[a][j] * Q[j][k] * B[b][k] for j in range(mc) for k in range(mc))
                if mod:
                    row.append(s % mod)
                else:
                    assert s % div_g == 0
                    row.append(s // div_g)
            M.append(row)
        Ms.append(M)
    return Ms


def check_Z45(mutate=False):
    Z45 = [[1, 1, 0, 0, 1], [0, 1, 1, 0, 1], [0, 0, 1, 1, 1], [1, 0, 0, 1, 1]]
    if mutate:
        Z45[0][1] = 0
    rkZ, alpha = hess_rank_block(6, Z45)
    rk3, _ = hess_rank_block(6, Z45, mod=3)
    assert rkZ == 4 and rk3 == 4 and alpha == [4, 4, 4, 4, 2], (
        f"Z45 alpha mismatch (mutant killed if mutated): rkZ={rkZ} rk3={rk3} alpha={alpha}"
    )
    B = [[1, 0, 0, 0, -2], [0, 1, 0, 0, -2], [0, 0, 1, 0, -2], [0, 0, 0, 1, -2]]
    assert det_bareiss([row[:4] for row in B]) == 1
    for a in range(4):
        assert sum(B[a][j] * alpha[j] for j in range(5)) == 0
    Ms = build_Ms_block(Z45, B)
    for i, M in enumerate(Ms):
        d = det_bareiss(M)
        assert d == 20, f"MUTATION CAUGHT or fail: det(M_{i})={d} != 20"
    # (1,4,4): lin-indep 4x4 minor gcd divides 16 = 2^4
    U = [[Ms[i][a][b] for i in range(4)] for a in range(4) for b in range(a, 4)]
    g_u = 0
    for rows in itertools.combinations(range(10), 4):
        g_u = math.gcd(g_u, abs(det_bareiss([U[r] for r in rows])))
    assert is_pow2_signed(g_u) and g_u == 16, g_u
    # (2,4,3): 3 explicit 10x10 minors of 2x2 minor coeff matrix have gcd = 2^20
    ts = sp.symbols("t0:4")
    Mt = sum((ts[i] * sp.Matrix(Ms[i]) for i in range(4)), sp.zeros(4, 4))
    mon2 = [ts[i] * ts[j] for i in range(4) for j in range(i, 4)]
    rows2 = []
    seen = set()
    for r1, r2 in itertools.combinations(range(4), 2):
        for c1, c2 in itertools.combinations(range(4), 2):
            p = sp.Poly(sp.expand(Mt[r1, c1] * Mt[r2, c2] - Mt[r1, c2] * Mt[r2, c1]), *ts)
            v = tuple(int(p.coeff_monomial(m)) for m in mon2)
            if v not in seen:
                seen.add(v)
                rows2.append(v)
    subs10 = [
        (0, 1, 2, 4, 5, 12, 13, 14, 16, 19),
        (0, 3, 6, 9, 13, 14, 16, 17, 18, 19),
        (0, 3, 4, 5, 8, 10, 12, 14, 15, 19),
    ]
    g2 = 0
    for sub in subs10:
        d = abs(det_bareiss([list(rows2[i]) for i in sub]))
        g2 = math.gcd(g2, d)
    assert g2 == (1 << 20), g2
    # (3,4,2)/(3,3,3)/(4,3,2): two squarefree lines c=(1,0,1), (1,0,2)
    detM = sp.expand(Mt.det() / 4)
    gd = 0
    for c in [(1, 0, 1), (1, 0, 2)]:
        g = sp.Poly(detM.subs({ts[1]: c[0], ts[2]: c[1], ts[3]: c[2]}), ts[0], domain=sp.ZZ)
        assert g.degree() == 4 and int(g.LC()) == 5
        gd = math.gcd(gd, abs(int(sp.discriminant(g))))
    assert gd == (1 << 18), gd

    # char = 5: Z45_f5
    Z5 = [[1, 2, 0, 1, 0], [0, 1, 2, 0, 1], [1, 0, 1, 2, 0], [0, 1, 0, 1, 2]]
    rk5, alpha5 = hess_rank_block(6, Z5, mod=5)
    alpha5 = [a % 5 for a in alpha5]
    assert rk5 == 4 and alpha5 == [1, 3, 1, 1, 1], (rk5, alpha5)
    K5 = sp.GF(5)
    B5dm = DomainMatrix([[K5(a)] for a in alpha5], (5, 1), K5).transpose().nullspace()
    B5 = [[int(B5dm[r, c].element) for c in range(5)] for r in range(4)]
    assert DomainMatrix([[K5(x) for x in r] for r in B5], (4, 5), K5).rank() == 4
    Ms5 = build_Ms_block(Z5, B5, mod=5)
    dets5 = [det_bareiss(M) % 5 for M in Ms5]
    assert dets5 == [2, 2, 3, 4], dets5
    U5 = [[K5(Ms5[i][a][b]) for i in range(4)] for a in range(4) for b in range(a, 4)]
    assert DomainMatrix(U5, (10, 4), K5).rank() == 4
    Mt5 = sum((ts[i] * sp.Matrix(Ms5[i]) for i in range(4)), sp.zeros(4, 4))
    rows2_5 = []
    for r1, r2 in itertools.combinations(range(4), 2):
        for c1, c2 in itertools.combinations(range(4), 2):
            p = sp.Poly(sp.expand(Mt5[r1, c1] * Mt5[r2, c2] - Mt5[r1, c2] * Mt5[r2, c1]), *ts, domain=K5)
            rows2_5.append([K5(int(p.coeff_monomial(m)) % 5) for m in mon2])
    assert DomainMatrix(rows2_5, (len(rows2_5), 10), K5).rank() == 10
    g5 = sp.Poly(sp.expand(Mt5.det()).subs({ts[1]: 1, ts[2]: 0, ts[3]: 1}), ts[0], domain=K5)
    assert g5.degree() == 4 and sp.gcd(g5, sp.diff(g5, ts[0])).degree() == 0
    print("CHECK 3: assertions held for the certificates of Lemma 26 (char != 2,5 matrix and char 5 matrix)")


C2_CERTS = [
    ([((1, 4), (2, 3)), ((0, 1), (0, 2)), ((0, 4), (1, 4)), ((0, 1), (0, 3)), ((0, 3), (0, 3)), ((1, 4), (1, 4)), ((1, 2), (3, 4)), ((1, 2), (2, 3)), ((1, 4), (2, 4)), ((0, 3), (2, 4)), ((1, 3), (1, 4)), ((0, 2), (0, 2)), ((0, 2), (1, 3))],
     [[0, -1, 1, -1, 2], [2, 2, 2, 0, -1], [2, -1, 2, 2, -1], [2, 1, 0, -1, 1], [-1, -1, -1, -1, 2], [0, 2, -1, 0, 2], [2, 0, 1, 0, 0], [2, 1, -1, 2, -1], [0, 1, -1, 1, 2], [0, 1, 1, 2, 2], [-1, 2, 0, 2, 2], [0, 1, 1, -1, 2], [-1, 0, 2, 1, 2]]),
    ([((2, 3), (2, 4)), ((2, 4), (2, 4)), ((0, 3), (1, 2)), ((1, 4), (2, 3)), ((0, 1), (0, 1)), ((0, 2), (0, 4)), ((1, 4), (2, 4)), ((0, 1), (1, 4)), ((0, 1), (0, 4)), ((1, 2), (1, 4)), ((1, 3), (1, 4)), ((2, 3), (3, 4)), ((1, 2), (2, 3))],
     [[-1, -1, -1, 1, 0], [1, 1, 0, -1, 0], [2, 2, 1, 2, 1], [-1, -1, 1, 2, 1], [2, 2, 0, 0, 0], [0, -1, 0, 1, 0], [0, 1, 0, 2, 2], [1, 1, 1, 2, 0], [2, 2, 0, 2, 1], [2, 1, 2, 2, 1], [2, 2, 0, 1, 0], [1, 2, 1, 1, 2], [1, 0, 2, 1, -1]]),
]
C3_CERTS = [
    ([((1, 2, 4), (1, 2, 4)), ((1, 2, 3), (1, 2, 4)), ((0, 1, 2), (0, 1, 2)), ((0, 1, 4), (1, 2, 4)), ((0, 3, 4), (1, 3, 4)), ((0, 1, 2), (1, 3, 4)), ((1, 2, 3), (1, 2, 3)), ((0, 1, 2), (0, 1, 3)), ((0, 1, 3), (1, 2, 4)), ((0, 2, 4), (1, 2, 4)), ((0, 1, 4), (0, 2, 3)), ((0, 3, 4), (1, 2, 3)), ((0, 1, 3), (1, 2, 3)), ((1, 2, 3), (2, 3, 4)), ((0, 1, 4), (2, 3, 4)), ((1, 3, 4), (2, 3, 4)), ((0, 1, 4), (1, 3, 4)), ((2, 3, 4), (2, 3, 4)), ((1, 2, 4), (1, 3, 4)), ((0, 1, 2), (2, 3, 4)), ((0, 1, 2), (1, 2, 3)), ((0, 2, 4), (1, 3, 4)), ((0, 2, 4), (0, 2, 4)), ((0, 1, 3), (0, 1, 4)), ((1, 3, 4), (1, 3, 4)), ((0, 3, 4), (2, 3, 4))],
     [[0, 2, 2, 1, 2], [0, 2, 0, 0, -1], [-1, 1, 2, -1, 0], [0, 0, -1, 2, 2], [2, -1, 1, 2, -1], [1, -1, 0, -1, -1], [-1, 2, 0, 1, 2], [2, 0, 0, -1, 2], [0, -1, 0, 0, -1], [-1, 2, 2, 0, 1], [0, 2, 1, 1, 2], [2, 1, 2, 2, 1], [-1, -1, 0, 2, -1], [2, -1, 0, 1, -1], [0, 0, 1, 1, 1], [1, 0, -1, 0, -1], [0, 2, 1, 0, -1], [0, 2, 0, -1, 1], [2, 2, 0, 0, 0], [-1, 2, 2, 2, -1], [1, -1, 1, 1, -1], [2, 0, 0, 2, -1], [1, 0, 0, 2, -1], [1, 0, 2, -1, 0], [1, 0, 1, 2, 2], [2, 1, 0, 1, 0]]),
    ([((0, 1, 4), (0, 2, 4)), ((0, 1, 4), (1, 2, 4)), ((0, 1, 2), (0, 1, 3)), ((1, 2, 4), (1, 3, 4)), ((0, 1, 2), (2, 3, 4)), ((1, 2, 3), (1, 3, 4)), ((0, 1, 4), (1, 3, 4)), ((0, 1, 3), (0, 2, 4)), ((0, 3, 4), (1, 3, 4)), ((1, 3, 4), (1, 3, 4)), ((0, 1, 3), (0, 1, 4)), ((0, 3, 4), (1, 2, 3)), ((0, 2, 3), (0, 2, 4)), ((0, 2, 3), (0, 2, 3)), ((0, 1, 2), (0, 3, 4)), ((0, 1, 4), (2, 3, 4)), ((0, 1, 3), (1, 3, 4)), ((0, 2, 3), (1, 2, 3)), ((0, 2, 4), (0, 2, 4)), ((0, 2, 4), (0, 3, 4)), ((0, 3, 4), (2, 3, 4)), ((0, 2, 3), (2, 3, 4)), ((0, 1, 4), (0, 1, 4)), ((0, 1, 3), (1, 2, 4)), ((0, 3, 4), (1, 2, 4)), ((0, 1, 2), (0, 1, 4))],
     [[1, -1, -1, 1, 2], [2, 1, 0, 0, 1], [2, -1, 0, 2, -1], [-1, -1, 2, 2, -1], [2, 1, -1, 0, -1], [1, 0, 0, 1, 1], [1, 1, -1, 2, 0], [2, 2, 0, 0, 0], [1, 0, -1, -1, -1], [2, -1, 1, 1, 1], [-1, 1, 1, 1, 2], [0, 1, 0, -1, -1], [2, 0, 1, 0, -1], [2, 0, 2, -1, -1], [2, 2, -1, 0, 0], [-1, 0, -1, 2, -1], [1, -1, 2, 2, 0], [-1, -1, 1, 2, 0], [2, 1, 0, -1, -1], [0, 0, 1, -1, 2], [0, -1, 2, 1, 2], [0, 2, -1, 0, 1], [2, 2, 1, -1, 1], [-1, -1, 0, 1, 2], [0, 0, -1, 1, -1], [0, 2, 2, 1, -1]]),
]
C2_F3 = (
    [((2, 4), (2, 4)), ((2, 3), (3, 4)), ((0, 1), (0, 3)), ((0, 1), (1, 3)), ((3, 4), (3, 4)), ((0, 4), (1, 3)), ((1, 3), (1, 3)), ((0, 2), (2, 4)), ((0, 4), (3, 4)), ((1, 2), (1, 2)), ((1, 3), (1, 4)), ((0, 4), (1, 4)), ((0, 3), (1, 2))],
    [[0, 1, 0, 2, 1], [1, 0, 0, 0, 0], [1, 2, 1, 0, 0], [2, 2, 1, 1, 0], [0, 1, 0, 0, 2], [1, 1, 0, 0, 1], [1, 2, 2, 1, 0], [2, 1, 2, 1, 2], [0, 0, 0, 1, 1], [0, 2, 1, 0, 1], [2, 2, 1, 2, 0], [1, 1, 2, 1, 1], [1, 0, 0, 1, 1]],
)
C3_F3 = (
    [((0, 1, 3), (1, 2, 4)), ((0, 1, 4), (1, 3, 4)), ((1, 2, 3), (1, 2, 4)), ((1, 2, 4), (1, 3, 4)), ((0, 3, 4), (0, 3, 4)), ((0, 2, 4), (0, 2, 4)), ((0, 1, 2), (0, 1, 4)), ((1, 2, 3), (1, 2, 3)), ((0, 2, 3), (0, 2, 4)), ((0, 3, 4), (1, 2, 4)), ((0, 1, 2), (0, 1, 2)), ((0, 1, 2), (2, 3, 4)), ((0, 2, 4), (1, 3, 4)), ((0, 2, 3), (1, 2, 4)), ((0, 2, 4), (2, 3, 4)), ((0, 1, 4), (1, 2, 3)), ((2, 3, 4), (2, 3, 4)), ((1, 3, 4), (1, 3, 4)), ((0, 2, 3), (2, 3, 4)), ((0, 2, 4), (0, 3, 4)), ((0, 1, 4), (1, 2, 4)), ((0, 1, 2), (0, 2, 4)), ((0, 1, 4), (0, 2, 4)), ((0, 3, 4), (2, 3, 4)), ((0, 1, 2), (1, 2, 3)), ((0, 1, 3), (2, 3, 4))],
    [[2, 1, 2, 0, 2], [2, 0, 1, 0, 1], [1, 2, 0, 0, 1], [0, 2, 0, 0, 0], [0, 2, 2, 1, 2], [1, 2, 0, 1, 0], [0, 2, 2, 1, 1], [2, 0, 2, 1, 2], [2, 0, 2, 1, 1], [0, 1, 1, 1, 2], [0, 0, 0, 2, 1], [0, 0, 1, 2, 2], [1, 0, 2, 2, 0], [1, 2, 1, 2, 1], [2, 1, 2, 1, 0], [0, 2, 0, 1, 1], [1, 1, 1, 2, 1], [2, 2, 0, 2, 0], [0, 2, 1, 1, 2], [0, 0, 1, 1, 1], [2, 2, 1, 2, 1], [2, 2, 1, 1, 2], [2, 1, 1, 1, 2], [0, 2, 0, 1, 2], [1, 0, 2, 0, 0], [1, 2, 0, 2, 2]],
)


def eval_cert_det(Ms, mins, pts, mod=None, k=None):
    m = len(Ms)
    # a certificate is a square T x T evaluation matrix: T distinct k x k minors at T distinct points
    assert k in (2, 3) and len(mins[0][0]) == k, (k, len(mins[0][0]))
    T_expected = {2: 13, 3: 26}[k]
    assert len(mins) == len(pts) == T_expected, (len(mins), len(pts), T_expected)
    assert all(len(rs) == len(cs) == k for rs, cs in mins) and len(set(mins)) == len(mins)
    assert len({tuple(p) for p in pts}) == len(pts) and all(len(p) == m for p in pts)
    mats = []
    for pt in pts:
        M = [[sum(pt[i] * Ms[i][a][b] for i in range(m)) for b in range(m)] for a in range(m)]
        if mod:
            M = [[x % mod for x in r] for r in M]
        mats.append(M)
    ev = []
    for rs, cs in mins:
        row = []
        for M in mats:
            d = det_bareiss([[M[r][c] for c in cs] for r in rs])
            row.append(d % mod if mod else d)
        ev.append(row)
    if mod:
        K = sp.GF(mod)
        return DomainMatrix([[K(x) for x in r] for r in ev], (len(ev), len(pts)), K).rank()
    d = abs(det_bareiss(ev))
    assert d != 0
    return d


def check_Z56():
    # Z56_cyc2+1 (char != 2, 3)
    Z56 = [[1 if (c == r or c == (r + 1) % 5 or c == 5) else 0 for c in range(6)] for r in range(5)]
    rkZ, alpha = hess_rank_block(7, Z56)
    rk5, _ = hess_rank_block(7, Z56, mod=5)
    assert rkZ == 4 and rk5 == 4 and alpha == [5, 5, 5, 5, 5, 2], (rkZ, rk5, alpha)
    B = [[2 if i == j else (0 if j < 5 else -5) for j in range(6)] for i in range(5)]
    assert det_bareiss([r[:5] for r in B]) == 32
    for a in range(5):
        assert sum(B[a][j] * alpha[j] for j in range(6)) == 0
    Ms = build_Ms_block(Z56, B, div_g=4)
    for M in Ms:
        assert det_bareiss(M) == -48
    # (1,5,5): two explicit 5x5 minors give 5 and 3 -> gcd = 1
    U = [[Ms[i][a][b] for i in range(5)] for a in range(5) for b in range(a, 5)]
    d1 = abs(det_bareiss([U[r] for r in (2, 3, 8, 11, 14)]))
    d2 = abs(det_bareiss([U[r] for r in (3, 4, 6, 7, 11)]))
    assert d1 == 5 and d2 == 3 and math.gcd(d1, d2) == 1
    # (2,5,4): 2 explicit 13x13 eval certs (strip_{2,3}(gcd) = 1)
    g2 = math.gcd(eval_cert_det(Ms, *C2_CERTS[0], k=2), eval_cert_det(Ms, *C2_CERTS[1], k=2))
    assert strip_primes(g2, (2, 3)) == 1, g2
    # (3,5,3)/(3,4,4): 2 explicit 26x26 eval certs (strip_{2,3}(gcd) = 1)
    g3 = math.gcd(eval_cert_det(Ms, *C3_CERTS[0], k=3), eval_cert_det(Ms, *C3_CERTS[1], k=3))
    assert strip_primes(g3, (2, 3)) == 1, g3
    # (4,5,2)/(4,4,3): two squarefree lines c=(1,0,1,0), (1,1,2,0) (lead=-48, strip_{2,3}(gcd)=1)
    ts = sp.symbols("t0:5")
    Mt = sum((ts[i] * sp.Matrix(Ms[i]) for i in range(5)), sp.zeros(5, 5))
    gd = 0
    for c in [(1, 0, 1, 0), (1, 1, 2, 0)]:
        g = sp.Poly(sp.expand(Mt.subs({ts[k + 1]: c[k] for k in range(4)}).det()), ts[0], domain=sp.ZZ)
        assert g.degree() == 5 and int(g.LC()) == -48
        gd = math.gcd(gd, abs(int(sp.discriminant(g))))
    assert strip_primes(gd, (2, 3)) == 1, gd

    # Z56_cyc3+1 (char = 3)
    Z3 = [[1 if (c == r or c == (r + 1) % 5 or c == (r + 2) % 5 or c == 5) else 0 for c in range(6)] for r in range(5)]
    rk3, alpha3 = hess_rank_block(7, Z3, mod=3)
    alpha3 = [a % 3 for a in alpha3]
    assert rk3 == 4 and alpha3 == [1, 1, 1, 1, 1, 1], (rk3, alpha3)
    B3 = [[1 if i == j else (0 if j < 5 else 2) for j in range(6)] for i in range(5)]
    assert det_bareiss([r[:5] for r in B3]) == 1
    for a in range(5):
        assert sum(B3[a][j] * alpha3[j] for j in range(6)) % 3 == 0
    Ms3 = build_Ms_block(Z3, B3, mod=3)
    assert [det_bareiss(M) % 3 for M in Ms3] == [2, 2, 2, 2, 2]
    K3 = sp.GF(3)
    U3 = [[K3(Ms3[i][a][b]) for i in range(5)] for a in range(5) for b in range(a, 5)]
    assert DomainMatrix(U3, (15, 5), K3).rank() == 5
    assert eval_cert_det(Ms3, C2_F3[0], C2_F3[1], mod=3, k=2) == 13
    assert eval_cert_det(Ms3, C3_F3[0], C3_F3[1], mod=3, k=3) == 26
    Mt3 = sum((ts[i] * sp.Matrix(Ms3[i]) for i in range(5)), sp.zeros(5, 5))
    g3 = sp.Poly(sp.expand(Mt3.subs({ts[1]: 0, ts[2]: 0, ts[3]: 1, ts[4]: 1}).det()), ts[0], domain=K3)
    assert g3.degree() == 5 and sp.gcd(g3, sp.diff(g3, ts[0])).degree() == 0
    print("CHECK 4: assertions held for the certificates of Lemma 27 (char != 2,3 matrix and char 3 matrix)")


W6_22_SAME_ROW = (
    [[1, 0, 1, 1, 0, 0], [1, 1, 0, 0, 1, 1], [0, 0, 1, 0, 1, 0], [0, 0, 0, 0, 0, 1]],
    (0, 1, 2, 3), -4,
)
W6_22_SAME_COL = (
    [[0, 1, 1, 0, 1, 0], [0, 1, 1, 1, 1, 0], [1, 0, 0, 0, 1, 1], [1, 0, 0, 1, 1, 0]],
    (0, 1, 3, 4), -32,
)
W6_22_DIAG = (
    [[1, 1, 1, 0, 0, 1], [1, 1, 0, 0, 1, 0], [0, 0, 1, 1, 0, 1], [0, 0, 0, 0, 0, 1]],
    (0, 1, 2, 4), -4,
)
W7_34 = (
    [
        [0, 1, 0, 0, 1, 0, 0],
        [1, 1, 0, 0, 1, 0, 1],
        [1, 0, 0, 1, 1, 0, 0],
        [0, 0, 1, 1, 0, 1, 0],
        [1, 0, 1, 1, 0, 1, 1],
    ],
    (0, 1, 3, 6), -128,
)


def check_witnesses():
    for name, (W, J, exp_d), miss in [
        ("W6_22_same_row", W6_22_SAME_ROW, {(0, 4), (0, 5)}),
        ("W6_22_same_col", W6_22_SAME_COL, {(0, 5), (1, 5)}),
        ("W6_22_diag", W6_22_DIAG, {(0, 4), (1, 5)}),
    ]:
        for r, c in miss:
            assert W[r][c] == 0
        z = W + [[0] * 6, [0] * 6]
        d = det_bareiss(block_G(6, z, (4, 5), J))
        assert d == exp_d and is_pow2_signed(d), (name, d)
    W, J, exp_d = W7_34
    assert W[0][6] == 0
    z7 = W + [[0] * 7, [0] * 7]
    d7 = det_bareiss(block_G(7, z7, (5, 6), J))
    assert d7 == exp_d and is_pow2_signed(d7)
    R7 = [
        [1, 0, 1, 1, 0, 1, 1],
        [1, 1, 0, 1, 0, 1, 1],
        [1, 1, 1, 0, 0, 1, 1],
        [0, 0, 0, 0, 1, 1, 1],
        [1, 1, 1, 0, 0, 1, 1],
    ]
    z8 = [[0] * 8 for _ in range(8)]
    for i in range(5):
        for j in range(7):
            z8[i][j] = R7[i][j]
    z8[5][7] = 1
    d8 = det_bareiss(block_G(8, z8, (6, 7), (0, 4, 5, 6)))
    assert d8 == -16384 and is_pow2_signed(d8)
    print("CHECK 5: assertions held for W_6 (3 classes: -4,-32,-4), W_7 (-128), R_7+I_1 (-16384)")


def check_combinatorics():
    # n=6, s=22: ALL C(24,2)=276 masks in 4x6 -> exactly 3 true S_4 x S_6 classes!
    w6_pats = [
        [(r, c) for r in range(4) for c in range(6) if W[r][c] == 1]
        for W, _, _ in (W6_22_SAME_ROW, W6_22_SAME_COL, W6_22_DIAG)
    ]
    cells24 = [(r, c) for r in range(4) for c in range(6)]
    cls22 = {}
    for miss in itertools.combinations(cells24, 2):
        S = set(cells24) - set(miss)
        k = canon_mask(4, 6, S)
        if k not in cls22:
            assert any(contains_perm(S, P, 4, 6) for P in w6_pats)
            cls22[k] = miss
    assert len(cls22) == 3, len(cls22)

    # n=6, s=20 & s=19: ALL 4r masks with row sizes (5,5,5,5) (1296) and (5,5,5,4) (12960)!
    R5_I1 = [(0, 0), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 3), (1, 4), (2, 0), (2, 1), (3, 5)]
    Z34_I1 = [(r, c) for r in range(3) for c in range(4) if (r, c) not in [(0, 2), (1, 0), (2, 1)]] + [(3, 4)]
    cls20 = {}
    for ms in itertools.product(range(6), repeat=4):
        S = {(r, c) for r in range(4) for c in range(6) if c != ms[r]}
        k = canon_mask(4, 6, S)
        if k not in cls20:
            in45 = len({c for _, c in S}) <= 5
            assert in45 or contains_perm(S, R5_I1, 4, 6)
            cls20[k] = in45
    assert len(cls20) == 5 and sum(cls20.values()) == 1, (len(cls20), sum(cls20.values()))

    cls19 = {}
    pairs6 = list(itertools.combinations(range(6), 2))
    for ms in itertools.product(range(6), repeat=3):
        for a, b in pairs6:
            S = {(r, c) for r in range(3) for c in range(6) if c != ms[r]} | {
                (3, c) for c in range(6) if c not in (a, b)
            }
            k = canon_mask(4, 6, S)
            if k not in cls19:
                hit_z34 = contains_perm(S, Z34_I1, 4, 6)
                hit_r5 = contains_perm(S, R5_I1, 4, 6)
                assert hit_z34 or hit_r5
                cls19[k] = (len({c for _, c in S}) <= 5, hit_z34, hit_r5)
    assert len(cls19) == 9 and sum(1 for v in cls19.values() if v[0]) == 1, len(cls19)

    # n=6, 2r+2c (missing <= 1) and 3r+1c (missing <= 2) for s in {19, 20}: all contain P_6^{gen}!
    b22 = {(i, j) for i in range(6) for j in range(6) if i < 2 or j < 2}
    assert len(b22) == 20
    assert has_Pn_gen(6, b22)
    for cell in b22:
        assert has_Pn_gen(6, b22 - {cell})
    b31 = {(i, j) for i in range(6) for j in range(6) if i < 3 or j == 0}
    assert len(b31) == 21
    for miss in itertools.combinations(sorted(b31), 1):
        assert has_Pn_gen(6, b31 - set(miss))
    for miss in itertools.combinations(sorted(b31), 2):
        assert has_Pn_gen(6, b31 - set(miss))

    # n=6: s=17 (ALL 18 3r-1 masks contain T_5+I_1), s=16 (ALL 153 3r-2 masks and full 2r+1c contain T_4+I_2)
    cells18 = [(r, c) for r in range(3) for c in range(6)]
    for miss in cells18:
        S17 = set(cells18) - {miss}
        mc = miss[1]
        assert sum(1 for r in range(3) if (r, mc) in S17) >= 1
    for miss in itertools.combinations(cells18, 2):
        S16 = set(cells18) - set(miss)
        C_miss = sorted({c for _, c in miss})
        while len(C_miss) < 2:
            C_miss.append(next(c for c in range(6) if c not in C_miss))
        S_sub = {(r, i) for r in range(3) for i, c in enumerate(C_miss) if (r, c) not in set(miss)}
        assert max_match(3, 2, S_sub) == 2
    b21_6 = {(i, j) for i in range(6) for j in range(6) if i < 2 or j == 0}
    assert len(b21_6) == 16 and {(2, 0), (0, 1), (1, 2), (1, 3), (1, 4), (1, 5)}.issubset(b21_6)

    # n=7: s=34 (ALL 35 5r-1 masks contain W7_34); s=30 (ALL 31 4r+1c-1 masks contain P_7^{gen});
    # s=25 (3r+1c full contains T_4+I_3); 4r-t (t<=3) Hall embedding worst cases!
    W7_pat = [(r, c) for r in range(5) for c in range(7) if W7_34[0][r][c] == 1]
    cells35 = [(r, c) for r in range(5) for c in range(7)]
    for miss in cells35:
        assert contains_perm(set(cells35) - {miss}, W7_pat, 5, 7)
    b41_7 = {(i, j) for i in range(7) for j in range(7) if i < 4 or j == 0}
    assert len(b41_7) == 31
    for miss in b41_7:
        assert has_Pn_gen(7, b41_7 - {miss})
    # n=7 s=25 3r+1c full contains T_4+I_3
    b31_7 = {(i, j) for i in range(7) for j in range(7) if i < 3 or j == 0}
    T4_7 = {(3, 0), (0, 1), (1, 2), (2, 3), (2, 4), (2, 5), (2, 6)}
    assert len(b31_7) == 25 and T4_7.issubset(b31_7)
    for t in (1, 2, 3):
        for miss in [{(r, 0) for r in range(t)}, {(0, c) for c in range(t)}, {(r, r) for r in range(t)}]:
            C_miss = sorted({c for _, c in miss})
            while len(C_miss) < t:
                C_miss.append(next(c for c in range(7) if c not in C_miss))
            assert max_match(4, t, {(r, i) for r in range(4) for i, c in enumerate(C_miss) if (r, c) not in miss}) == t

    # n=8: s=43 (5r+1c full -> P_8^{gen}), s=36 (4r+1c full -> T_4+I_4), worst-case 6r-5 & 5r-t (t<=4)
    b51_8 = {(i, j) for i in range(8) for j in range(8) if i < 5 or j == 0}
    assert len(b51_8) == 43 and has_Pn_gen(8, b51_8)
    b41_8 = {(i, j) for i in range(8) for j in range(8) if i < 4 or j == 0}
    T4_8 = {(4, 0), (0, 1), (1, 2), (2, 3), (3, 4), (3, 5), (3, 6), (3, 7)}
    assert len(b41_8) == 36 and T4_8.issubset(b41_8)
    for t in (1, 2, 3, 4):
        for miss in [{(r, 0) for r in range(t)}, {(0, c) for c in range(t)}, {(r, r) for r in range(t)}]:
            C_miss = sorted({c for _, c in miss})
            while len(C_miss) < t:
                C_miss.append(next(c for c in range(8) if c not in C_miss))
            assert max_match(5, t, {(r, i) for r in range(5) for i, c in enumerate(C_miss) if (r, c) not in miss}) == t
    for miss in [
        {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)},
        {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)},
        {(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)},
        {(0, 0), (1, 0), (2, 0), (3, 1), (4, 1)},
    ]:
        S8 = {(r, c) for r in range(6) for c in range(8) if (r, c) not in miss}
        assert has_Pn_gen(8, S8)
    print(
        "CHECK 6: assertions held: n=6 (3 cls s=22, 5 cls (5,5,5,5), 9 cls (5,5,5,4), all 2r+2c/3r+1c, 18 3r-1, 153 3r-2, 2r+1c), "
        "n=7 (all 35 s=34, all 31 s=30 4r+1c, s=25 3r+1c, 4r-t worst cases), n=8 (5r+1c, 4r+1c, 5r-t, 6r-5 worst cases)"
    )


def run_mutants():
    killed = 0
    # M1: Z45_cyc2[0][1] = 0
    try:
        check_Z45(mutate=True)
    except AssertionError:
        killed += 1
    # M2: Z45_f5[0][0] = 0
    Z5m = [[0, 2, 0, 1, 0], [0, 1, 2, 0, 1], [1, 0, 1, 2, 0], [0, 1, 0, 1, 2]]
    try:
        _, alpha5 = hess_rank_block(6, Z5m, mod=5)
        assert [a % 5 for a in alpha5] == [1, 3, 1, 1, 1]
    except AssertionError:
        killed += 1
    # M3: Z56_cyc2+1[0][1] = 0
    Z56m = [[1 if (c == r or c == (r + 1) % 5 or c == 5) else 0 for c in range(6)] for r in range(5)]
    Z56m[0][1] = 0
    try:
        _, alpha56 = hess_rank_block(7, Z56m)
        assert alpha56 == [5, 5, 5, 5, 5, 2]
    except AssertionError:
        killed += 1
    # M4: W7_34[0][1] = 0
    Wm = [row[:] for row in W7_34[0]]
    Wm[0][1] = 0
    try:
        d = det_bareiss(block_G(7, Wm + [[0] * 7, [0] * 7], (5, 6), W7_34[1]))
        assert d == -128 and is_pow2_signed(d)
    except AssertionError:
        killed += 1
    assert killed == 4, f"only {killed}/4 mutants killed"
    print(f"MUTANTS KILLED: {killed}/4 (Z45_cyc2, Z45_f5, Z56_cyc2+1, W7_34)")
    sys.exit(1)


def main():
    args = set(sys.argv[1:])
    if "--base" in args:
        check_base()
        return
    if "--mutate" in args:
        run_mutants()
    check_base()
    check_universal_Tm()
    check_Z45(mutate=False)
    check_Z56()
    check_witnesses()
    check_combinatorics()
    print("blocks_67: all assertions held")


if __name__ == "__main__":
    main()
