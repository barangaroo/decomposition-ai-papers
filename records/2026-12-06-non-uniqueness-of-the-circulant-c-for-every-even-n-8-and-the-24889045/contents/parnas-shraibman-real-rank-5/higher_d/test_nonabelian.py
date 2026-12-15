import numpy as np
from fractions import Fraction
from itertools import permutations, product

def exact_rank(M):
    A = [[Fraction(int(x)) for x in row] for row in M]
    m, n = len(A), len(A[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        for i in range(r + 1, m):
            if A[i][c] != 0:
                fac = A[i][c] / pv
                for j in range(c, n):
                    A[i][j] -= fac * A[r][j]
        r += 1
    return r

def build_group_from_perms(gens, deg):
    id_p = tuple(range(deg))
    elems = [id_p]
    seen = {id_p}
    q = [id_p]
    while q:
        g = q.pop()
        for h in gens:
            gh = tuple(g[h[i]] for i in range(deg))
            if gh not in seen:
                seen.add(gh)
                elems.append(gh)
                q.append(gh)
    idx = {g: i for i, g in enumerate(elems)}
    n = len(elems)
    mul = [[0]*n for _ in range(n)]
    inv = [0]*n
    for i, g in enumerate(elems):
        gi = [0]*deg
        for k, v in enumerate(g):
            gi[v] = k
        inv[i] = idx[tuple(gi)]
        for j, h in enumerate(elems):
            gh = tuple(g[h[k]] for k in range(deg))
            mul[i][j] = idx[gh]
    return n, mul, inv

def search_cayley(name, n, mul, inv, max_states=100000):
    # Right Cayley matrix: M[g, h] = 1 iff g^{-1} h in S
    # Isolation condition on main diagonal:
    # 0 (identity) in S, and for x != id, not both x and x^{-1} in S.
    # In particular, elements of order 2 (x == x^{-1}) CANNOT be in S!
    seen = set()
    pairs = []
    for x in range(1, n):
        ix = inv[x]
        if ix == x:
            continue
        if x in seen or ix in seen:
            continue
        seen.add(x); seen.add(ix)
        pairs.append((x, ix))
    # Precompute permutation matrices P_x where P_x[g, h] = 1 iff g^{-1} h = x (i.e. h = g*x)
    Ps = []
    for x in range(n):
        P = np.zeros((n, n), dtype=np.float64)
        for g in range(n):
            P[g, mul[g][x]] = 1.0
        Ps.append(P)
    
    # Actually we can work mod a large prime p = 1000003? No, rank over R could be smaller than mod p? No, rank mod p <= rank over Q <= rank over R!
    # Wait: rank over Q = rank over R for {0,1} matrices! And rank mod p <= rank over Q, with equality for almost all p.
    # So float SVD or rank mod 1000003 is fast, then exact_rank verifies!
    tot = 3**len(pairs)
    best_r = n + 1
    best_S = None
    if tot <= max_states:
        # Exhaustive DFS with symmetry breaking (first nonzero is +x)
        def dfs(idx, cur_M, cur_S, broken):
            nonlocal best_r, best_S
            if idx == len(pairs):
                r = int(np.linalg.matrix_rank(cur_M, tol=1e-7))
                if r < best_r:
                    best_r = r
                    best_S = list(cur_S)
                return
            x, ix = pairs[idx]
            dfs(idx + 1, cur_M, cur_S, broken)
            cur_S.append(x)
            dfs(idx + 1, cur_M + Ps[x], cur_S, True)
            cur_S.pop()
            if broken:
                cur_S.append(ix)
                dfs(idx + 1, cur_M + Ps[ix], cur_S, True)
                cur_S.pop()
        dfs(0, Ps[0].copy(), [0], False)
        mode = f"EXACT ({len(pairs)} pairs)"
    else:
        rng = np.random.default_rng(42)
        for _ in range(15000):
            cur_S = [0]
            cur_M = Ps[0].copy()
            for x, ix in pairs:
                c = rng.integers(0, 3)
                if c == 1:
                    cur_S.append(x); cur_M += Ps[x]
                elif c == 2:
                    cur_S.append(ix); cur_M += Ps[ix]
            r = int(np.linalg.matrix_rank(cur_M, tol=1e-7))
            if r < best_r:
                best_r = r
                best_S = list(cur_S)
        mode = f"RAND15k ({len(pairs)} pairs)"
    # Exact verify
    M = np.zeros((n, n), dtype=int)
    for x in best_S:
        for g in range(n):
            M[g, mul[g][x]] = 1
    assert np.all(np.diag(M) == 1)
    assert not np.any((M & M.T) - np.eye(n, dtype=int) > 0)
    er = exact_rank(M.tolist())
    gap = n - (2 * er - 2)
    mark = " *** BEATS 2d-2! ***" if gap > 0 else (" (TIES 2d-2)" if gap == 0 else "")
    print(f"{name:18s} (N={n:2d}) {mode:18s}: min_rank={er:2d}, 2d-2={2*er-2:2d}, i={n:2d}, |S|={len(best_S)}{mark}")

# Build non-abelian groups of small orders:
# A4 (12)
n, mul, inv = build_group_from_perms([(1,2,0,3), (1,0,3,2)], 4)
search_cayley("A4", n, mul, inv)

# D12 (12): rot by 6, flip
n, mul, inv = build_group_from_perms([(1,2,3,4,5,0), (0,5,4,3,2,1)], 6)
search_cayley("D12", n, mul, inv)

# Dic12 = Q12 (12): a^6=1, b^2=a^3, bab^{-1}=a^{-1}
# Represent as regular action on 12 elems: (i, j) with i in Z6, j in Z2
def build_semidirect(order, mul_fn):
    mul = [[mul_fn(i, j) for j in range(order)] for i in range(order)]
    inv = [0]*order
    for i in range(order):
        for j in range(order):
            if mul[i][j] == 0:
                inv[i] = j
    return order, mul, inv

# Dic12: elem = i + 6*j, i in 0..5, j in 0..1
def mul_dic12(u, v):
    i1, j1 = u % 6, u // 6
    i2, j2 = v % 6, v // 6
    if j1 == 0:
        return ((i1 + i2) % 6) + 6 * j2
    else:
        i = (i1 - i2 + (3 if j2 == 1 else 0)) % 6
        return i + 6 * (1 - j2)
search_cayley("Dic12", *build_semidirect(12, mul_dic12))

# D14 (14)
n, mul, inv = build_group_from_perms([(1,2,3,4,5,6,0), (0,6,5,4,3,2,1)], 7)
search_cayley("D14", n, mul, inv)

# D16 (16)
n, mul, inv = build_group_from_perms([(1,2,3,4,5,6,7,0), (0,7,6,5,4,3,2,1)], 8)
search_cayley("D16", n, mul, inv)

# Q16 (16): a^8=1, b^2=a^4, bab^{-1}=a^{-1}
def mul_q16(u, v):
    i1, j1 = u % 8, u // 8
    i2, j2 = v % 8, v // 8
    if j1 == 0:
        return ((i1 + i2) % 8) + 8 * j2
    else:
        return ((i1 - i2 + (4 if j2 == 1 else 0)) % 8) + 8 * (1 - j2)
search_cayley("Q16", *build_semidirect(16, mul_q16))

# QD16 (16): a^8=1, b^2=1, bab^{-1}=a^3
def mul_qd16(u, v):
    i1, j1 = u % 8, u // 8
    i2, j2 = v % 8, v // 8
    if j1 == 0:
        return ((i1 + i2) % 8) + 8 * j2
    else:
        return ((i1 + 3*i2) % 8) + 8 * (1 - j2)
search_cayley("QD16", *build_semidirect(16, mul_qd16))

# M16 (16): a^8=1, b^2=1, bab^{-1}=a^5
def mul_m16(u, v):
    i1, j1 = u % 8, u // 8
    i2, j2 = v % 8, v // 8
    if j1 == 0:
        return ((i1 + i2) % 8) + 8 * j2
    else:
        return ((i1 + 5*i2) % 8) + 8 * (1 - j2)
search_cayley("M16", *build_semidirect(16, mul_m16))

# Z4 x| Z4 (16): b a b^{-1} = a^{-1}
def mul_z4z4(u, v):
    i1, j1 = u % 4, u // 4
    i2, j2 = v % 4, v // 4
    sgn = 1 if j1 % 2 == 0 else -1
    return ((i1 + sgn*i2) % 4) + 4 * ((j1 + j2) % 4)
search_cayley("Z4:Z4", *build_semidirect(16, mul_z4z4))

# Q8 x Z2 (16)
def mul_q8(u, v):
    i1, j1 = u % 4, u // 4
    i2, j2 = v % 4, v // 4
    if j1 == 0:
        return ((i1 + i2) % 4) + 4 * j2
    else:
        return ((i1 - i2 + (2 if j2 == 1 else 0)) % 4) + 4 * (1 - j2)
def mul_q8z2(u, v):
    q1, z1 = u % 8, u // 8
    q2, z2 = v % 8, v // 8
    return mul_q8(q1, q2) + 8 * ((z1 + z2) % 2)
search_cayley("Q8xZ2", *build_semidirect(16, mul_q8z2))

# D8 x Z2 (16)
def mul_d8(u, v):
    i1, j1 = u % 4, u // 4
    i2, j2 = v % 4, v // 4
    if j1 == 0:
        return ((i1 + i2) % 4) + 4 * j2
    else:
        return ((i1 - i2) % 4) + 4 * (1 - j2)
def mul_d8z2(u, v):
    q1, z1 = u % 8, u // 8
    q2, z2 = v % 8, v // 8
    return mul_d8(q1, q2) + 8 * ((z1 + z2) % 2)
search_cayley("D8xZ2", *build_semidirect(16, mul_d8z2))

# D18 (18)
n, mul, inv = build_group_from_perms([(1,2,3,4,5,6,7,8,0), (0,8,7,6,5,4,3,2,1)], 9)
search_cayley("D18", n, mul, inv)

# (Z3 x Z3) : Z2 (18) generalized dihedral
def mul_z3z3_z2(u, v):
    a1, b1, c1 = u % 3, (u // 3) % 3, u // 9
    a2, b2, c2 = v % 3, (v // 3) % 3, v // 9
    sgn = 1 if c1 == 0 else -1
    return ((a1 + sgn*a2) % 3) + 3 * ((b1 + sgn*b2) % 3) + 9 * ((c1 + c2) % 2)
search_cayley("(Z3xZ3):Z2", *build_semidirect(18, mul_z3z3_z2))

# S3 x Z3 (18)
def mul_s3(u, v):
    i1, j1 = u % 3, u // 3
    i2, j2 = v % 3, v // 3
    sgn = 1 if j1 == 0 else -1
    return ((i1 + sgn*i2) % 3) + 3 * ((j1 + j2) % 2)
def mul_s3z3(u, v):
    s1, z1 = u % 6, u // 6
    s2, z2 = v % 6, v // 6
    return mul_s3(s1, s2) + 6 * ((z1 + z2) % 3)
search_cayley("S3xZ3", *build_semidirect(18, mul_s3z3))

# F20 = Z5 : Z4 (20)
def mul_f20(u, v):
    a1, b1 = u % 5, u // 5
    a2, b2 = v % 5, v // 5
    pw = pow(2, b1, 5)
    return ((a1 + pw * a2) % 5) + 5 * ((b1 + b2) % 4)
search_cayley("F20=Z5:Z4", *build_semidirect(20, mul_f20))

# Z7 : Z3 (21)
def mul_z7z3(u, v):
    a1, b1 = u % 7, u // 7
    a2, b2 = v % 7, v // 7
    pw = pow(2, b1, 7)
    return ((a1 + pw * a2) % 7) + 7 * ((b1 + b2) % 3)
search_cayley("Z7:Z3", *build_semidirect(21, mul_z7z3))

# S4 (24)
n, mul, inv = build_group_from_perms([(1,2,3,0), (1,0,2,3)], 4)
search_cayley("S4", n, mul, inv)

# SL(2,3) (24)
# Build via 2x2 matrices mod 3 with det 1
mats = []
for a,b,c,d in product(range(3), repeat=4):
    if (a*d - b*c) % 3 == 1:
        mats.append((a,b,c,d))
midx = {m: i for i, m in enumerate(mats)}
def mul_sl23(u, v):
    a1,b1,c1,d1 = mats[u]
    a2,b2,c2,d2 = mats[v]
    res = ((a1*a2+b1*c2)%3, (a1*b2+b1*d2)%3, (c1*a2+d1*c2)%3, (c1*b2+d1*d2)%3)
    return midx[res]
search_cayley("SL(2,3)", *build_semidirect(24, mul_sl23))
