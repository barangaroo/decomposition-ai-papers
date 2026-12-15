import numpy as np
from fractions import Fraction
from itertools import product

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

def max_clique_exact(adj, limit_nodes=200000):
    n = adj.shape[0]
    masks = [0] * n
    for i in range(n):
        m = 0
        for j in range(n):
            if adj[i, j]:
                m |= (1 << j)
        masks[i] = m
    best = []
    nodes = [0]
    def expand(cur, cand_mask):
        nonlocal best
        nodes[0] += 1
        if nodes[0] > limit_nodes:
            return
        if not cand_mask:
            if len(cur) > len(best):
                best = list(cur)
            return
        if len(cur) + bin(cand_mask).count("1") <= len(best):
            return
        # Pivot: vertex in cand_mask with max neighbors in cand_mask
        # Simple greedy ordering by bit
        c = cand_mask
        while c:
            if len(cur) + bin(c).count("1") <= len(best):
                return
            lsb = c & -c
            v = lsb.bit_length() - 1
            c ^= lsb
            cur.append(v)
            expand(cur, c & masks[v])
            cur.pop()
    # Order vertices by descending degree for speed
    order = np.argsort(-adj.sum(axis=1))
    inv_order = {old: new for new, old in enumerate(order)}
    adj2 = adj[np.ix_(order, order)]
    masks = [0] * n
    for i in range(n):
        m = 0
        for j in range(n):
            if adj2[i, j]:
                m |= (1 << j)
        masks[i] = m
    expand([], (1 << n) - 1)
    return [int(order[i]) for i in best], nodes[0] <= limit_nodes

def verify_M(vecs, r):
    n = len(vecs)
    T = np.zeros((n, n), dtype=int)
    for t in range(r):
        a = np.array([1 if v[t] == 1 else 0 for v in vecs])
        b = np.array([1 if v[t] == 2 else 0 for v in vecs])
        T += np.outer(a, b)
    assert np.all((T == 0) | (T == 1)), f"T not 0/1! max={T.max()}"
    assert np.all(np.diag(T) == 0), "diag T != 0"
    M = 1 - T
    assert np.all(np.diag(M) == 1)
    for i in range(n):
        for j in range(i+1, n):
            assert not (M[i, j] == 1 and M[j, i] == 1)
    er = exact_rank(M.tolist())
    er_T = exact_rank(T.tolist())
    return M, er, er_T

for r in [3, 4, 5, 6, 7]:
    vecs = list(product([0, 1, 2], repeat=r))
    V = np.array(vecs, dtype=np.int8)
    V1 = (V == 1).astype(np.int16)
    V2 = (V == 2).astype(np.int16)
    C12 = V1 @ V2.T
    C21 = C12.T
    adj_gen = (C12 <= 1) & (C21 <= 1) & ((C12 + C21) >= 1)
    np.fill_diagonal(adj_gen, False)
    adj_tour = ((C12 + C21) == 1)
    np.fill_diagonal(adj_tour, False)

    for mode, adj in [("TOURNAMENT (T+T^T=J-I)", adj_tour), ("GENERAL (T_ij+T_ji in {1,2})", adj_gen)]:
        if r <= 5:
            clq, is_exact = max_clique_exact(adj, limit_nodes=500000)
            tag = "(EXACT)" if is_exact else "(BnB-cap)"
        else:
            # Fast randomized greedy + local search (2-swap)
            best = []
            rng = np.random.default_rng(42)
            trials = 2000 if r == 6 else 500
            for trial in range(trials):
                perm = rng.permutation(len(vecs))
                c = []
                for u in perm:
                    ok = True
                    for w in c:
                        if not adj[u, w]:
                            ok = False
                            break
                    if ok:
                        c.append(int(u))
                if len(c) > len(best):
                    best = c
            clq = best
            tag = f"(RAND {trials}x)"
        chosen = [vecs[i] for i in clq]
        M, er, er_T = verify_M(chosen, r)
        gap = len(chosen) - (2 * er - 2)
        mark = " *** BEATS 2d-2! ***" if gap > 0 else (" (TIES 2d-2)" if gap == 0 else "")
        print(f"r={r} {mode:28s} {tag:12s}: n={len(chosen):2d}, R_real(T)={er_T:2d}, R_real(M)={er:2d}, 2d-2={2*er-2:2d}, i(M)={len(chosen):2d}{mark}")
        if gap > 0:
            print("   WITNESS VECS:", chosen)
