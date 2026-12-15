import numpy as np
from fractions import Fraction
from itertools import combinations, product
from pysat.solvers import Cadical195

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

def kernel(M):
    # Remove all-zero rows/cols and duplicate rows/cols
    M = np.asarray(M, dtype=int)
    rows = []
    seen = set()
    for r in M:
        t = tuple(r.tolist())
        if any(t) and t not in seen:
            seen.add(t)
            rows.append(t)
    if not rows:
        return np.zeros((0, 0), dtype=int)
    M1 = np.array(rows, dtype=int)
    cols = []
    seen = set()
    for j in range(M1.shape[1]):
        t = tuple(M1[:, j].tolist())
        if any(t) and t not in seen:
            seen.add(t)
            cols.append(t)
    return np.array(cols, dtype=int).T

def max_rect_area(M):
    # Exact max area of all-1s submatrix by branching over rows (or cols, whichever smaller)
    m, n = M.shape
    if m > n:
        M = M.T
        m, n = n, m
    row_masks = [0] * m
    for i in range(m):
        mask = 0
        for j in range(n):
            if M[i, j]:
                mask |= (1 << j)
        row_masks[i] = mask
    best = 0
    # Generate all distinct intersections of row_masks (closure system!)
    # Even simpler: BFS over distinct bitmasks of column sets, mapping mask -> count of rows containing it
    # Wait: number of maximal rectangles can be small!
    seen = {(1 << n) - 1: 0}
    queue = [(1 << n) - 1]
    # Better: standard closure generation: start from each row_mask, intersect with all row_masks
    closures = set(row_masks)
    closures.discard(0)
    changed = True
    cur = set(closures)
    while cur:
        nxt = set()
        for a in cur:
            for b in row_masks:
                c = a & b
                if c and c not in closures:
                    closures.add(c)
                    nxt.add(c)
        cur = nxt
    for mask in closures:
        w = bin(mask).count("1")
        h = sum(1 for rm in row_masks if (rm & mask) == mask)
        if w * h > best:
            best = w * h
    return best, len(closures)

def area_lower_bound(M):
    ones = int(M.sum())
    area, nmax = max_rect_area(M)
    lb = (ones + area - 1) // area if area > 0 else 0
    return lb, ones, area, nmax

# Exact R_bin and R_bool via SAT (CaDiCaL195) using all maximal rectangles (for R_bool)
# or direct factorization M = U V (n x r, r x m) for R_bin and R_bool!
def solve_rbool_sat(M, k):
    # M = U V over Boolean semiring: U is n x k, V is k x m
    # For each (i,j) with M[i,j]=0: for all t, NOT (U[i,t] AND V[t,j])
    # For each (i,j) with M[i,j]=1: OR_t (U[i,t] AND V[t,j])
    n, m = M.shape
    with Cadical195() as s:
        def uvar(i, t): return 1 + i * k + t
        def vvar(t, j): return 1 + n * k + t * m + j
        nxt = 1 + n * k + k * m
        for i in range(n):
            for j in range(m):
                if M[i, j] == 0:
                    for t in range(k):
                        s.add_clause([-uvar(i, t), -vvar(t, j)])
                else:
                    lits = []
                    for t in range(k):
                        z = nxt; nxt += 1
                        s.add_clause([-z, uvar(i, t)])
                        s.add_clause([-z, vvar(t, j)])
                        lits.append(z)
                    s.add_clause(lits)
        return s.solve()

def solve_rbin_sat(M, k):
    # M = U V over Z (binary rank):
    # For M[i,j]=0: for all t, NOT(U[i,t] AND V[t,j])
    # For M[i,j]=1: EXACTLY ONE t has U[i,t] AND V[t,j]
    n, m = M.shape
    with Cadical195() as s:
        def uvar(i, t): return 1 + i * k + t
        def vvar(t, j): return 1 + n * k + t * m + j
        nxt = 1 + n * k + k * m
        for i in range(n):
            for j in range(m):
                if M[i, j] == 0:
                    for t in range(k):
                        s.add_clause([-uvar(i, t), -vvar(t, j)])
                else:
                    lits = []
                    for t in range(k):
                        z = nxt; nxt += 1
                        # z <-> u AND v
                        s.add_clause([-z, uvar(i, t)])
                        s.add_clause([-z, vvar(t, j)])
                        s.add_clause([-uvar(i, t), -vvar(t, j), z])
                        lits.append(z)
                    # At least one
                    s.add_clause(lits)
                    # At most one (pairwise)
                    for a in range(k):
                        for b in range(a + 1, k):
                            s.add_clause([-lits[a], -lits[b]])
        return s.solve()

def exact_isolation(M):
    # Max isolation set of M = max clique in graph of 1-entries where edge iff
    # r1 != r2, c1 != c2, and NOT (M[r1, c2] == 1 and M[r2, c1] == 1)
    ones = [(i, j) for i in range(M.shape[0]) for j in range(M.shape[1]) if M[i, j] == 1]
    L = len(ones)
    if L > 250:
        return -1
    masks = [0] * L
    for a in range(L):
        r1, c1 = ones[a]
        m = 0
        for b in range(a + 1, L):
            r2, c2 = ones[b]
            if r1 != r2 and c1 != c2 and not (M[r1, c2] == 1 and M[r2, c1] == 1):
                m |= (1 << b)
        masks[a] = m
    best = 0
    def dfs(sz, cand):
        nonlocal best
        if not cand:
            if sz > best: best = sz
            return
        if sz + bin(cand).count("1") <= best:
            return
        while cand:
            if sz + bin(cand).count("1") <= best:
                return
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            dfs(sz + 1, cand & masks[v])
    dfs(0, (1 << L) - 1)
    return best

print("=== 1. HYPERSIMPLEX & SIGNED-SUBSET MATRICES ===")
for d in [5, 6, 7, 8]:
    for k in range(2, d // 2 + 1):
        subsets = list(combinations(range(d), k))
        n = len(subsets)
        # Cols: +i and -i
        M = np.zeros((n, 2 * d), dtype=int)
        for idx, S in enumerate(subsets):
            for i in range(d):
                if i in S: M[idx, i] = 1
                else: M[idx, d + i] = 1
        K = kernel(M)
        er = exact_rank(K.tolist())
        lb, ones, area, nmax = area_lower_bound(K)
        print(f"Delta({d},{k}): size={K.shape}, R_real={er}, ones={ones}, max_rect={area}, area_LB={lb}")

print("\n=== 2. CLIQUE-VS-INDEP-SET MATRICES FOR GRAPHS ON m=5,6,7 VERTICES ===")
# For graph G on m vertices:
# (a) Direct M_{I, C} = |I cap C| (rank <= m)
# (b) Complemented M'_{I, C} = 1 - |I cap C| (rank <= m+1)
# (c) Combined [M, 1-M] (rank <= m+1) -- includes both |I cap C| and 1-|I cap C|!
# (d) Stable set polytope slack matrix: rows = all indep sets (incl empty), cols = vertices (x_v) + max cliques (1 - sum_{v in C} x_v) -> rank = m+1!
def graph_matrices_test(m, n_samples=2000):
    rng = np.random.default_rng(42 + m)
    edges_all = [(i, j) for i in range(m) for j in range(i+1, m)]
    best_lb = {} # rank -> (lb, shape, desc, M)
    
    # Enumerate ALL graphs for m=5 (1024), sample for m=6,7 + structured graphs
    graphs = []
    if m == 5:
        for mask in range(1 << len(edges_all)):
            adj = [0] * m
            for idx, (u, v) in enumerate(edges_all):
                if (mask >> idx) & 1:
                    adj[u] |= (1 << v); adj[v] |= (1 << u)
            graphs.append(adj)
    else:
        for _ in range(n_samples):
            p = rng.uniform(0.25, 0.75)
            adj = [0] * m
            for u, v in edges_all:
                if rng.random() < p:
                    adj[u] |= (1 << v); adj[v] |= (1 << u)
            graphs.append(adj)

    seen_deg = set()
    for adj in graphs:
        # Quick canonical-ish filter by sorted degree sequence + triangle count
        degs = tuple(sorted(bin(x).count("1") for x in adj))
        # Find all independent sets and all cliques
        indeps = []
        cliques = []
        for mask in range(1, 1 << m):
            # Check indep & clique
            is_ind = True
            is_cli = True
            sub = mask
            while sub:
                lsb = sub & -sub
                v = lsb.bit_length() - 1
                sub ^= lsb
                rest = mask ^ lsb
                if adj[v] & rest:
                    is_ind = False
                if (adj[v] & rest) != rest:
                    is_cli = False
                if not is_ind and not is_cli:
                    break
            if is_ind: indeps.append(mask)
            if is_cli: cliques.append(mask)
        
        # Build M_{I, C} = |I cap C| (rank <= m)
        if len(indeps) >= m + 2 and len(cliques) >= m + 2:
            M = np.array([[1 if (I & C) else 0 for C in cliques] for I in indeps], dtype=int)
            K = kernel(M)
            if min(K.shape) >= 2 * m - 1:
                lb, ones, area, _ = area_lower_bound(K)
                r = int(np.linalg.matrix_rank(K.astype(float)))
                if r not in best_lb or lb > best_lb[r][0] or (lb == best_lb[r][0] and min(K.shape) > min(best_lb[r][1])):
                    best_lb[r] = (lb, K.shape, f"direct m={m} degs={degs}", K)

        # Build M_both: rows = indeps + [0], cols = cliques (|I cap C|) + cliques (1 - |I cap C|) (rank <= m+1)
        indeps0 = [0] + indeps
        M2 = np.zeros((len(indeps0), 2 * len(cliques)), dtype=int)
        for r_idx, I in enumerate(indeps0):
            for c_idx, C in enumerate(cliques):
                val = 1 if (I & C) else 0
                M2[r_idx, c_idx] = val
                M2[r_idx, len(cliques) + c_idx] = 1 - val
        K2 = kernel(M2)
        if min(K2.shape) >= 2 * (m + 1) - 1:
            lb, ones, area, _ = area_lower_bound(K2)
            r = int(np.linalg.matrix_rank(K2.astype(float)))
            if r not in best_lb or lb > best_lb[r][0] or (lb == best_lb[r][0] and min(K2.shape) > min(best_lb[r][1])):
                best_lb[r] = (lb, K2.shape, f"both m={m} degs={degs}", K2)

    for r in sorted(best_lb):
        lb, shp, desc, K = best_lb[r]
        er = exact_rank(K.tolist())
        _, ones, area, nmax = area_lower_bound(K)
        print(f"  rank={er}: size={shp}, ones={ones}, max_rect={area}, area_LB={lb} ({desc})")
        # Save promising ones
        np.save(f"./higher_d/results/poly_r{er}_m{m}.npy", K)

for m in [5, 6, 7]:
    print(f"\n--- Graphs on m={m} vertices ---")
    graph_matrices_test(m, n_samples=2500 if m==6 else 1000)
