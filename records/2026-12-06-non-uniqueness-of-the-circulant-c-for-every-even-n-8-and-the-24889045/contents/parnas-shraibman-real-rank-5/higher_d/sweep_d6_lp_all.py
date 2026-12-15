import numpy as np
from fractions import Fraction
from itertools import combinations, permutations
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
from pysat.solvers import Cadical195
import time

def exact_rank(M):
    A = [[Fraction(int(x)) for x in row] for row in M]
    m, n = len(A), len(A[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0: piv = i; break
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

def kernel(M):
    rows, seen = [], set()
    for r in M:
        t = tuple(int(x) for x in r)
        if any(t) and t not in seen: seen.add(t); rows.append(t)
    if not rows: return np.zeros((0,0), dtype=int)
    M1 = np.array(rows, dtype=int)
    cols, seen = [], set()
    for j in range(M1.shape[1]):
        t = tuple(int(x) for x in M1[:, j])
        if any(t) and t not in seen: seen.add(t); cols.append(t)
    return np.array(cols, dtype=int).T

def maximal_rects(M, cap=6000):
    m, n = M.shape
    trans = False
    if m > n: M = M.T; m, n = n, m; trans = True
    row_masks = [0] * m
    for i in range(m):
        mask = 0
        for j in range(n):
            if M[i, j]: mask |= (1 << j)
        row_masks[i] = mask
    closures = set(row_masks); closures.discard(0)
    cur = set(closures)
    while cur and len(closures) < cap:
        nxt = set()
        for a in cur:
            for b in row_masks:
                c = a & b
                if c and c not in closures: closures.add(c); nxt.add(c)
        cur = nxt
    if len(closures) >= cap: return None
    rects = []
    for cm in closures:
        rm = 0
        for i in range(m):
            if (row_masks[i] & cm) == cm: rm |= (1 << i)
        rects.append((cm, rm) if trans else (rm, cm))
    return rects

def lp_and_milp(M, do_milp=True):
    rects = maximal_rects(M)
    if rects is None: return -1.0, -1, -1
    ones = [(i, j) for i in range(M.shape[0]) for j in range(M.shape[1]) if M[i, j] == 1]
    R = len(rects); E = len(ones)
    A = lil_matrix((E, R), dtype=np.float64)
    for r_idx, (rm, cm) in enumerate(rects):
        for e_idx, (i, j) in enumerate(ones):
            if ((rm >> i) & 1) and ((cm >> j) & 1): A[e_idx, r_idx] = 1.0
    res_lp = linprog(c=-np.ones(E), A_ub=A.T.tocsc(), b_ub=np.ones(R), bounds=(0, None), method="highs")
    lpv = float(-res_lp.fun) if res_lp.success else -1.0
    if not do_milp:
        return lpv, -1, -1
    res = milp(c=np.ones(R), integrality=np.ones(R), bounds=Bounds(0, 1),
               constraints=LinearConstraint(A.tocsc(), 1.0, np.inf),
               options={"time_limit": 8.0})
    if res.status == 0:
        v = int(round(res.fun)); return lpv, v, v
    lb = int(np.ceil(res.mip_dual_bound - 1e-6)) if res.mip_dual_bound is not None else int(np.ceil(lpv - 1e-6))
    ub = int(round(res.fun)) if res.x is not None else min(M.shape)
    return lpv, lb, ub

# 1. Check all 27 targeted d=6 hits
print("=== 1. CHECKING 27 TARGETED d=6 HITS ===")
with open("./higher_d/results/d6_targeted_hits.txt") as f:
    lines = [l.strip() for l in f if l.strip()]
i = 0; idx = 0
best_t = 0
while i < len(lines):
    if lines[i].startswith("CORE ") or lines[i].startswith("ISO "):
        parts = lines[i].split()
        n, m = int(parts[1]), int(parts[2])
        meta = " ".join(parts[3:])
        M = np.array([[int(ch) for ch in lines[i+1+r]] for r in range(n)], dtype=int)
        lpv, lb, ub = lp_and_milp(M, do_milp=True)
        if lb > best_t or lb >= 12:
            best_t = max(best_t, lb)
            print(f"  [{idx:2d}] {M.shape} ({meta}): LP={lpv:.3f}, R_bool=[{lb},{ub}]")
        i += 1 + n; idx += 1
    else:
        i += 1
print("Max R_bool on 27 targeted hits:", best_t)

# 2. Check ALL 5-vertex graphs (34 non-iso, all 1024 labeled -> dedup by sorted deg & shape) for STAB(G) & both (rank <= 6)
print("\n=== 2. ALL 5-VERTEX GRAPHS: STAB(G) + BOTH (R_real <= 6) ===")
edges5 = [(u, v) for u in range(5) for v in range(u+1, 5)]
seen_g = set()
best_g5 = 0
for mask in range(1 << 10):
    adj = [0]*5
    for ei, (u, v) in enumerate(edges5):
        if (mask >> ei) & 1: adj[u] |= 1<<v; adj[v] |= 1<<u
    degs = tuple(sorted(bin(x).count("1") for x in adj))
    # Count triangles for rough iso
    tris = sum(1 for a,b,c in combinations(range(5),3) if ((adj[a]>>b)&1) and ((adj[b]>>c)&1) and ((adj[a]>>c)&1))
    # Compute all indep sets & cliques
    indeps = [0]; cliques = []
    for s in range(1, 32):
        ind = True; cli = True
        sub = s
        while sub:
            lsb = sub & -sub; v = lsb.bit_length()-1; sub ^= lsb; rest = s ^ lsb
            if adj[v] & rest: ind = False
            if (adj[v] & rest) != rest: cli = False
        if ind: indeps.append(s)
        if cli: cliques.append(s)
    # Build both matrix: [|I cap C|, 1 - |I cap C|]
    M = np.zeros((len(indeps), 2*len(cliques)), dtype=int)
    for ri, I in enumerate(indeps):
        for ci, C in enumerate(cliques):
            val = 1 if (I & C) else 0
            M[ri, ci] = val; M[ri, len(cliques)+ci] = 1 - val
    K = kernel(M)
    sig = (K.shape, int(K.sum()), degs, tris)
    if sig in seen_g or min(K.shape) < 11: continue
    seen_g.add(sig)
    lpv, lb, ub = lp_and_milp(K, do_milp=(lpv if False else True))
    if lb > best_g5:
        best_g5 = lb
        er = exact_rank(K.tolist())
        print(f"  G5 degs={degs} tris={tris}: {K.shape} R_real={er} LP={lpv:.3f} R_bool=[{lb},{ub}]")
print("Max R_bool on all 5-vertex STAB/both:", best_g5)

# 3. Check ALL 6-vertex graphs (sample 5000 -> hits virtually all 156 iso classes!) for direct M_{I,C} = |I cap C| (rank <= 6)!
print("\n=== 3. 6-VERTEX GRAPHS: DIRECT M_{I,C} = |I cap C| (R_real <= 6) ===")
edges6 = [(u, v) for u in range(6) for v in range(u+1, 6)]
rng = np.random.default_rng(12345)
seen_g6 = set()
best_g6 = 0
for _ in range(4000):
    p = rng.uniform(0.2, 0.8)
    adj = [0]*6
    for u, v in edges6:
        if rng.random() < p: adj[u] |= 1<<v; adj[v] |= 1<<u
    degs = tuple(sorted(bin(x).count("1") for x in adj))
    tris = sum(1 for a,b,c in combinations(range(6),3) if ((adj[a]>>b)&1) and ((adj[b]>>c)&1) and ((adj[a]>>c)&1))
    indeps = []; cliques = []
    for s in range(1, 64):
        ind = True; cli = True
        sub = s
        while sub:
            lsb = sub & -sub; v = lsb.bit_length()-1; sub ^= lsb; rest = s ^ lsb
            if adj[v] & rest: ind = False
            if (adj[v] & rest) != rest: cli = False
        if ind: indeps.append(s)
        if cli: cliques.append(s)
    if len(indeps) < 11 or len(cliques) < 11: continue
    M = np.array([[1 if (I & C) else 0 for C in cliques] for I in indeps], dtype=int)
    K = kernel(M)
    sig = (K.shape, int(K.sum()), degs, tris)
    if sig in seen_g6 or min(K.shape) < 11: continue
    seen_g6.add(sig)
    lpv, _, _ = lp_and_milp(K, do_milp=False)
    if lpv > best_g6 - 1.0:
        lpv, lb, ub = lp_and_milp(K, do_milp=True)
        if lb > best_g6:
            best_g6 = lb
            er = exact_rank(K.tolist())
            print(f"  G6 degs={degs} tris={tris}: {K.shape} R_real={er} LP={lpv:.3f} R_bool=[{lb},{ub}]")
print("Max R_bool on 6-vertex direct M_{I,C}:", best_g6)

# 4. Check ALL Hansen polytopes H(G) for 4-vertex graphs (dim 5 -> rank 6!)
# Wait: for a perfect graph G on 4 vertices, H(G) = conv((STAB(G), +1) U (-STAB(G), -1)) in R^5!
# Its facets are: for each clique C1, C2 (Wait: actually let's compute exact facets of H(G) via convex hull or 2-level test!)
print("\n=== 4. CHECKING ORDER & CHAIN POLYTOPES OF 5-ELEMENT POSETS (R_real = 6) ===")
# A poset on 5 elements is a DAG transitive closure on 0..4 with i < j only if i < j as integers!
edges_d = [(u, v) for u in range(5) for v in range(u+1, 5)]
seen_p = set()
best_p5 = 0
for mask in range(1 << 10):
    # Transitive closure
    lt = [[False]*5 for _ in range(5)]
    for ei, (u, v) in enumerate(edges_d):
        if (mask >> ei) & 1: lt[u][v] = True
    for k in range(5):
        for a in range(5):
            for b in range(5):
                if lt[a][k] and lt[k][b]: lt[a][b] = True
    # Order polytope O(P): vertices = order ideals (down-sets I: if v in I and u < v then u in I)
    ideals = []
    for s in range(32):
        ok = True
        for v in range(5):
            if (s >> v) & 1:
                for u in range(5):
                    if lt[u][v] and not ((s >> u) & 1): ok = False; break
            if not ok: break
        if ok: ideals.append(s)
    # Facets of O(P): x_u >= 0 (for minimal u), 1 - x_u >= 0 (for maximal u), x_u - x_v >= 0 (for cover u < v)
    # In fact ANY x_u, 1-x_u, x_u - x_v (for u < v) is {0,1} on all ideals!
    cols = []
    for u in range(5):
        cols.append([1 if (I >> u) & 1 else 0 for I in ideals])
        cols.append([0 if (I >> u) & 1 else 1 for I in ideals])
    for u in range(5):
        for v in range(5):
            if lt[u][v]:
                cols.append([((I >> u) & 1) - ((I >> v) & 1) for I in ideals])
                cols.append([1 - (((I >> u) & 1) - ((I >> v) & 1)) for I in ideals])
    K = kernel(np.array(cols, dtype=int).T)
    sig = (K.shape, int(K.sum()))
    if sig in seen_p or min(K.shape) < 11: continue
    seen_p.add(sig)
    lpv, lb, ub = lp_and_milp(K, do_milp=True)
    if lb > best_p5:
        best_p5 = lb
        er = exact_rank(K.tolist())
        print(f"  OrderPoly(P5): {K.shape} R_real={er} LP={lpv:.3f} R_bool=[{lb},{ub}]")
print("Max R_bool on all 5-element order polytopes:", best_p5)
