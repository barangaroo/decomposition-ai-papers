import numpy as np
from fractions import Fraction
from itertools import combinations
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
from pysat.solvers import Cadical195
import time, math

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

def maximal_rects(M, cap=15000):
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

def build_excised(d, k, cuts):
    allS = [frozenset(s) for s in combinations(range(d), k)]
    rows = [S for S in allS if all(low <= len(S & H) <= low + 1 for H, low in cuts)]
    if not rows: return np.zeros((0, 0), dtype=int)
    cols = []
    for i in range(d):
        cols.append([1 if i in S else 0 for S in rows])
        cols.append([0 if i in S else 1 for S in rows])
    for H, low in cuts:
        cols.append([len(S & H) - low for S in rows])
        cols.append([low + 1 - len(S & H) for S in rows])
    return kernel(np.array(cols, dtype=int).T)

def solve_rbool_milp(M, tl=15.0):
    rects = maximal_rects(M, cap=10000)
    ones = [(i, j) for i in range(M.shape[0]) for j in range(M.shape[1]) if M[i, j] == 1]
    R = len(rects); E = len(ones)
    A = lil_matrix((E, R), dtype=np.float64)
    for r_idx, (rm, cm) in enumerate(rects):
        for e_idx, (i, j) in enumerate(ones):
            if ((rm >> i) & 1) and ((cm >> j) & 1): A[e_idx, r_idx] = 1.0
    res = milp(c=np.ones(R), integrality=np.ones(R), bounds=Bounds(0, 1),
               constraints=LinearConstraint(A.tocsc(), 1.0, np.inf), options={"time_limit": tl})
    if res.status == 0: v = int(round(res.fun)); return v, v, R
    lb = int(np.ceil(res.mip_dual_bound - 1e-6)) if res.mip_dual_bound is not None else -1
    ub = int(round(res.fun)) if res.x is not None else min(M.shape)
    return lb, ub, R

# 1. Excised Delta(6, 2) quick check
print("=== 1. EXCISED DELTA(6, 2) (d=6) ===", flush=True)
configs = [
    [(frozenset({0,1,2}), 0)],
    [(frozenset({0,1,2}), 1)],
    [(frozenset({0,1,2}), 0), (frozenset({3,4,5}), 0)],
    [(frozenset({0,1,2}), 1), (frozenset({3,4,5}), 1)],
    [(frozenset({0,1,2}), 0), (frozenset({0,3,4}), 0)],
    [(frozenset({0,1,2}), 1), (frozenset({0,3,4}), 1)],
    [(frozenset({0,1,2}), 0), (frozenset({0,3,4}), 0), (frozenset({1,3,5}), 0)],
    [(frozenset({0,1,2}), 1), (frozenset({0,3,4}), 1), (frozenset({1,3,5}), 1)],
    [(frozenset({0,1,2,3}), 1)],
    [(frozenset({0,1,2,3}), 1), (frozenset({0,1,4,5}), 1)],
]
for cuts in configs:
    K = build_excised(6, 2, cuts)
    if min(K.shape) < 8: continue
    er = exact_rank(K.tolist())
    lb, ub, R = solve_rbool_milp(K, tl=5.0)
    print(f"  t={len(cuts)} {K.shape} R_real={er} ones={K.sum()} rects={R} -> R_bool=[{lb},{ub}]", flush=True)

# 2. Check exact R_bool / R_bin on STS8 t=5 (28x26) and t=4 (38x24) at d=8!
print("\n=== 2. CHECKING d=8 STS8 t=4 (38x24) AND t=5 (28x26) ===", flush=True)
ag23 = [frozenset(x) for x in [
    {0,1,2}, {3,4,5}, {6,7,8},
    {0,3,6}, {1,4,7}, {2,5,8},
    {0,4,8}, {1,5,6}, {2,3,7},
    {0,5,7}, {1,3,8}, {2,4,6},
]]
sts8 = [L for L in ag23 if 8 not in L]
# Find the 38x24 (t=4) and 28x26 (t=5) exact cuts
for t, target_rows in [(4, 38), (5, 28)]:
    for sub in combinations(sts8, t):
        K = build_excised(8, 4, [(H, 1) for H in sub])
        if K.shape[0] == target_rows:
            print(f"Found STS8 t={t} {K.shape} cuts={[sorted(list(h)) for h in sub]}", flush=True)
            t0 = time.time()
            lb, ub, R = solve_rbool_milp(K, tl=30.0)
            print(f"  MILP (30s): R_bool in [{lb}, {ub}] (rects={R}, {time.time()-t0:.1f}s)", flush=True)
            np.save(f"./higher_d/results/d8_sts8_t{t}_{K.shape[0]}x{K.shape[1]}.npy", K)
            break
