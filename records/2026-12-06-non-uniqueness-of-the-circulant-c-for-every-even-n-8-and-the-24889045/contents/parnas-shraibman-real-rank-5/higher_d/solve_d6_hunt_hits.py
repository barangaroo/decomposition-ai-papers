import numpy as np
from fractions import Fraction
from scipy.optimize import milp, LinearConstraint, Bounds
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

def exact_isolation_milp(M, time_limit=10.0):
    # Max isolation set = max independent set in conflict graph of 1-entries!
    # MILP: x_{i,j} in {0,1} for M[i,j]=1:
    #   sum_j x_{i,j} <= 1 for each row i
    #   sum_i x_{i,j} <= 1 for each col j
    #   x_{i,j} + x_{i',j'} <= 1 whenever M[i,j']=1 and M[i',j]=1 (2x2 all-1s!)
    # Better: use Cadical195 or HiGHS MILP? For ~100 ones, HiGHS MILP is super fast!
    # Wait: even stronger clique cuts: for any 1-entry pair, or just branch-and-bound in C/Python!
    # Let's use MILP with row/col constraints + 2x2 constraints!
    ones = [(i, j) for i in range(M.shape[0]) for j in range(M.shape[1]) if M[i, j] == 1]
    L = len(ones)
    idx = {p: k for k, p in enumerate(ones)}
    rows_c = []
    # row sums <= 1
    for i in range(M.shape[0]):
        cols = [idx[(i, j)] for j in range(M.shape[1]) if (i, j) in idx]
        if len(cols) > 1: rows_c.append(cols)
    for j in range(M.shape[1]):
        cols = [idx[(i, j)] for i in range(M.shape[0]) if (i, j) in idx]
        if len(cols) > 1: rows_c.append(cols)
    # 2x2 all-1s: for each pair of rows (r1 < r2) and pair of cols (c1 < c2) with all 4 ones:
    # x_{r1,c1} + x_{r2,c2} <= 1 and x_{r1,c2} + x_{r2,c1} <= 1 (or single clique of size 4: sum of all 4 <= 1!! YES!!)
    for r1 in range(M.shape[0]):
        for r2 in range(r1 + 1, M.shape[0]):
            common = [c for c in range(M.shape[1]) if M[r1, c] == 1 and M[r2, c] == 1]
            for a in range(len(common)):
                for b in range(a + 1, len(common)):
                    c1, c2 = common[a], common[b]
                    rows_c.append([idx[(r1, c1)], idx[(r1, c2)], idx[(r2, c1)], idx[(r2, c2)]])
    from scipy.sparse import lil_matrix
    A = lil_matrix((len(rows_c), L), dtype=np.float64)
    for ri, cols in enumerate(rows_c):
        for ci in cols: A[ri, ci] = 1.0
    res = milp(c=-np.ones(L), integrality=np.ones(L), bounds=Bounds(0, 1),
               constraints=LinearConstraint(A.tocsc(), -np.inf, 1.0),
               options={"time_limit": time_limit})
    if res.status == 0:
        return int(round(-res.fun)), int(round(-res.fun))
    ub = int(np.floor(-res.mip_dual_bound + 1e-6)) if res.mip_dual_bound is not None else min(M.shape)
    lb = int(round(-res.fun)) if res.x is not None else 0
    return lb, ub

def maximal_rects(M):
    m, n = M.shape
    row_masks = [0] * m
    for i in range(m):
        mask = 0
        for j in range(n):
            if M[i, j]: mask |= (1 << j)
        row_masks[i] = mask
    closures = set(row_masks); closures.discard(0)
    cur = set(closures)
    while cur:
        nxt = set()
        for a in cur:
            for b in row_masks:
                c = a & b
                if c and c not in closures:
                    closures.add(c); nxt.add(c)
        cur = nxt
    rects = []
    for cm in closures:
        rm = 0
        for i in range(m):
            if (row_masks[i] & cm) == cm: rm |= (1 << i)
        rects.append((rm, cm))
    return rects

def exact_rbool_milp(M, time_limit=8.0):
    rects = maximal_rects(M)
    ones = [(i, j) for i in range(M.shape[0]) for j in range(M.shape[1]) if M[i, j] == 1]
    R = len(rects); E = len(ones)
    A = np.zeros((E, R), dtype=np.float64)
    for r_idx, (rm, cm) in enumerate(rects):
        for e_idx, (i, j) in enumerate(ones):
            if ((rm >> i) & 1) and ((cm >> j) & 1): A[e_idx, r_idx] = 1.0
    res = milp(c=np.ones(R), integrality=np.ones(R), bounds=Bounds(0, 1),
               constraints=LinearConstraint(A, 1.0, np.inf),
               options={"time_limit": time_limit})
    if res.status == 0:
        return int(round(res.fun)), int(round(res.fun)), R
    lb = int(np.ceil(res.mip_dual_bound - 1e-6)) if res.mip_dual_bound is not None else 0
    ub = int(round(res.fun)) if res.x is not None else min(M.shape)
    return lb, ub, R

def solve_rbin_sat(M, k, conflicts=200000):
    n, m = M.shape
    with Cadical195() as s:
        def uvar(i, t): return 1 + i * k + t
        def vvar(t, j): return 1 + n * k + t * m + j
        nxt = 1 + n * k + k * m
        row_deg = M.sum(axis=1); col_deg = M.sum(axis=0)
        ones = [(i, j) for i in range(n) for j in range(m) if M[i, j] == 1]
        ones.sort(key=lambda p: row_deg[p[0]] + col_deg[p[1]])
        iso = []
        for i, j in ones:
            if all(i != ri and j != ci and not (M[i, ci] == 1 and M[ri, j] == 1) for ri, ci in iso):
                iso.append((i, j))
        for idx, (ri, ci) in enumerate(iso):
            if idx < k:
                s.add_clause([uvar(ri, idx)])
                s.add_clause([vvar(idx, ci)])
        for i in range(n):
            for j in range(m):
                if M[i, j] == 0:
                    for t in range(k): s.add_clause([-uvar(i, t), -vvar(t, j)])
                else:
                    lits = []
                    for t in range(k):
                        z = nxt; nxt += 1
                        s.add_clause([-z, uvar(i, t)])
                        s.add_clause([-z, vvar(t, j)])
                        s.add_clause([-uvar(i, t), -vvar(t, j), z])
                        lits.append(z)
                    s.add_clause(lits)
                    for a in range(k):
                        for b in range(a + 1, k):
                            s.add_clause([-lits[a], -lits[b]])
        s.conf_budget(conflicts)
        return s.solve_limited()

# Load d6_hunt_hits.txt
mats = []
with open("./higher_d/results/d6_hunt_hits.txt") as f:
    lines = [l.strip() for l in f if l.strip()]
i = 0
while i < len(lines):
    if lines[i].startswith("CORE ") or lines[i].startswith("ISO "):
        parts = lines[i].split()
        kind = parts[0]; n, m = int(parts[1]), int(parts[2])
        meta = " ".join(parts[3:])
        rows = [[int(ch) for ch in lines[i + 1 + r]] for r in range(n)]
        mats.append((kind, meta, np.array(rows, dtype=int)))
        i += 1 + n
    else:
        i += 1

print(f"Loaded {len(mats)} matrices from d6_hunt_hits.txt", flush=True)
best_iso = 0
best_rbool = 0
best_rbin = 0
for idx, (kind, meta, M) in enumerate(mats):
    # Check exact R_bool first (fast!)
    lb_b, ub_b, nrects = exact_rbool_milp(M, time_limit=4.0)
    # Check exact isolation if kind == ISO or iso_lb >= 10 or lb_b >= 11
    iso_lb_m, iso_ub_m = (-1, -1)
    if kind == "ISO" or "iso_lb=10" in meta or lb_b >= 11:
        iso_lb_m, iso_ub_m = exact_isolation_milp(M, time_limit=5.0)
    rbin12 = None
    if ub_b >= 12 or iso_lb_m >= 11:
        rbin12 = solve_rbin_sat(M, 12, conflicts=150000)
    if iso_lb_m > best_iso: best_iso = iso_lb_m
    if lb_b > best_rbool: best_rbool = lb_b
    flag = ""
    if iso_lb_m >= 11: flag += " *** ISO >= 11!!! ***"
    if lb_b >= 13: flag += " *** R_BOOL >= 13!!! ***"
    if rbin12 is False: flag += " *** R_BIN >= 13!!! ***"
    if flag or lb_b >= 12 or iso_lb_m >= 10:
        er = exact_rank(M.tolist())
        print(f"[{idx:3d}] {kind:4s} {M.shape} R_real={er} ({meta}): i=[{iso_lb_m},{iso_ub_m}], R_bool=[{lb_b},{ub_b}], R_bin<=12? {rbin12}{flag}", flush=True)
        if flag:
            np.save(f"./higher_d/results/d6_breakthrough_{idx}.npy", M)

print(f"Summary across {len(mats)} d=6 hits: best_iso={best_iso}, best_rbool_lb={best_rbool}")
