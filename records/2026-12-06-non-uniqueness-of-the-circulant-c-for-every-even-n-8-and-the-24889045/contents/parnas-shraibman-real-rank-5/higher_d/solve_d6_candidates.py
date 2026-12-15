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

def load_candidates(path):
    mats = []
    with open(path) as f:
        lines = [l.strip() for l in f if l.strip()]
    i = 0
    while i < len(lines):
        if lines[i].startswith("MATRIX "):
            parts = lines[i].split()
            n, m = int(parts[1]), int(parts[2])
            meta = " ".join(parts[3:])
            if i + n >= len(lines):
                break
            rows = []
            ok = True
            for r in range(n):
                s = lines[i + 1 + r]
                if len(s) != m or any(ch not in '01' for ch in s):
                    ok = False; break
                rows.append([int(ch) for ch in s])
            if ok:
                mats.append((meta, np.array(rows, dtype=int)))
            i += 1 + n
        else:
            i += 1
    return mats

def maximal_rects(M):
    m, n = M.shape
    row_masks = [0] * m
    for i in range(m):
        mask = 0
        for j in range(n):
            if M[i, j]: mask |= (1 << j)
        row_masks[i] = mask
    closures = set(row_masks)
    closures.discard(0)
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
    rects = []
    for cm in closures:
        rm = 0
        for i in range(m):
            if (row_masks[i] & cm) == cm:
                rm |= (1 << i)
        rects.append((rm, cm))
    return rects

def exact_rbool_milp(M, time_limit=15.0):
    rects = maximal_rects(M)
    ones = [(i, j) for i in range(M.shape[0]) for j in range(M.shape[1]) if M[i, j] == 1]
    R = len(rects); E = len(ones)
    A = np.zeros((E, R), dtype=np.float64)
    for r_idx, (rm, cm) in enumerate(rects):
        for e_idx, (i, j) in enumerate(ones):
            if ((rm >> i) & 1) and ((cm >> j) & 1):
                A[e_idx, r_idx] = 1.0
    res = milp(c=np.ones(R), integrality=np.ones(R), bounds=Bounds(0, 1),
               constraints=LinearConstraint(A, 1.0, np.inf),
               options={"time_limit": time_limit})
    if res.status == 0:
        return int(round(res.fun)), int(round(res.fun)), R
    # return (lower_bound, upper_bound, R)
    lb = int(np.ceil(res.mip_dual_bound - 1e-6)) if hasattr(res, 'mip_dual_bound') and res.mip_dual_bound is not None else -1
    ub = int(round(res.fun)) if res.x is not None else min(M.shape)
    return lb, ub, R

def exact_rbin_milp_subrects(M):
    # Wait: for R_bin, partition into ALL (not just maximal) rectangles — use SAT for small gap!
    pass

def solve_rbin_sat(M, k, timeout_conflicts=500000):
    n, m = M.shape
    with Cadical195() as s:
        def uvar(i, t): return 1 + i * k + t
        def vvar(t, j): return 1 + n * k + t * m + j
        nxt = 1 + n * k + k * m
        # Greedy isolation set for symmetry breaking
        iso = []
        # Sort 1s by min degree to find larger isolation set
        row_deg = M.sum(axis=1); col_deg = M.sum(axis=0)
        ones = [(i, j) for i in range(n) for j in range(m) if M[i, j] == 1]
        ones.sort(key=lambda p: row_deg[p[0]] + col_deg[p[1]])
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
                    for t in range(k):
                        s.add_clause([-uvar(i, t), -vvar(t, j)])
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
        s.conf_budget(timeout_conflicts)
        res = s.solve_limited()
        if res is True:
            model = set(s.get_model())
            U = np.array([[1 if uvar(i, t) in model else 0 for t in range(k)] for i in range(n)], dtype=int)
            V = np.array([[1 if vvar(t, j) in model else 0 for j in range(m)] for t in range(k)], dtype=int)
            assert np.array_equal(U @ V, M)
            return True, len(iso)
        return res, len(iso)

mats = load_candidates("./higher_d/results/d6_candidates.txt")
print(f"Loaded {len(mats)} candidates from d6_candidates.txt")

# Deduplicate roughly by (shape, sorted row sums, sorted col sums) and rank by area_LB & min(shape)
def score(item):
    meta, M = item
    # parse area_LB
    alb = 0
    for p in meta.split():
        if p.startswith("area_LB="):
            alb = int(p.split("=")[1])
    return (alb, min(M.shape), max(M.shape))

uniq = {}
for meta, M in mats:
    sig = (min(M.shape), max(M.shape), int(M.sum()), tuple(sorted(M.sum(axis=1).tolist())), tuple(sorted(M.sum(axis=0).tolist())))
    if sig not in uniq:
        uniq[sig] = (meta, M)

cands = sorted(uniq.values(), key=score, reverse=True)
print(f"Unique signatures: {len(cands)}. Checking top 25...")

best_rbool = 0
best_rbin_lb = 0
for idx, (meta, M) in enumerate(cands[:25]):
    er = exact_rank(M.tolist())
    t0 = time.time()
    lb, ub, nrects = exact_rbool_milp(M, time_limit=10.0)
    dt = time.time() - t0
    tag = " *** NEW RECORD! ***" if lb > best_rbool else ""
    if lb > best_rbool: best_rbool = lb
    print(f"[{idx:2d}] {M.shape} R_real={er} ({meta}) -> R_bool in [{lb}, {ub}] (rects={nrects}, {dt:.2f}s){tag}", flush=True)
    if lb >= 12 or ub >= 13:
        # Save and also test R_bin <= lb!
        res, iso_sz = solve_rbin_sat(M, lb, timeout_conflicts=200000)
        print(f"      greedy_iso={iso_sz}, R_bin <= {lb}? {res}", flush=True)
        if lb >= 13 or res is False:
            np.save(f"./higher_d/results/d6_rec_{idx}_lb{lb}.npy", M)
