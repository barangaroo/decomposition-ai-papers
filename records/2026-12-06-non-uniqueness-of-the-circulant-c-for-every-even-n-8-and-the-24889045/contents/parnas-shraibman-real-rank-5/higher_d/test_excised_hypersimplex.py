import numpy as np
from fractions import Fraction
from itertools import combinations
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
    lb = int(np.ceil(res.mip_dual_bound - 1e-6)) if hasattr(res, 'mip_dual_bound') and res.mip_dual_bound is not None else -1
    ub = int(round(res.fun)) if res.x is not None else min(M.shape)
    return lb, ub, R

def solve_rbin_sat(M, k, conflicts=500000):
    n, m = M.shape
    with Cadical195() as s:
        def uvar(i, t): return 1 + i * k + t
        def vvar(t, j): return 1 + n * k + t * m + j
        nxt = 1 + n * k + k * m
        # Greedy isolation set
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
        s.conf_budget(conflicts)
        res = s.solve_limited()
        if res is True:
            model = set(s.get_model())
            U = np.array([[1 if uvar(i, t) in model else 0 for t in range(k)] for i in range(n)], dtype=int)
            V = np.array([[1 if vvar(t, j) in model else 0 for j in range(m)] for t in range(k)], dtype=int)
            assert np.array_equal(U @ V, M)
            return True
        return res

# 1. Excised Delta(6, 3): 10 complementary pairs of 3-subsets of [6]
all3 = [frozenset(s) for s in combinations(range(6), 3)]
pairs = []
seen = set()
full = frozenset(range(6))
for s in all3:
    if s not in seen:
        cs = full - s
        seen.add(s); seen.add(cs)
        pairs.append((s, cs))
assert len(pairs) == 10

def build_excised_63(removed_pair_indices):
    rem = set()
    for idx in removed_pair_indices:
        rem.add(pairs[idx][0]); rem.add(pairs[idx][1])
    rows = [s for s in all3 if s not in rem]
    cols = []
    # +i, -i
    for i in range(6):
        cols.append([1 if i in s else 0 for s in rows])
        cols.append([0 if i in s else 1 for s in rows])
    # +H, -H for each removed pair
    for idx in removed_pair_indices:
        H, Hc = pairs[idx]
        c1 = [len(s & H) - 1 for s in rows]
        c2 = [2 - len(s & H) for s in rows]
        assert all(x in (0, 1) for x in c1)
        cols.append(c1)
        cols.append(c2)
    return np.array(cols, dtype=int).T

print("=== EXCISED DELTA(6,3): ALL t = 0..4 UP TO STRUCTURE ===")
# For t=2: any two pairs {H1, H1c}, {H2, H2c} have |H1 cap H2| in {1, 2} (same up to swapping H2 with H2c!)
# So ALL t=2 choices are ISOMORPHIC! Wait: let's check t=2, t=3 (all non-iso configs), t=4!
for t in [0, 1, 2, 3, 4]:
    # Test several distinct subsets of size t
    if t <= 2:
        configs = [tuple(range(t))]
    elif t == 3:
        # Check all C(10,3)=120, dedup by max_rect and intersection pattern
        configs = list(combinations(range(10), 3))
    else:
        configs = list(combinations(range(10), 4))[:30]
    seen_stats = set()
    for cfg in configs:
        M = build_excised_63(cfg)
        rects = maximal_rects(M)
        max_a = max(bin(rm).count("1") * bin(cm).count("1") for rm, cm in rects)
        sig = (M.shape, int(M.sum()), max_a, len(rects))
        if sig in seen_stats:
            continue
        seen_stats.add(sig)
        er = exact_rank(M.tolist())
        lb, ub, nr = exact_rbool_milp(M, time_limit=15.0)
        # Check R_bin
        rbin = None
        for k in range(lb, min(M.shape) + 1):
            res = solve_rbin_sat(M, k, conflicts=400000)
            if res is True:
                rbin = k; break
            elif res is None:
                rbin = f">={k}(TO)"; break
        print(f"t={t} cfg={cfg}: shape={M.shape}, R_real={er}, ones={M.sum()}, max_rect={max_a}, rects={nr}, R_bool=[{lb},{ub}], R_bin={rbin}", flush=True)
        if (isinstance(rbin, int) and rbin >= 13) or lb >= 13:
            np.save(f"./higher_d/results/excised63_t{t}_rbin{rbin}.npy", M)
