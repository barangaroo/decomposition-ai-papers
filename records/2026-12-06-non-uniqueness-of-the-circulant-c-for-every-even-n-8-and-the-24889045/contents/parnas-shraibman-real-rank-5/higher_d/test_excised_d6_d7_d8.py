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

def maximal_rects(M, cap=8000):
    m, n = M.shape
    trans = False
    if m > n:
        M = M.T; m, n = n, m; trans = True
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
                if c and c not in closures:
                    closures.add(c); nxt.add(c)
        cur = nxt
    if len(closures) >= cap:
        return None
    rects = []
    for cm in closures:
        rm = 0
        for i in range(m):
            if (row_masks[i] & cm) == cm: rm |= (1 << i)
        rects.append((cm, rm) if trans else (rm, cm))
    return rects

def analyze_matrix(name, M, solve_milp=True, time_limit=15.0):
    # Remove duplicate/zero rows & cols
    rows = []
    seen = set()
    for r in M:
        t = tuple(int(x) for x in r)
        if any(t) and t not in seen:
            seen.add(t); rows.append(t)
    M1 = np.array(rows, dtype=int)
    cols = []
    seen = set()
    for j in range(M1.shape[1]):
        t = tuple(int(x) for x in M1[:, j])
        if any(t) and t not in seen:
            seen.add(t); cols.append(t)
    K = np.array(cols, dtype=int).T
    er = exact_rank(K.tolist())
    rects = maximal_rects(K, cap=6000)
    if rects is None:
        print(f"{name:32s}: shape={K.shape}, R_real={er}, ones={K.sum()}, rects>6000", flush=True)
        return
    max_a = max(bin(rm).count("1") * bin(cm).count("1") for rm, cm in rects)
    ones = int(K.sum())
    alb = (ones + max_a - 1) // max_a
    if solve_milp and len(rects) <= 3000:
        ones_pos = [(i, j) for i in range(K.shape[0]) for j in range(K.shape[1]) if K[i, j] == 1]
        R = len(rects); E = len(ones_pos)
        from scipy.sparse import lil_matrix
        A = lil_matrix((E, R), dtype=np.float64)
        for r_idx, (rm, cm) in enumerate(rects):
            for e_idx, (i, j) in enumerate(ones_pos):
                if ((rm >> i) & 1) and ((cm >> j) & 1): A[e_idx, r_idx] = 1.0
        t0 = time.time()
        res = milp(c=np.ones(R), integrality=np.ones(R), bounds=Bounds(0, 1),
                   constraints=LinearConstraint(A.tocsc(), 1.0, np.inf),
                   options={"time_limit": time_limit})
        dt = time.time() - t0
        if res.status == 0:
            lb = ub = int(round(res.fun))
        else:
            lb = int(np.ceil(res.mip_dual_bound - 1e-6)) if res.mip_dual_bound is not None else alb
            ub = int(round(res.fun)) if res.x is not None else min(K.shape)
        mark = ""
        if (er == 6 and lb >= 13) or (er == 7 and lb >= 15) or (er == 8 and lb >= 17):
            mark = " *** NEW RECORD!!! ***"
            np.save(f"./higher_d/results/record_d{er}_{name.replace(' ','_').replace(',','_')}_lb{lb}.npy", K)
        print(f"{name:32s}: shape={str(K.shape):9s} R_real={er} ones={ones:3d} max_r={max_a:2d} alb={alb:2d} rects={R:4d} -> R_bool=[{lb:2d},{ub:2d}] ({dt:.1f}s){mark}", flush=True)
    else:
        print(f"{name:32s}: shape={str(K.shape):9s} R_real={er} ones={ones:3d} max_r={max_a:2d} alb={alb:2d} rects={len(rects)}", flush=True)

def build_excised(d, k, cuts):
    # cuts = list of (H_set, low_val) meaning keep only S in C(d, k) with |S cap H| in {low_val, low_val+1}
    # Columns: +i, -i for i in 0..d-1, PLUS for each (H, low): |S cap H| - low and (low+1) - |S cap H|
    allS = [frozenset(s) for s in combinations(range(d), k)]
    rows = []
    for S in allS:
        ok = True
        for H, low in cuts:
            v = len(S & H)
            if v != low and v != low + 1:
                ok = False; break
        if ok:
            rows.append(S)
    cols = []
    for i in range(d):
        cols.append([1 if i in S else 0 for S in rows])
        cols.append([0 if i in S else 1 for S in rows])
    for H, low in cuts:
        c1 = [len(S & H) - low for S in rows]
        c2 = [low + 1 - len(S & H) for S in rows]
        cols.append(c1)
        cols.append(c2)
    return np.array(cols, dtype=int).T

print("=== 1. EXCISED DELTA(6, 3) WITH 2-SUBSET & MIXED CUTS (d=6) ===", flush=True)
# 2-subset cuts with low=1 (forbid |S cap H|=0) or low=0 (forbid |S cap H|=2)
analyze_matrix("D63 +1 pair(low=1)", build_excised(6, 3, [(frozenset({0,1}), 1)]))
analyze_matrix("D63 +2 disj pairs", build_excised(6, 3, [(frozenset({0,1}), 1), (frozenset({2,3}), 1)]))
analyze_matrix("D63 +2 ovlp pairs", build_excised(6, 3, [(frozenset({0,1}), 1), (frozenset({0,2}), 1)]))
analyze_matrix("D63 +3 disj pairs", build_excised(6, 3, [(frozenset({0,1}), 1), (frozenset({2,3}), 1), (frozenset({4,5}), 1)]))
analyze_matrix("D63 +1 tri +1 pair(in)", build_excised(6, 3, [(frozenset({0,1,2}), 1), (frozenset({0,1}), 1)]))
analyze_matrix("D63 +1 tri +1 pair(mix)", build_excised(6, 3, [(frozenset({0,1,2}), 1), (frozenset({0,3}), 1)]))
analyze_matrix("D63 +1 tri +2 pairs", build_excised(6, 3, [(frozenset({0,1,2}), 1), (frozenset({0,3}), 1), (frozenset({1,4}), 1)]))

print("\n=== 2. EXCISED DELTA(7, 3) WITH 3-SUBSET & 2-SUBSET CUTS (d=7) ===", flush=True)
analyze_matrix("D73 +1 tri", build_excised(7, 3, [(frozenset({0,1,2}), 1)]))
analyze_matrix("D73 +2 disj tris", build_excised(7, 3, [(frozenset({0,1,2}), 1), (frozenset({3,4,5}), 1)]))
analyze_matrix("D73 +2 ovlp1 tris", build_excised(7, 3, [(frozenset({0,1,2}), 1), (frozenset({0,3,4}), 1)]))
analyze_matrix("D73 +2 ovlp2 tris", build_excised(7, 3, [(frozenset({0,1,2}), 1), (frozenset({0,1,3}), 1)]))
analyze_matrix("D73 +3 fano tris", build_excised(7, 3, [(frozenset({0,1,2}), 1), (frozenset({0,3,4}), 1), (frozenset({1,3,5}), 1)]))
analyze_matrix("D73 +4 fano tris", build_excised(7, 3, [(frozenset({0,1,2}), 1), (frozenset({0,3,4}), 1), (frozenset({1,3,5}), 1), (frozenset({2,4,5}), 1)]))
analyze_matrix("D73 +1 pair(low=0)", build_excised(7, 3, [(frozenset({0,1}), 0)]))
analyze_matrix("D73 +2 disj pairs(0)", build_excised(7, 3, [(frozenset({0,1}), 0), (frozenset({2,3}), 0)]))
analyze_matrix("D73 +3 disj pairs(0)", build_excised(7, 3, [(frozenset({0,1}), 0), (frozenset({2,3}), 0), (frozenset({4,5}), 0)]))
analyze_matrix("D73 +1 pair(low=1)", build_excised(7, 3, [(frozenset({0,1}), 1)]))

print("\n=== 3. EXCISED DELTA(7, 2) WITH 3-SUBSET CUTS (d=7) ===", flush=True)
analyze_matrix("D72 +1 tri(low=0)", build_excised(7, 2, [(frozenset({0,1,2}), 0)]))
analyze_matrix("D72 +2 disj tris(0)", build_excised(7, 2, [(frozenset({0,1,2}), 0), (frozenset({3,4,5}), 0)]))

print("\n=== 4. EXCISED DELTA(8, 4) & DELTA(8, 3) (d=8) ===", flush=True)
analyze_matrix("D83 +1 tri", build_excised(8, 3, [(frozenset({0,1,2}), 1)]), solve_milp=False)
analyze_matrix("D84 +1 tri", build_excised(8, 4, [(frozenset({0,1,2}), 1)]), solve_milp=False)
analyze_matrix("D84 +2 disj tris", build_excised(8, 4, [(frozenset({0,1,2}), 1), (frozenset({3,4,5}), 1)]), solve_milp=True, time_limit=10.0)
analyze_matrix("D84 +3 tris", build_excised(8, 4, [(frozenset({0,1,2}), 1), (frozenset({3,4,5}), 1), (frozenset({0,3,6}), 1)]), solve_milp=True, time_limit=10.0)
analyze_matrix("D84 +4 tris", build_excised(8, 4, [(frozenset({0,1,2}), 1), (frozenset({3,4,5}), 1), (frozenset({0,3,6}), 1), (frozenset({1,4,7}), 1)]), solve_milp=True, time_limit=10.0)
analyze_matrix("D84 +1 quad(low=1)", build_excised(8, 4, [(frozenset({0,1,2,3}), 1)]), solve_milp=True, time_limit=10.0)
analyze_matrix("D84 +2 quads(1,2)", build_excised(8, 4, [(frozenset({0,1,2,3}), 1), (frozenset({0,1,4,5}), 1)]), solve_milp=True, time_limit=10.0)
