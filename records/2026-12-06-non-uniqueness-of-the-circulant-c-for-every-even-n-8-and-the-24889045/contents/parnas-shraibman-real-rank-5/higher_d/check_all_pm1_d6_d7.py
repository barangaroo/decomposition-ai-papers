import numpy as np
from fractions import Fraction
from itertools import product, combinations
from scipy.optimize import milp, LinearConstraint, Bounds
from pysat.solvers import Cadical195
import sys, time
sys.path.insert(0, "./higher_d")
from explore_pm1_rank import exact_rank, det_adj_exact, maximal_rects, exact_rbool_milp, solve_rbin_sat

def fast_max_rect_area(M):
    m, n = M.shape
    if m > n: M = M.T; m, n = n, m
    row_masks = [0] * m
    for i in range(m):
        mask = 0
        for j in range(n):
            if M[i, j]: mask |= (1 << j)
        row_masks[i] = mask
    closures = set(row_masks); closures.discard(0)
    cur = set(closures)
    while cur and len(closures) < 10000:
        nxt = set()
        for a in cur:
            for b in row_masks:
                c = a & b
                if c and c not in closures:
                    closures.add(c); nxt.add(c)
        cur = nxt
    best = 0
    for cm in closures:
        w = bin(cm).count("1")
        h = sum(1 for rm in row_masks if (rm & cm) == cm)
        if w * h > best: best = w * h
    return best, len(closures)

def run_pm1_by_alb(r, n_samples=4000, min_half=6):
    vecs = [[1] + list(t) for t in product([-1, 1], repeat=r - 1)]
    V = len(vecs)
    V_arr = np.array(vecs, dtype=np.int64)
    rng = np.random.default_rng(777 + r)
    if r == 5:
        bases = [[0] + list(c) for c in combinations(range(1, V), 4)]
    else:
        bases = [[0] + rng.choice(range(1, V), size=r - 1, replace=False).tolist() for _ in range(n_samples)]
    
    seen = set()
    cands = []
    for row_ids in bases:
        B = [vecs[i] for i in row_ids]
        det, adj = det_adj_exact(B)
        if det == 0: continue
        adj_np = np.array(adj, dtype=np.int64)
        S = (V_arr @ adj_np) @ V_arr.T
        ok_mat = (np.abs(S) == abs(det))
        row_masks = [0] * V
        for i in range(V):
            m = 0
            for j in range(V):
                if ok_mat[i, j]: m |= (1 << j)
            row_masks[i] = m
        extra = [i for i in range(V) if bin(row_masks[i]).count("1") >= min_half]
        if len(extra) < min_half: continue
        extra.sort(key=lambda i: -bin(row_masks[i]).count("1"))
        
        nodes = [0]
        bicliques = []
        def cbo(idx, cur_R, cur_C):
            nodes[0] += 1
            if nodes[0] > 2000: return
            nc = bin(cur_C).count("1")
            if nc < min_half: return
            closed_R = cur_R
            for k in range(idx, len(extra)):
                u = extra[k]
                if (row_masks[u] & cur_C) == cur_C: closed_R |= (1 << u)
            for k in range(idx):
                u = extra[k]
                if not ((cur_R >> u) & 1) and (row_masks[u] & cur_C) == cur_C: return
            nr = bin(closed_R).count("1")
            if nr >= min_half and nc >= min_half:
                bicliques.append((closed_R, cur_C))
            for k in range(idx, len(extra)):
                u = extra[k]
                if (closed_R >> u) & 1: continue
                nxt_C = cur_C & row_masks[u]
                if bin(nxt_C).count("1") >= min_half:
                    cbo(k + 1, closed_R | (1 << u), nxt_C)
        cbo(0, 0, (1 << V) - 1)
        
        for Rm, Cm in bicliques:
            R_idx = [i for i in range(V) if (Rm >> i) & 1]
            C_idx = [j for j in range(V) if (Cm >> j) & 1]
            H = (S[np.ix_(R_idx, C_idx)] // det).astype(int)
            if int(np.linalg.matrix_rank(H.astype(float))) != r: continue
            A = (H + 1) // 2
            M = np.block([[A, 1 - A], [1 - A, A]])
            ones = int(M.sum())
            area, ncl = fast_max_rect_area(M)
            alb = (ones + area - 1) // area if area > 0 else 0
            sig = (min(M.shape), max(M.shape), ones, area, ncl)
            if sig in seen: continue
            seen.add(sig)
            cands.append((alb, min(M.shape), max(M.shape), area, ncl, abs(det), M))
    
    cands.sort(key=lambda x: (x[0], x[1], x[2]), reverse=True)
    print(f"\n=== r={r} (d={r+1}): {len(cands)} distinct signatures (sorted by area_LB) ===", flush=True)
    for idx, (alb, mn, mx, area, ncl, adet, M) in enumerate(cands[:20]):
        er = exact_rank(M.tolist())
        if r == 5:
            lb, ub, nr = exact_rbool_milp(M, time_limit=10.0)
            rbin12 = solve_rbin_sat(M, 12, conflicts=300000) if ub >= 11 else True
            mark = " *** >= 13!!! ***" if (lb >= 13 or rbin12 is False) else ""
            print(f"  [{idx:2d}] {M.shape} R_real={er} |det|={adet} ones={M.sum()} max_r={area} alb={alb} -> R_bool=[{lb},{ub}] R_bin<=12? {rbin12}{mark}", flush=True)
            if lb >= 13 or rbin12 is False:
                np.save(f"./higher_d/results/pm1_d6_win_{idx}.npy", M)
        else:
            lb, ub, nr = exact_rbool_milp(M, time_limit=8.0) if ncl <= 1500 else (alb, min(M.shape), ncl)
            mark = " *** BEATS 14!!! ***" if lb >= 15 else ""
            print(f"  [{idx:2d}] {M.shape} R_real={er} |det|={adet} ones={M.sum()} max_r={area} alb={alb} rects={ncl} -> R_bool=[{lb},{ub}]{mark}", flush=True)
            if lb >= 15 or alb >= 14:
                np.save(f"./higher_d/results/pm1_d7_top_{idx}_lb{lb}.npy", M)

if __name__ == "__main__":
    run_pm1_by_alb(5, min_half=6)
    run_pm1_by_alb(6, n_samples=3000, min_half=7)
