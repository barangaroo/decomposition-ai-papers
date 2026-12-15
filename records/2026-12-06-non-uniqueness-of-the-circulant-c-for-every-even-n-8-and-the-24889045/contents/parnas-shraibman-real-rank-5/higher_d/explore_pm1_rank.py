import numpy as np
from fractions import Fraction
from itertools import product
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

def det_adj_exact(B):
    r = len(B)
    def det_f(M):
        n = len(M)
        A = [list(row) for row in M]
        prev = 1; sgn = 1
        for k in range(n):
            piv = next((i for i in range(k, n) if A[i][k] != 0), -1)
            if piv == -1: return 0
            if piv != k: A[k], A[piv] = A[piv], A[k]; sgn = -sgn
            for i in range(k+1, n):
                for j in range(k+1, n):
                    A[i][j] = (A[i][j]*A[k][k] - A[i][k]*A[k][j]) // prev
                A[i][k] = 0
            prev = A[k][k]
        return sgn * A[n-1][n-1]
    det = det_f(B)
    if det == 0: return 0, None
    adj = [[0]*r for _ in range(r)]
    for i in range(r):
        for j in range(r):
            sub = [[B[a][b] for b in range(r) if b != j] for a in range(r) if a != i]
            c = det_f(sub)
            if (i + j) % 2: c = -c
            adj[j][i] = c
    return det, adj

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

def exact_rbool_milp(M, time_limit=10.0):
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

def explore_pm1(r, n_samples=2000, min_half=6):
    # Vectors in {-1, +1}^r with first entry +1: size 2^{r-1}
    vecs = [[1] + list(t) for t in product([-1, 1], repeat=r - 1)]
    V = len(vecs) # 16 for r=5, 32 for r=6, 64 for r=7
    V_arr = np.array(vecs, dtype=np.int64)
    rng = np.random.default_rng(100 + r)
    
    # For r=5, ALL 5x5 nonsingular {-1,+1} matrices up to row/col sign flips have rows in vecs (16 choose 5 = 4368!!)!
    # WAIT A SECOND!! For r=5, C(16, 5) = 4,368 IS TINY — WE CAN CHECK EVERY SINGLE 5x5 {-1,+1} BASIS EXHAUSTIVELY!!
    from itertools import combinations
    if r == 5:
        # First row can be fixed to (1,1,1,1,1) by column sign flips! So choose 4 more from 15: C(15, 4) = 1,365!!
        bases = [[0] + list(c) for c in combinations(range(1, V), 4)]
        print(f"=== EXHAUSTIVE {-1,+1} RANK r=5 (d=6): ALL {len(bases)} bases (w/ row0=+1) ===", flush=True)
    else:
        bases = [[0] + rng.choice(range(1, V), size=r - 1, replace=False).tolist() for _ in range(n_samples)]
        print(f"=== SAMPLED {-1,+1} RANK r={r} (d={r+1}): {len(bases)} bases ===", flush=True)

    seen_H = set()
    best_results = []
    for b_idx, row_ids in enumerate(bases):
        B = [vecs[i] for i in row_ids]
        det, adj = det_adj_exact(B)
        if det == 0: continue
        adj_np = np.array(adj, dtype=np.int64)
        # Compute S = V_arr @ adj_np @ V_arr.T -> edge iff abs(S[i,j]) == abs(det)!
        S = (V_arr @ adj_np) @ V_arr.T
        abs_det = abs(det)
        ok_mat = (np.abs(S) == abs_det)
        # Find maximal bicliques (R, C) in ok_mat with |R| >= min_half and |C| >= min_half
        row_masks = [0] * V
        for i in range(V):
            m = 0
            for j in range(V):
                if ok_mat[i, j]: m |= (1 << j)
            row_masks[i] = m
        # Basis rows: row_ids (Wait: in B, rows are B[0..r-1], cols are B^T's cols, wait:
        # every vector in vecs has r^T B^{-1} (B e_k) = r_k in {-1, +1}, so all r cols of B are in C automatically!)
        # Actually we can just enumerate maximal bicliques in ok_mat directly (it's only 16x16 or 32x32!)
        extra = [i for i in range(V) if bin(row_masks[i]).count("1") >= min_half]
        if len(extra) < min_half: continue
        extra.sort(key=lambda i: -bin(row_masks[i]).count("1"))
        
        bicliques = []
        nodes = [0]
        def cbo(idx, cur_R, cur_C):
            nodes[0] += 1
            if nodes[0] > 3000: return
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
            # Check exact rank of H == r
            if int(np.linalg.matrix_rank(H.astype(float))) != r: continue
            # Build D((J+H)/2): size (2|R|) x (2|C|), rank <= r+1!
            A = (H + 1) // 2
            M = np.block([[A, 1 - A], [1 - A, A]])
            # Rough sig to dedup
            nr, nc = M.shape
            sig = (min(nr, nc), max(nr, nc), abs(det), tuple(sorted(np.abs(H @ H.T).flatten().tolist()[:12])))
            if sig in seen_H: continue
            seen_H.add(sig)
            best_results.append((min(nr, nc), max(nr, nc), abs(det), M, H))
    
    best_results.sort(key=lambda x: (x[0], x[1]), reverse=True)
    print(f"Found {len(best_results)} unique doubled-pm1 matrices for d={r+1}! Max min(n,m)={best_results[0][0] if best_results else 0}")
    # Inspect top 15
    for idx, (mn, mx, adet, M, H) in enumerate(best_results[:15]):
        er = exact_rank(M.tolist())
        if r == 5:
            lb, ub, nrects = exact_rbool_milp(M, time_limit=8.0)
            rbin12 = solve_rbin_sat(M, 12, conflicts=200000) if ub >= 12 else True
            mark = " *** R_BIN >= 13!!! ***" if rbin12 is False else (" *** R_BOOL >= 13!!! ***" if lb >= 13 else "")
            print(f"  [{idx:2d}] {M.shape} (H {H.shape}, |det|={adet}) R_real={er}: R_bool=[{lb},{ub}] (rects={nrects}), R_bin<=12? {rbin12}{mark}", flush=True)
            if lb >= 13 or rbin12 is False:
                np.save(f"./higher_d/results/pm1_d{er}_{idx}.npy", M)
        else:
            # For r=6,7 just compute area_LB and save largest!
            rects = maximal_rects(M) if min(M.shape) <= 22 else []
            max_a = max((bin(rm).count("1") * bin(cm).count("1") for rm, cm in rects), default=-1)
            alb = (int(M.sum()) + max_a - 1) // max_a if max_a > 0 else -1
            print(f"  [{idx:2d}] {M.shape} (H {H.shape}, |det|={adet}) R_real={er}: ones={M.sum()}, max_rect={max_a}, area_LB={alb}", flush=True)
            if idx < 5:
                np.save(f"./higher_d/results/pm1_d{er}_{idx}.npy", M)

if __name__ == "__main__":
    explore_pm1(5, min_half=6)
    explore_pm1(6, n_samples=1500, min_half=9)
