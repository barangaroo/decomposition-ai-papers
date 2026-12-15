import numpy as np
from fractions import Fraction
from itertools import combinations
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

def build_delta(d, k):
    subsets = list(combinations(range(d), k))
    n = len(subsets)
    M = np.zeros((n, 2 * d), dtype=int)
    for idx, S in enumerate(subsets):
        for i in range(d):
            if i in S: M[idx, i] = 1
            else: M[idx, d + i] = 1
    return M

def maximal_rects(M):
    # All maximal all-1 rectangles (row_mask, col_mask)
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

def exact_rbool_ilp_or_sat(M, lb, ub):
    # Set cover over maximal rectangles using scipy MILP (HiGHS)!
    from scipy.optimize import milp, LinearConstraint, Bounds
    rects = maximal_rects(M)
    ones = [(i, j) for i in range(M.shape[0]) for j in range(M.shape[1]) if M[i, j] == 1]
    R = len(rects)
    E = len(ones)
    # Build incidence matrix A of size E x R
    A = np.zeros((E, R), dtype=np.float64)
    for r_idx, (rm, cm) in enumerate(rects):
        for e_idx, (i, j) in enumerate(ones):
            if ((rm >> i) & 1) and ((cm >> j) & 1):
                A[e_idx, r_idx] = 1.0
    c = np.ones(R, dtype=np.float64)
    res = milp(c=c, integrality=np.ones(R), bounds=Bounds(0, 1),
               constraints=LinearConstraint(A, 1.0, np.inf))
    assert res.success
    val = int(round(res.fun))
    # Verify cover explicitly
    chosen = [rects[k] for k in range(R) if res.x[k] > 0.5]
    assert len(chosen) == val
    cov = np.zeros_like(M)
    for rm, cm in chosen:
        for i in range(M.shape[0]):
            if (rm >> i) & 1:
                for j in range(M.shape[1]):
                    if (cm >> j) & 1:
                        assert M[i, j] == 1
                        cov[i, j] = 1
    assert np.array_equal(cov, M)
    return val, R

def solve_rbin_sat(M, k, sym_break=True):
    n, m = M.shape
    with Cadical195() as s:
        def uvar(i, t): return 1 + i * k + t
        def vvar(t, j): return 1 + n * k + t * m + j
        nxt = 1 + n * k + k * m
        # Optional symmetry breaking: find a greedy isolation set of size s_iso and fix those to rectangles 0..s_iso-1
        iso = []
        for i in range(n):
            for j in range(m):
                if M[i, j] == 1:
                    ok = True
                    for ri, ci in iso:
                        if i == ri or j == ci or (M[i, ci] == 1 and M[ri, j] == 1):
                            ok = False; break
                    if ok:
                        iso.append((i, j))
        if sym_break:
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
        sat = s.solve()
        if not sat:
            return False, None
        model = set(s.get_model())
        U = np.array([[1 if uvar(i, t) in model else 0 for t in range(k)] for i in range(n)], dtype=int)
        V = np.array([[1 if vvar(t, j) in model else 0 for j in range(m)] for t in range(k)], dtype=int)
        assert np.array_equal(U @ V, M)
        return True, (U, V)

for d, k in [(5, 2), (6, 2), (6, 3), (7, 2), (7, 3)]:
    M = build_delta(d, k)
    er = exact_rank(M.tolist())
    t0 = time.time()
    rbool, nrects = exact_rbool_ilp_or_sat(M, 1, min(M.shape))
    dt_b = time.time() - t0
    print(f"Delta({d},{k}) {M.shape}: R_real={er}, max_rects={nrects}, EXACT R_bool={rbool} ({dt_b:.2f}s)", flush=True)
    # Test R_bin = rbool, rbool+1, ...
    rbin = None
    for cand in range(rbool, min(M.shape) + 1):
        t1 = time.time()
        ok, uv = solve_rbin_sat(M, cand)
        dt = time.time() - t1
        print(f"   R_bin <= {cand}? {ok} ({dt:.2f}s)", flush=True)
        if ok:
            rbin = cand
            break
    print(f"==> Delta({d},{k}): R_real={er}, R_bool={rbool}, R_bin={rbin}", flush=True)
