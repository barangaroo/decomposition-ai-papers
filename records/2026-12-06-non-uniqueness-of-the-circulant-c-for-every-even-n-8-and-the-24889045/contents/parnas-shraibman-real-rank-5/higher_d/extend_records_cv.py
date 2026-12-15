import numpy as np
from fractions import Fraction
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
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

def all_candidate_cols(M):
    # Find d independent rows of M, compute exact RREF of M^T, enumerate all 2^d - 1 nonzero {0,1}^d patterns on pivot rows
    n, m = M.shape
    # RREF of M^T (m x n) to find pivot rows of M (which are pivot cols of M^T)
    A = [[Fraction(int(M[j, i])) for j in range(n)] for i in range(m)]
    piv_rows = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0: piv = i; break
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        for j in range(c, n): A[r][j] /= pv
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                for j in range(c, n): A[i][j] -= fac * A[r][j]
        piv_rows.append(c)
        r += 1
    d = r
    # Every col in colspan(M) is uniquely determined by its d values on piv_rows:
    # col = sum_{k=0}^{d-1} w_k * A[k, :]
    # Fast filter with float64, then exact Fraction verify!
    RREF_f = np.array([[float(A[k][j]) for j in range(n)] for k in range(d)])
    RREF_q = [[A[k][j] for j in range(n)] for k in range(d)]
    # Generate all 2^d - 1 bitmasks vectorized
    masks = np.arange(1, 1 << d, dtype=np.int32)
    W = ((masks[:, None] >> np.arange(d)[None, :]) & 1).astype(np.float64)
    Cols_f = W @ RREF_f # (2^d-1, n)
    ok_mask = np.all((np.abs(Cols_f) < 1e-6) | (np.abs(Cols_f - 1.0) < 1e-6), axis=1)
    good_indices = np.where(ok_mask)[0]
    cols = []
    for idx in good_indices:
        mask = int(masks[idx])
        col = []
        exact_ok = True
        for j in range(n):
            val = Fraction(0)
            for k in range(d):
                if (mask >> k) & 1: val += RREF_q[k][j]
            if val != 0 and val != 1:
                exact_ok = False; break
            col.append(int(val))
        if exact_ok and any(col):
            cols.append(col)
    return np.array(cols, dtype=int).T, d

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

def exact_lp_cert(M, cap=15000):
    rects = maximal_rects(M, cap=cap)
    if rects is None: return None
    ones = [(i, j) for i in range(M.shape[0]) for j in range(M.shape[1]) if M[i, j] == 1]
    R = len(rects); E = len(ones)
    A = lil_matrix((E, R), dtype=np.float64)
    for r_idx, (rm, cm) in enumerate(rects):
        for e_idx, (i, j) in enumerate(ones):
            if ((rm >> i) & 1) and ((cm >> j) & 1): A[e_idx, r_idx] = 1.0
    res = linprog(c=-np.ones(E), A_ub=A.T.tocsc(), b_ub=np.ones(R), bounds=(0, None), method="highs")
    if not res.success: return None
    Q = 1000000
    W = [max(0, int(math.floor(x * Q))) for x in res.x]
    max_s = 0
    for rm, cm in rects:
        s = 0
        for e_idx, (i, j) in enumerate(ones):
            if ((rm >> i) & 1) and ((cm >> j) & 1): s += W[e_idx]
        if s > max_s: max_s = s
    tot = sum(W)
    frac = Fraction(tot, max_s)
    int_lb = (tot + max_s - 1) // max_s
    return float(frac), int_lb, frac, R, (W, max_s, ones)

def strip_all_ones_col(M):
    # Removing all-ones col doesn't change LP much or let's keep all non-2sum cols!
    keep = [j for j in range(M.shape[1]) if M[:, j].sum() < M.shape[0]]
    return M[:, keep]

targets = [
    ("d7_fano3", "./higher_d/results/record_d7_D73_+3_fano_tris_lb15.npy"),
    ("d7_exc3", "./higher_d/results/d7_excised_3_lb15_ub15.npy"),
    ("d7_M13_iso", "./higher_d/results/bordered_m4_k3_f1_d7_n13.npy"),
    ("d8_sts8_t4", "./higher_d/results/d8_sts8_t4_38x24.npy"),
    ("d8_sts8_t5", "./higher_d/results/d8_sts8_t5_28x26.npy"),
    ("d9_ag23_t5", "./higher_d/results/d9_ag23_t5_lb21.npy"),
]

for name, path in targets:
    M = np.load(path)
    M_ext, d = all_candidate_cols(M)
    # Also check extending rows of M_ext!
    M_ext2, _ = all_candidate_cols(M_ext.T)
    M_ext2 = M_ext2.T
    print(f"\n=== {name}: orig {M.shape} (d={d}) -> full C(V) {M_ext.shape} -> full C(U) {M_ext2.shape} ===", flush=True)
    # Check LP on M_ext (without all-ones col/row just to avoid trivial 2-sum explosion if huge)
    M_clean = strip_all_ones_col(M_ext)
    if M_clean.shape[1] != M.shape[1]:
        out = exact_lp_cert(M_clean, cap=12000)
        if out:
            print(f"  M_ext (no 1-col) {M_clean.shape}: exact LP = {out[0]:.4f} (R_bool >= {out[1]}, rects={out[3]})", flush=True)
            if (d == 7 and out[1] >= 15) or (d == 8 and out[1] >= 19) or (d == 9 and out[1] >= 22):
                np.save(f"./higher_d/results/{name}_cv_lb{out[1]}.npy", M_clean)
        else:
            print(f"  M_ext (no 1-col) {M_clean.shape}: rects > 12000", flush=True)
    if M_ext2.shape != M_ext.shape:
        M_c2 = strip_all_ones_col(strip_all_ones_col(M_ext2).T).T
        if min(M_c2.shape) <= 45 and max(M_c2.shape) <= 60:
            out2 = exact_lp_cert(M_c2, cap=12000)
            if out2:
                print(f"  M_ext2 (no 1-rc) {M_c2.shape}: exact LP = {out2[0]:.4f} (R_bool >= {out2[1]}, rects={out2[3]})", flush=True)
