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

def solve_rbin_sat(M, k, conflicts=500000):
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
                s.add_clause([uvar(ri, idx)]); s.add_clause([vvar(idx, ci)])
        for i in range(n):
            for j in range(m):
                if M[i, j] == 0:
                    for t in range(k): s.add_clause([-uvar(i, t), -vvar(t, j)])
                else:
                    lits = []
                    for t in range(k):
                        z = nxt; nxt += 1
                        s.add_clause([-z, uvar(i, t)]); s.add_clause([-z, vvar(t, j)])
                        s.add_clause([-uvar(i, t), -vvar(t, j), z])
                        lits.append(z)
                    s.add_clause(lits)
                    for a in range(k):
                        for b in range(a + 1, k):
                            s.add_clause([-lits[a], -lits[b]])
        s.conf_budget(conflicts)
        return s.solve_limited()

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

# 1. Check R_bin on d7_excised_3_lb15_ub15.npy (19x22, R_real=7, R_bool=15)!
print("=== 1. CHECKING R_bin ON d=7 (19x22, R_bool=15) & SECTIONS OF M8_0 ===", flush=True)
M7_3 = np.load("./higher_d/results/d7_excised_3_lb15_ub15.npy")
r15 = solve_rbin_sat(M7_3, 15, conflicts=600000)
print(f"d7_excised_3 {M7_3.shape}: R_bin <= 15? {r15}", flush=True)

M8_0 = np.load("./higher_d/results/d8_excised_0_alb16_lb18.npy")
# Check exact MILP with 25s limit on M8_0 and check its rank-7 sections!
best_s7_lp = 0.0
for j in range(M8_0.shape[1]):
    for val in [0, 1]:
        sub = kernel(M8_0[M8_0[:, j] == val])
        if min(sub.shape) >= 15:
            er = exact_rank(sub.tolist())
            if er == 7:
                out = exact_lp_cert(sub, cap=6000)
                if out and out[0] > best_s7_lp:
                    best_s7_lp = out[0]
                    print(f"  M8_0 rank-7 section col={j} val={val} {sub.shape}: exact LP={out[0]:.4f} (R_bool >= {out[1]}, rects={out[3]})", flush=True)
                    if out[1] >= 16:
                        np.save(f"./higher_d/results/d7_from_m8_lb{out[1]}.npy", sub)

# 2. Test partial Steiner Triple Systems (linear 3-hypergraphs) on Delta(8, 4) (d=8)!
# Max packing of 8 points into triples (every pair covered <= 1 time): 8 triples!
# E.g. STS(8) packing:
sts8 = [frozenset(x) for x in [
    {0,1,2}, {0,3,4}, {0,5,6}, {1,3,5}, {1,4,7}, {2,3,7}, {2,4,6}, {5,7,6} # wait {5,6,7} shares {5,6} with {0,5,6}! Fix!
]]
# True packing of 8 triples on {0..7}:
# Delete point 8 from STS(9) = AG(2,3) -> 12 - 4 = 8 triples! EVERY pair covered <= 1 time!
ag23 = [frozenset(x) for x in [
    {0,1,2}, {3,4,5}, {6,7,8},  # horizontal
    {0,3,6}, {1,4,7}, {2,5,8},  # vertical
    {0,4,8}, {1,5,6}, {2,3,7},  # diag 1
    {0,5,7}, {1,3,8}, {2,4,6},  # diag 2
]]
sts8 = [L for L in ag23 if 8 not in L]
assert len(sts8) == 8
for a, b in combinations(sts8, 2):
    assert len(a & b) <= 1

print("\n=== 2. PARTIAL STS(8) (AG(2,3)\\{8}) ON DELTA(8, 4) (d=8) ===", flush=True)
best8_lp = 17.9
seen8 = set()
for t in [3, 4, 5, 6, 7, 8]:
    for sub in combinations(sts8, t):
        K = build_excised(8, 4, [(H, 1) for H in sub])
        if min(K.shape) < 16: continue
        sig = (K.shape, int(K.sum()))
        if sig in seen8: continue
        seen8.add(sig)
        out = exact_lp_cert(K, cap=10000)
        if out is None: continue
        lpv, ilb, frac, R, _ = out
        if lpv >= 17.0:
            er = exact_rank(K.tolist())
            mark = " *** NEW d=8 RECORD!! ***" if lpv > best8_lp else ""
            if lpv > best8_lp: best8_lp = lpv
            print(f"  STS8 t={t} {K.shape} R_real={er} ones={K.sum()} rects={R} -> EXACT LP={lpv:.4f} ({frac}) => R_bool >= {ilb}{mark}", flush=True)
            if ilb >= 19:
                np.save(f"./higher_d/results/d8_sts8_t{t}_lb{ilb}.npy", K)

# Also check Fano7 + triples containing 7 on Delta(8, 4)!
fano7 = [frozenset(x) for x in [{0,1,2},{0,3,4},{0,5,6},{1,3,5},{1,4,6},{2,3,6},{2,4,5}]]
print("\n=== 3. FANO7 SUBSETS ON DELTA(8, 4) (d=8) ===", flush=True)
for t in [3, 4, 5, 6, 7]:
    for sub in list(combinations(fano7, t))[:20]:
        K = build_excised(8, 4, [(H, 1) for H in sub])
        if min(K.shape) < 16: continue
        sig = (K.shape, int(K.sum()))
        if sig in seen8: continue
        seen8.add(sig)
        out = exact_lp_cert(K, cap=10000)
        if out is None: continue
        lpv, ilb, frac, R, _ = out
        if lpv >= 17.5:
            er = exact_rank(K.tolist())
            mark = " *** NEW d=8 RECORD!! ***" if lpv > best8_lp else ""
            if lpv > best8_lp: best8_lp = lpv
            print(f"  Fano7 t={t} {K.shape} R_real={er} ones={K.sum()} rects={R} -> EXACT LP={lpv:.4f} ({frac}) => R_bool >= {ilb}{mark}", flush=True)
            if ilb >= 19:
                np.save(f"./higher_d/results/d8_fano7_t{t}_lb{ilb}.npy", K)

# 4. AG(2,3) = STS(9) lines on Delta(9, 4) (d=9)!!
print("\n=== 4. AFFINE PLANE AG(2,3) = STS(9) LINES ON DELTA(9, 4) (d=9) ===", flush=True)
best9_lp = 19.0
seen9 = set()
rng = np.random.default_rng(999)
for t in [4, 5, 6, 7, 8, 9, 10, 11, 12]:
    # Sample up to 35 combinations of t lines of AG(2,3)
    all_c = list(combinations(ag23, t))
    if len(all_c) > 35:
        idxs = rng.choice(len(all_c), size=35, replace=False)
        sample = [all_c[i] for i in idxs]
    else:
        sample = all_c
    for sub in sample:
        K = build_excised(9, 4, [(H, 1) for H in sub])
        if min(K.shape) < 18 or K.shape[0] > 75: continue
        sig = (K.shape, int(K.sum()))
        if sig in seen9: continue
        seen9.add(sig)
        out = exact_lp_cert(K, cap=12000)
        if out is None: continue
        lpv, ilb, frac, R, _ = out
        if lpv > best9_lp:
            er = exact_rank(K.tolist())
            if er == 9:
                best9_lp = lpv
                print(f"  *** NEW d=9 RECORD! AG23 t={t} {K.shape} R_real={er} ones={K.sum()} rects={R} -> EXACT LP={lpv:.4f} => R_bool >= {ilb} ***", flush=True)
                np.save(f"./higher_d/results/d9_ag23_t{t}_lb{ilb}.npy", K)
