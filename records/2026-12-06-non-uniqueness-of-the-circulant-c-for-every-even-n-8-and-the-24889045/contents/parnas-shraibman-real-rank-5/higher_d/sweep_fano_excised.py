import numpy as np
from fractions import Fraction
from itertools import combinations
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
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

def maximal_rects(M, cap=8000):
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

def exact_rbool_milp(M, time_limit=15.0):
    rects = maximal_rects(M, cap=6000)
    if rects is None: return -1, -1, -1, -1
    max_a = max(bin(rm).count("1") * bin(cm).count("1") for rm, cm in rects)
    ones = [(i, j) for i in range(M.shape[0]) for j in range(M.shape[1]) if M[i, j] == 1]
    R = len(rects); E = len(ones)
    alb = (E + max_a - 1) // max_a
    if R > 3500:
        return alb, min(M.shape), R, max_a
    A = lil_matrix((E, R), dtype=np.float64)
    for r_idx, (rm, cm) in enumerate(rects):
        for e_idx, (i, j) in enumerate(ones):
            if ((rm >> i) & 1) and ((cm >> j) & 1): A[e_idx, r_idx] = 1.0
    res = milp(c=np.ones(R), integrality=np.ones(R), bounds=Bounds(0, 1),
               constraints=LinearConstraint(A.tocsc(), 1.0, np.inf),
               options={"time_limit": time_limit})
    if res.status == 0:
        v = int(round(res.fun))
        return v, v, R, max_a
    lb = int(np.ceil(res.mip_dual_bound - 1e-6)) if res.mip_dual_bound is not None else alb
    ub = int(round(res.fun)) if res.x is not None else min(M.shape)
    return lb, ub, R, max_a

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
        res = s.solve_limited()
        if res is True:
            model = set(s.get_model())
            U = np.array([[1 if uvar(i, t) in model else 0 for t in range(k)] for i in range(n)], dtype=int)
            V = np.array([[1 if vvar(t, j) in model else 0 for j in range(m)] for t in range(k)], dtype=int)
            assert np.array_equal(U @ V, M)
        return res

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

# 1. Check exact R_bin of D73 + 3 fano tris!
M_fano3 = build_excised(7, 3, [(frozenset({0,1,2}), 1), (frozenset({0,3,4}), 1), (frozenset({1,3,5}), 1)])
print("=== 1. EXACT R_bin OF D73 + 3 FANO TRIS (20x20, R_real=7, R_bool=15) ===", flush=True)
for k in [15, 16, 17]:
    t0 = time.time()
    res = solve_rbin_sat(M_fano3, k, conflicts=600000)
    print(f"  R_bin <= {k}? {res} ({time.time()-t0:.2f}s)", flush=True)
    if res is True: break

# Check rank-6 sections of M_fano3!
print("\n=== 2. RANK-6 SECTIONS OF M_fano3 ===", flush=True)
best_s6 = 0
for j in range(M_fano3.shape[1]):
    for val in [0, 1]:
        sub = kernel(M_fano3[M_fano3[:, j] == val])
        if min(sub.shape) >= 10:
            er = exact_rank(sub.tolist())
            if er == 6:
                lb, ub, nr, ma = exact_rbool_milp(sub, time_limit=5.0)
                if lb > best_s6:
                    best_s6 = lb
                    print(f"  col {j} val={val}: {sub.shape} R_real=6 -> R_bool=[{lb},{ub}]", flush=True)
print("  Max R_bool of rank-6 sections of M_fano3:", best_s6, flush=True)

# 2. Sweep ALL random/structured 3, 4, 5, 6-triple cuts on Delta(7, 3)!
print("\n=== 3. SWEEPING 3..6 TRIPLE CUTS ON DELTA(7, 3) (d=7) ===", flush=True)
all_tris7 = [frozenset(t) for t in combinations(range(7), 3)]
rng = np.random.default_rng(2026)
seen_sig = set()
best_d7_cands = []
# Include ALL 3-sets of Fano lines + 4-sets + random 3,4,5-sets of triples!
fano_lines = [frozenset(x) for x in [{0,1,2},{0,3,4},{0,5,6},{1,3,5},{1,4,6},{2,3,6},{2,4,5}]]
test_configs = []
for sz in [3, 4, 5]:
    for c in combinations(fano_lines, sz):
        test_configs.append(("fano", c))
for sz in [3, 4, 5]:
    for _ in range(400):
        idx = rng.choice(len(all_tris7), size=sz, replace=False)
        test_configs.append(("rand", tuple(all_tris7[i] for i in idx)))

for tag, tris in test_configs:
    cuts = [(H, 1) for H in tris]
    K = build_excised(7, 3, cuts)
    if min(K.shape) < 15: continue
    rects = maximal_rects(K, cap=3000)
    if rects is None: continue
    max_a = max(bin(rm).count("1") * bin(cm).count("1") for rm, cm in rects)
    ones = int(K.sum())
    alb = (ones + max_a - 1) // max_a
    sig = (K.shape, ones, max_a, len(rects))
    if sig in seen_sig: continue
    seen_sig.add(sig)
    if alb >= 12 or min(K.shape) >= 18:
        best_d7_cands.append((alb, min(K.shape), max(K.shape), max_a, len(rects), tag, tris, K))

best_d7_cands.sort(key=lambda x: (x[0], x[1], -x[3]), reverse=True)
print(f"Found {len(best_d7_cands)} strong Delta(7,3) candidates; solving top 20 with HiGHS MILP...", flush=True)
for idx, (alb, mn, mx, ma, nr, tag, tris, K) in enumerate(best_d7_cands[:20]):
    er = exact_rank(K.tolist())
    lb, ub, _, _ = exact_rbool_milp(K, time_limit=12.0)
    mark = " *** >= 16!!! ***" if lb >= 16 else (" *** 15 ***" if lb == 15 else "")
    print(f"  [{idx:2d}] {tag:4s} t={len(tris)} {K.shape} R_real={er} ones={K.sum()} max_r={ma} alb={alb} rects={nr} -> R_bool=[{lb},{ub}]{mark}", flush=True)
    if lb >= 15:
        np.save(f"./higher_d/results/d7_excised_{idx}_lb{lb}_ub{ub}.npy", K)

# 3. Sweep 3..7 triple/quad cuts on Delta(8, 4) (d=8)!
print("\n=== 4. SWEEPING 4..7 TRIPLE CUTS ON DELTA(8, 4) (d=8) ===", flush=True)
all_tris8 = [frozenset(t) for t in combinations(range(8), 3)]
seen8 = set()
cands8 = []
# Try Fano on {0..6} + triples touching 7, and random 4,5,6,7 triples
for sz in [4, 5, 6, 7]:
    for _ in range(300):
        idx = rng.choice(len(all_tris8), size=sz, replace=False)
        tris = tuple(all_tris8[i] for i in idx)
        K = build_excised(8, 4, [(H, 1) for H in tris])
        if min(K.shape) < 18: continue
        rects = maximal_rects(K, cap=4000)
        if rects is None: continue
        max_a = max(bin(rm).count("1") * bin(cm).count("1") for rm, cm in rects)
        ones = int(K.sum())
        alb = (ones + max_a - 1) // max_a
        sig = (K.shape, ones, max_a, len(rects))
        if sig in seen8: continue
        seen8.add(sig)
        if alb >= 16:
            cands8.append((alb, min(K.shape), max(K.shape), max_a, len(rects), tris, K))

cands8.sort(key=lambda x: (x[0], x[1], -x[3]), reverse=True)
print(f"Found {len(cands8)} strong Delta(8,4) candidates with area_LB >= 16! Solving top 12...", flush=True)
for idx, (alb, mn, mx, ma, nr, tris, K) in enumerate(cands8[:12]):
    er = exact_rank(K.tolist())
    lb, ub, _, _ = exact_rbool_milp(K, time_limit=12.0)
    mark = " *** >= 19!!! ***" if lb >= 19 else (" *** >= 17! ***" if lb >= 17 else "")
    print(f"  [{idx:2d}] t={len(tris)} {K.shape} R_real={er} ones={K.sum()} max_r={ma} alb={alb} rects={nr} -> R_bool=[{lb},{ub}]{mark}", flush=True)
    if lb >= 17 or alb >= 17:
        np.save(f"./higher_d/results/d8_excised_{idx}_alb{alb}_lb{lb}.npy", K)
