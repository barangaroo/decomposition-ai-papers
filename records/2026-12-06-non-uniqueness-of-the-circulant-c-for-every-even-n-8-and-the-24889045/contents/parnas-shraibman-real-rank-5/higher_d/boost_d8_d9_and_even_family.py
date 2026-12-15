import numpy as np
from fractions import Fraction
from itertools import combinations
from scipy.optimize import linprog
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
    return float(frac), int_lb, frac, R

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

# 1. Verify even-d family M^{++}_{3, 2p} for p = 3, 4, 5, 6, 7, 8!
print("=== 1. VERIFYING INFINITE EVEN-d FAMILY M^{++}_{3, 2p} (d=2p+4, i=6p+3=3d-9) ===", flush=True)
def build_M_plus(p):
    m = 2 * p
    C = np.zeros((m, m), dtype=int)
    for i in range(m):
        for j in range(p): C[i, (i + j) % m] = 1
    N = 3 * m + 1
    M = np.zeros((N, N), dtype=int)
    for a in range(3):
        M[a*m:(a+1)*m, a*m:(a+1)*m] = C
        b = (a + 1) % 3
        s = p if a == 0 else 0
        M[a*m:(a+1)*m, b*m:(b+1)*m] = np.roll(C, s, axis=1)
    M[3*m, 0:m] = 1
    M[2*m:3*m, 3*m] = 1
    M[3*m, 3*m] = 1
    return M

def build_M_plusplus(p):
    assert p >= 3
    M = build_M_plus(p)
    N = M.shape[0]
    u = M[0] - M[1] + M[2]
    v = M[:, 1] - M[:, 0] + M[:, p + 2]
    assert np.all((u == 0) | (u == 1)) and np.all((v == 0) | (v == 1))
    M2 = np.zeros((N + 2, N + 2), dtype=int)
    M2[:N, :N] = M
    M2[:N, N + 1] = v
    M2[N, :N] = u
    M2[N, N] = 1
    M2[N + 1, N] = 1
    M2[N + 1, N + 1] = 1
    return M2

for p in range(3, 9):
    M2 = build_M_plusplus(p)
    N2 = M2.shape[0]
    er = exact_rank(M2.tolist())
    assert er == 2 * p + 4
    assert np.all(np.diag(M2) == 1) and not np.any((M2 & M2.T) - np.eye(N2, dtype=int) > 0)
    print(f"  M^{{++}}_{{3,{2*p}}}: N={N2:2d}, exact R_real={er:2d}, R_bin=R_bool=i={N2:2d} (= 3d-9)", flush=True)

# 2. Try to beat LP=18.0 at d=8 (test 4..6 random triples on Delta(8,4), plus 4-subset mixes!)
print("\n=== 2. HUNTING EXACT LP > 18.0 AT d=8 (Delta(8,4)) ===", flush=True)
rng = np.random.default_rng(314159)
all_t8 = [frozenset(x) for x in combinations(range(8), 3)]
all_q8 = [frozenset(x) for x in combinations(range(8), 4)]
best8 = 18.0
seen8 = set()
# Also try greedy adding a 5th/6th triple or quad to STS8 t=4!
base_cuts = [(frozenset({0,1,2}), 1), (frozenset({3,4,5}), 1), (frozenset({0,3,6}), 1), (frozenset({1,4,7}), 1)]
# Try ALL 52 other triples and ALL 70 quads as a 5th cut!
for H in all_t8:
    if (H, 1) in base_cuts: continue
    K = build_excised(8, 4, base_cuts + [(H, 1)])
    if min(K.shape) < 19: continue
    sig = (K.shape, int(K.sum()))
    if sig in seen8: continue
    seen8.add(sig)
    out = exact_lp_cert(K, cap=8000)
    if out and out[0] > best8:
        best8 = out[0]
        er = exact_rank(K.tolist())
        print(f"  *** d=8 LP > 18!! base+tri {sorted(H)}: {K.shape} R_real={er} rects={out[3]} EXACT LP={out[0]:.5f} => R_bool>={out[1]} ***", flush=True)
        np.save(f"./higher_d/results/d8_lp_gt18_lb{out[1]}.npy", K)

for Q in all_q8:
    for low in [1, 2]:
        K = build_excised(8, 4, base_cuts + [(Q, low)])
        if min(K.shape) < 19: continue
        sig = (K.shape, int(K.sum()))
        if sig in seen8: continue
        seen8.add(sig)
        out = exact_lp_cert(K, cap=8000)
        if out and out[0] > best8:
            best8 = out[0]
            er = exact_rank(K.tolist())
            print(f"  *** d=8 LP > 18!! base+quad {sorted(Q)}(low={low}): {K.shape} R_real={er} rects={out[3]} EXACT LP={out[0]:.5f} => R_bool>={out[1]} ***", flush=True)
            np.save(f"./higher_d/results/d8_lp_gt18_q_lb{out[1]}.npy", K)

# Also try 150 random 4,5-triple sets on Delta(8,4)
for _ in range(150):
    sz = int(rng.choice([4, 5]))
    idx = rng.choice(len(all_t8), size=sz, replace=False)
    K = build_excised(8, 4, [(all_t8[i], 1) for i in idx])
    if min(K.shape) < 19 or K.shape[0] > 45: continue
    sig = (K.shape, int(K.sum()))
    if sig in seen8: continue
    seen8.add(sig)
    out = exact_lp_cert(K, cap=6000)
    if out and out[0] > best8:
        best8 = out[0]
        er = exact_rank(K.tolist())
        print(f"  *** d=8 LP > 18!! rand t={sz}: {K.shape} R_real={er} rects={out[3]} EXACT LP={out[0]:.5f} => R_bool>={out[1]} ***", flush=True)
        np.save(f"./higher_d/results/d8_lp_gt18_rand_lb{out[1]}.npy", K)

# 3. Try to beat LP=20.29 at d=9 (Delta(9,4)) with more AG(2,3) 5,6-line subsets!
print("\n=== 3. HUNTING EXACT LP > 21.0 AT d=9 (Delta(9,4) + AG(2,3)) ===", flush=True)
ag23 = [frozenset(x) for x in [
    {0,1,2}, {3,4,5}, {6,7,8},
    {0,3,6}, {1,4,7}, {2,5,8},
    {0,4,8}, {1,5,6}, {2,3,7},
    {0,5,7}, {1,3,8}, {2,4,6},
]]
best9 = 20.29
seen9 = set()
for t in [5, 6]:
    all_c = list(combinations(ag23, t))
    idxs = rng.choice(len(all_c), size=min(120, len(all_c)), replace=False)
    for ii in idxs:
        sub = all_c[ii]
        K = build_excised(9, 4, [(H, 1) for H in sub])
        if min(K.shape) < 22 or K.shape[0] > 60: continue
        sig = (K.shape, int(K.sum()))
        if sig in seen9: continue
        seen9.add(sig)
        out = exact_lp_cert(K, cap=12000)
        if out and out[0] > best9:
            best9 = out[0]
            er = exact_rank(K.tolist())
            print(f"  *** d=9 NEW LP!! AG23 t={t} cuts={[sorted(h) for h in sub]}: {K.shape} R_real={er} rects={out[3]} EXACT LP={out[0]:.5f} => R_bool>={out[1]} ***", flush=True)
            np.save(f"./higher_d/results/d9_ag23_t{t}_lp{int(out[0])}_lb{out[1]}.npy", K)
