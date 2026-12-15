import numpy as np
from fractions import Fraction
from itertools import combinations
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

def maximal_rects(M, cap=12000):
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

def lp_lower_bound_and_cert(M, verify_exact=False):
    rects = maximal_rects(M, cap=12000)
    if rects is None: return -1.0, -1, None
    ones = [(i, j) for i in range(M.shape[0]) for j in range(M.shape[1]) if M[i, j] == 1]
    R = len(rects); E = len(ones)
    # Dual LP: maximize sum_e w_e s.t. A^T w <= 1, w >= 0
    # Equivalently primal: minimize sum_r x_r s.t. A x >= 1, x >= 0; dual marginals give w!
    A = lil_matrix((E, R), dtype=np.float64)
    for r_idx, (rm, cm) in enumerate(rects):
        for e_idx, (i, j) in enumerate(ones):
            if ((rm >> i) & 1) and ((cm >> j) & 1): A[e_idx, r_idx] = 1.0
    # Solve dual directly: min -1^T w s.t. A^T w <= 1, w >= 0
    res = linprog(c=-np.ones(E), A_ub=A.T.tocsc(), b_ub=np.ones(R), bounds=(0, None), method="highs")
    if not res.success: return -1.0, R, None
    val = float(-res.fun)
    if not verify_exact:
        return val, R, res.x
    # Convert res.x to exact non-negative integer weights W_e with denominator D = max_rect(sum W_e)!
    # Scale by Q = 1000000 and floor, then compute EXACT integer max rectangle sum M_max!
    Q = 1000000
    W = [max(0, int(math.floor(x * Q))) for x in res.x]
    # Exact check across ALL maximal rectangles!
    max_rect_sum = 0
    for rm, cm in rects:
        s = 0
        for e_idx, (i, j) in enumerate(ones):
            if ((rm >> i) & 1) and ((cm >> j) & 1): s += W[e_idx]
        if s > max_rect_sum: max_rect_sum = s
    tot_W = sum(W)
    exact_lb_frac = Fraction(tot_W, max_rect_sum)
    exact_int_lb = (tot_W + max_rect_sum - 1) // max_rect_sum
    return float(exact_lb_frac), R, (exact_int_lb, exact_lb_frac, W, max_rect_sum, ones)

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

# 1. Exact rational LP certificate on our d=8 record matrix from task-142!
M8_0 = np.load("./higher_d/results/d8_excised_0_alb16_lb18.npy")
val, R, cert = lp_lower_bound_and_cert(M8_0, verify_exact=True)
print(f"=== EXISTING d=8 WITNESS {M8_0.shape} (R_real={exact_rank(M8_0.tolist())}): rects={R}, EXACT rational LP LB = {cert[1]} ({val:.4f}) => R_bool >= {cert[0]} ===", flush=True)

# 2. Systematic LP sweep on Delta(8, 4) with 3..8 triple cuts + mixed quad cuts!
rng = np.random.default_rng(20261206)
all_tris8 = [frozenset(t) for t in combinations(range(8), 3)]
all_quads8 = [frozenset(q) for q in combinations(range(8), 4)]
# Also include Fano lines on {0..6} + triples touching 7!
fano7 = [frozenset(x) for x in [{0,1,2},{0,3,4},{0,5,6},{1,3,5},{1,4,6},{2,3,6},{2,4,5}]]

print("\n=== SWEEPING EXCISED DELTA(8, 4) BY EXACT LP LOWER BOUND (d=8) ===", flush=True)
best_d8 = (val, M8_0, "existing")
seen8 = set()

# Structured + random search for d=8
test8 = []
# Fano subsets of size 3,4,5,6,7 + triples with 7
for sz in [3, 4, 5, 6, 7]:
    for c in combinations(fano7, sz):
        test8.append([(H, 1) for H in c])
# Random 4,5,6,7,8 triple cuts
for sz in [4, 5, 6, 7, 8]:
    for _ in range(150):
        idx = rng.choice(len(all_tris8), size=sz, replace=False)
        test8.append([(all_tris8[i], 1) for i in idx])
# Mixed: 3..5 triples + 1..2 quads (low=1 or low=2)
for _ in range(200):
    nt = int(rng.integers(3, 6))
    nq = int(rng.integers(1, 3))
    ti = rng.choice(len(all_tris8), size=nt, replace=False)
    qi = rng.choice(len(all_quads8), size=nq, replace=False)
    cuts = [(all_tris8[i], 1) for i in ti] + [(all_quads8[i], int(rng.integers(1, 3))) for i in qi]
    test8.append(cuts)

for ci, cuts in enumerate(test8):
    K = build_excised(8, 4, cuts)
    if min(K.shape) < 18 or K.shape[0] * K.shape[1] > 1800: continue
    sig = (K.shape, int(K.sum()))
    if sig in seen8: continue
    seen8.add(sig)
    rects = maximal_rects(K, cap=4500)
    if rects is None: continue
    max_a = max(bin(rm).count("1") * bin(cm).count("1") for rm, cm in rects)
    alb = (int(K.sum()) + max_a - 1) // max_a
    if alb < 15: continue
    v, R, _ = lp_lower_bound_and_cert(K, verify_exact=False)
    if v > best_d8[0] - 0.01:
        v_ex, R, cert = lp_lower_bound_and_cert(K, verify_exact=True)
        er = exact_rank(K.tolist())
        if er == 8 and v_ex > best_d8[0]:
            best_d8 = (v_ex, K, cuts)
            print(f"  *** NEW d=8 LP RECORD! t={len(cuts)} {K.shape} R_real={er} ones={K.sum()} max_r={max_a} rects={R} -> EXACT LP={v_ex:.4f} (R_bool >= {cert[0]}) ***", flush=True)
            np.save(f"./higher_d/results/d8_lp_record_lb{cert[0]}.npy", K)

# 3. Also sweep Delta(7, 3) with mixed 3-subset + 2-subset cuts + 5..7 triples by exact LP!
print("\n=== SWEEPING EXCISED DELTA(7, 3) BY EXACT LP LOWER BOUND (d=7) ===", flush=True)
all_tris7 = [frozenset(t) for t in combinations(range(7), 3)]
all_pairs7 = [frozenset(p) for p in combinations(range(7), 2)]
best_d7 = 14.0
seen7 = set()
test7 = []
for sz in [3, 4, 5, 6]:
    for _ in range(250):
        idx = rng.choice(len(all_tris7), size=sz, replace=False)
        test7.append([(all_tris7[i], 1) for i in idx])
for _ in range(300):
    nt = int(rng.integers(2, 5)); np_ = int(rng.integers(1, 3))
    ti = rng.choice(len(all_tris7), size=nt, replace=False)
    pi = rng.choice(len(all_pairs7), size=np_, replace=False)
    cuts = [(all_tris7[i], 1) for i in ti] + [(all_pairs7[i], int(rng.integers(0, 2))) for i in pi]
    test7.append(cuts)

for cuts in test7:
    K = build_excised(7, 3, cuts)
    if min(K.shape) < 16: continue
    sig = (K.shape, int(K.sum()))
    if sig in seen7: continue
    seen7.add(sig)
    v, R, _ = lp_lower_bound_and_cert(K, verify_exact=False)
    if v > best_d7:
        v_ex, R, cert = lp_lower_bound_and_cert(K, verify_exact=True)
        er = exact_rank(K.tolist())
        if er == 7 and v_ex > best_d7:
            best_d7 = v_ex
            print(f"  *** NEW d=7 LP RECORD! t={len(cuts)} {K.shape} R_real={er} ones={K.sum()} rects={R} -> EXACT LP={v_ex:.4f} (R_bool >= {cert[0]}) ***", flush=True)
            np.save(f"./higher_d/results/d7_lp_record_lb{cert[0]}.npy", K)

# 4. Also sweep Delta(9, 4) with 5..9 triple cuts by exact LP (d=9)!
print("\n=== SWEEPING EXCISED DELTA(9, 4) BY EXACT LP LOWER BOUND (d=9) ===", flush=True)
all_tris9 = [frozenset(t) for t in combinations(range(9), 3)]
best_d9 = 19.0
seen9 = set()
for sz in [6, 7, 8, 9, 10]:
    for _ in range(150):
        idx = rng.choice(len(all_tris9), size=sz, replace=False)
        cuts = [(all_tris9[i], 1) for i in idx]
        K = build_excised(9, 4, cuts)
        if min(K.shape) < 22 or K.shape[0] > 65: continue
        sig = (K.shape, int(K.sum()))
        if sig in seen9: continue
        seen9.add(sig)
        rects = maximal_rects(K, cap=6000)
        if rects is None: continue
        max_a = max(bin(rm).count("1") * bin(cm).count("1") for rm, cm in rects)
        alb = (int(K.sum()) + max_a - 1) // max_a
        if alb < 18: continue
        v, R, _ = lp_lower_bound_and_cert(K, verify_exact=False)
        if v > best_d9:
            v_ex, R, cert = lp_lower_bound_and_cert(K, verify_exact=True)
            er = exact_rank(K.tolist())
            if er == 9 and v_ex > best_d9:
                best_d9 = v_ex
                print(f"  *** NEW d=9 LP RECORD! t={len(cuts)} {K.shape} R_real={er} ones={K.sum()} max_r={max_a} rects={R} -> EXACT LP={v_ex:.4f} (R_bool >= {cert[0]}) ***", flush=True)
                np.save(f"./higher_d/results/d9_lp_record_lb{cert[0]}.npy", K)
