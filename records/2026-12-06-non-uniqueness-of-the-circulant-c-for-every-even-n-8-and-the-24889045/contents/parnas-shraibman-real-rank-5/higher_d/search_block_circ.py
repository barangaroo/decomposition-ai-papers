import numpy as np
from fractions import Fraction
import random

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

# ============================================================
# TEST 1: m = 2 block circulants: X in {-1,0,1}^{k x k}, X_ii=1, X_ij*X_ji <= 0
# Objective: minimize rank(X) + rank(|X|). Beat 2d-2 iff <= k!
# Use simulated annealing / tabu / coordinate descent on smooth rank proxy + exact rank!
# ============================================================
PAIRS_M2 = [(0,0), (1,0), (0,1), (-1,0), (0,-1), (1,-1), (-1,1)]

def eval_m2(X):
    # Returns (exact_rank_sum, smooth_score)
    s1 = np.linalg.svd(X, compute_uv=False)
    s2 = np.linalg.svd(np.abs(X), compute_uv=False)
    r1 = int(np.sum(s1 > 1e-7))
    r2 = int(np.sum(s2 > 1e-7))
    # Smooth tie-breaker: sum of small singular values (push smallest nonzero sv to 0)
    # Specifically, sum of log(sv + 1e-3) or sum of smallest singular values
    sc = (r1 + r2) * 100.0 + float(np.sum(np.minimum(s1, 1.0)**0.5) + np.sum(np.minimum(s2, 1.0)**0.5))
    return r1 + r2, sc

def search_m2(k, restarts=80, steps=400):
    best_r = 2 * k
    best_X = None
    rng = np.random.default_rng(123 + k)
    pairs_idx = [(i, j) for i in range(k) for j in range(i+1, k)]
    for rep in range(restarts):
        X = np.eye(k, dtype=np.float64)
        for i, j in pairs_idx:
            a, b = PAIRS_M2[rng.integers(len(PAIRS_M2))]
            X[i, j] = a; X[j, i] = b
        cur_r, cur_sc = eval_m2(X)
        # Coordinate descent + occasional random kicks
        for step in range(steps):
            improved = False
            rng.shuffle(pairs_idx)
            for i, j in pairs_idx:
                old_a, old_b = X[i, j], X[j, i]
                best_pair = (old_a, old_b)
                best_local_sc = cur_sc
                best_local_r = cur_r
                for a, b in PAIRS_M2:
                    if a == old_a and b == old_b:
                        continue
                    X[i, j] = a; X[j, i] = b
                    r, sc = eval_m2(X)
                    if sc < best_local_sc - 1e-9:
                        best_local_sc = sc
                        best_local_r = r
                        best_pair = (a, b)
                X[i, j], X[j, i] = best_pair
                if best_pair != (old_a, old_b):
                    cur_sc = best_local_sc
                    cur_r = best_local_r
                    improved = True
                    if cur_r < best_r:
                        best_r = cur_r
                        best_X = X.copy()
            if not improved:
                break
        if best_r <= k:
            break
    # Verify exact rank of M
    Xi = np.round(best_X).astype(int)
    A = (Xi == 1).astype(int)
    B = (Xi == -1).astype(int)
    M = np.block([[A, B], [B, A]])
    assert np.all(np.diag(M) == 1)
    assert not np.any((M & M.T) - np.eye(2*k, dtype=int) > 0)
    er = exact_rank(M.tolist())
    mark = " *** BEATS 2d-2! ***" if 2*k > 2*er - 2 else (" (TIES 2d-2)" if 2*k == 2*er - 2 else "")
    print(f"m=2, k={k} (N={2*k:2d}): best_rank={er:2d}, 2d-2={2*er-2:2d}, i={2*k:2d}{mark}")
    if 2*k > 2*er - 2:
        print("  WITNESS X:\n", Xi)

for k in [5, 6, 7, 8, 9]:
    search_m2(k, restarts=50, steps=20)

# ============================================================
# TEST 2: m = 3 block circulants: k x k blocks of 3 x 3 circulants (N = 3k)
# Diag blocks: S_aa in {{0}, {0,1}, {0,2}} -> 3 choices
# Off-diag (a<b): S_ab, S_ba subset Z_3 with S_ab cap (-S_ba) = empty.
# For each d in Z_3, pair (d in S_ab, -d in S_ba) has 3 choices: (0,0), (1,0), (0,1).
# Total 3^3 = 27 choices per off-diag pair (a, b)!
# Rank = rank(Mhat(0)) + 2 * rank(Mhat(1))!
# ============================================================
W3 = np.exp(2j * np.pi / 3)
DIAG_M3 = [
    (1.0, 1.0 + 0j),         # {0}
    (2.0, 1.0 + W3),         # {0, 1}
    (2.0, 1.0 + W3**2),      # {0, 2}
]
# Precompute 27 off-diagonal choices: (m0_ab, m0_ba, m1_ab, m1_ba, S_ab, S_ba)
OFF_M3 = []
for c0 in [(0,0),(1,0),(0,1)]:       # d=0, -d=0
    for c1 in [(0,0),(1,0),(0,1)]:   # d=1 in ab, d=2 in ba
        for c2 in [(0,0),(1,0),(0,1)]: # d=2 in ab, d=1 in ba
            Sab = ([0] if c0[0] else []) + ([1] if c1[0] else []) + ([2] if c2[0] else [])
            Sba = ([0] if c0[1] else []) + ([2] if c1[1] else []) + ([1] if c2[1] else [])
            m0_ab = float(len(Sab))
            m0_ba = float(len(Sba))
            m1_ab = sum(W3**s for s in Sab)
            m1_ba = sum(W3**s for s in Sba)
            OFF_M3.append((m0_ab, m0_ba, m1_ab, m1_ba, Sab, Sba))

def eval_m3(M0, M1):
    s0 = np.linalg.svd(M0, compute_uv=False)
    s1 = np.linalg.svd(M1, compute_uv=False)
    r0 = int(np.sum(s0 > 1e-7))
    r1 = int(np.sum(s1 > 1e-7))
    tot_r = r0 + 2 * r1
    sc = tot_r * 100.0 + float(np.sum(np.minimum(s0, 1.0)**0.5) + 2.0 * np.sum(np.minimum(s1, 1.0)**0.5))
    return tot_r, sc

def search_m3(k, restarts=80):
    best_r = 3 * k
    best_cfg = None
    rng = np.random.default_rng(777 + k)
    pairs_idx = [(i, j) for i in range(k) for j in range(i+1, k)]
    for rep in range(restarts):
        diag_c = [int(rng.integers(3)) for _ in range(k)]
        off_c = {(i, j): int(rng.integers(27)) for i, j in pairs_idx}
        M0 = np.zeros((k, k), dtype=np.float64)
        M1 = np.zeros((k, k), dtype=np.complex128)
        for i in range(k):
            M0[i, i], M1[i, i] = DIAG_M3[diag_c[i]]
        for i, j in pairs_idx:
            a0, b0, a1, b1, _, _ = OFF_M3[off_c[(i, j)]]
            M0[i, j], M0[j, i] = a0, b0
            M1[i, j], M1[j, i] = a1, b1
        cur_r, cur_sc = eval_m3(M0, M1)
        for step in range(25):
            improved = False
            for i in range(k):
                old = diag_c[i]
                best_v = old
                for v in range(3):
                    if v == old: continue
                    M0[i, i], M1[i, i] = DIAG_M3[v]
                    r, sc = eval_m3(M0, M1)
                    if sc < cur_sc - 1e-9:
                        cur_sc, cur_r, best_v = sc, r, v
                        improved = True
                diag_c[i] = best_v
                M0[i, i], M1[i, i] = DIAG_M3[best_v]
            rng.shuffle(pairs_idx)
            for i, j in pairs_idx:
                old = off_c[(i, j)]
                best_v = old
                for v in range(27):
                    if v == old: continue
                    a0, b0, a1, b1, _, _ = OFF_M3[v]
                    M0[i, j], M0[j, i] = a0, b0
                    M1[i, j], M1[j, i] = a1, b1
                    r, sc = eval_m3(M0, M1)
                    if sc < cur_sc - 1e-9:
                        cur_sc, cur_r, best_v = sc, r, v
                        improved = True
                off_c[(i, j)] = best_v
                a0, b0, a1, b1, _, _ = OFF_M3[best_v]
                M0[i, j], M0[j, i] = a0, b0
                M1[i, j], M1[j, i] = a1, b1
            if cur_r < best_r:
                best_r = cur_r
                best_cfg = (list(diag_c), dict(off_c))
            if not improved:
                break
        if 3 * k > 2 * best_r - 2:
            break
    # Build exact M and verify
    diag_c, off_c = best_cfg
    N = 3 * k
    M = np.zeros((N, N), dtype=int)
    diag_sets = [[0], [0, 1], [0, 2]]
    for a in range(k):
        for s in diag_sets[diag_c[a]]:
            for x in range(3):
                M[3*a + x, 3*a + (x + s) % 3] = 1
    for (a, b), v in off_c.items():
        _, _, _, _, Sab, Sba = OFF_M3[v]
        for s in Sab:
            for x in range(3):
                M[3*a + x, 3*b + (x + s) % 3] = 1
        for s in Sba:
            for x in range(3):
                M[3*b + x, 3*a + (x + s) % 3] = 1
    assert np.all(np.diag(M) == 1)
    assert not np.any((M & M.T) - np.eye(N, dtype=int) > 0)
    er = exact_rank(M.tolist())
    mark = " *** BEATS 2d-2! ***" if N > 2*er - 2 else (" (TIES 2d-2)" if N == 2*er - 2 else "")
    print(f"m=3, k={k} (N={N:2d}): best_rank={er:2d}, 2d-2={2*er-2:2d}, i={N:2d}{mark}")
    if N > 2*er - 2:
        print("  WITNESS diag:", diag_c, "off:", off_c)

print("\n=== TEST 2: m=3 BLOCK CIRCULANTS ===")
for k in [4, 5, 6]:
    search_m3(k, restarts=80)
