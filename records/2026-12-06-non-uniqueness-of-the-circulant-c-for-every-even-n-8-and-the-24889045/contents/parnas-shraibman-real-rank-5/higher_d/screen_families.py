import numpy as np
from fractions import Fraction
from itertools import combinations, product
import math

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

def quick_rank(M):
    return int(np.linalg.matrix_rank(M.astype(float)))

def check_diag_isolation(M):
    n = M.shape[0]
    if not np.all(np.diag(M) == 1):
        return False
    # no i != j with M[i,j] == 1 and M[j,i] == 1
    return not np.any((M & M.T) - np.eye(n, dtype=int) > 0)

def max_isolation_greedy_or_exact(M):
    # Quick exact check only for small M, else check diag
    if M.shape[0] == M.shape[1] and check_diag_isolation(M):
        return M.shape[0]
    return -1

print("=== 1. CIRCULANT MATRICES WITH FULL DIAGONAL ISOLATION (i(M)=n) ===")
# S subset Z_n with 0 in S, and for x != 0 not both x and -x in S.
# For n even, n/2 cannot be in S (since -n/2 = n/2). Wait: CAN n/2 be in S?
# If n/2 in S, then M[0, n/2] = 1 and M[n/2, 0] = 1 -> violates isolation!
# So for each pair {x, -x} (x != 0, x != n/2), we have 3 choices: neither, x, or -x!
def run_circulants():
    for n in range(4, 22):
        pairs = []
        for x in range(1, (n + 1) // 2):
            pairs.append((x, n - x))
        num_pairs = len(pairs)
        if 3**num_pairs > 200000:
            break
        # Precompute DFT basis
        omega = np.exp(-2j * np.pi * np.outer(np.arange(n), np.arange(n)) / n)
        best_d = n + 1
        best_S = None
        # Iterate over all choices (0: none, 1: x, 2: -x)
        # Use recursion or numpy vectorization
        # Better: fix first pair to 1 (by transpose symmetry) if nonempty, or just enumerate
        choices = [0, 1, 2]
        # Vectorize in chunks
        # Actually simple DFS over pairs tracking DFT vector!
        dft0 = np.ones(n, dtype=np.complex128)
        cols_x = [omega[:, x] for x, _ in pairs]
        cols_nx = [omega[:, nx] for _, nx in pairs]
        
        # Optimize with symmetry: first nonzero choice is always +x
        best_sets = []
        def dfs(idx, cur_dft, cur_S, broken_sym):
            nonlocal best_d, best_sets
            if idx == num_pairs:
                # rank = count of |dft| > 1e-7
                r = int(np.sum(np.abs(cur_dft) > 1e-7))
                if r < best_d:
                    best_d = r
                    best_sets = [list(cur_S)]
                elif r == best_d and len(best_sets) < 5:
                    best_sets.append(list(cur_S))
                return
            x, nx = pairs[idx]
            dfs(idx + 1, cur_dft, cur_S, broken_sym)
            cur_S.append(x)
            dfs(idx + 1, cur_dft + cols_x[idx], cur_S, True)
            cur_S.pop()
            if broken_sym:
                cur_S.append(nx)
                dfs(idx + 1, cur_dft + cols_nx[idx], cur_S, True)
                cur_S.pop()
    
        dfs(0, dft0, [0], False)
        # Verify exact rank of best_S
        S = best_sets[0]
        M = np.zeros((n, n), dtype=int)
        for i in range(n):
            for s in S:
                M[i, (i + s) % n] = 1
        er = exact_rank(M.tolist())
        gap = n - (2 * er - 2)
        mark = " *** BEATS 2d-2! ***" if gap > 0 else (" (TIES 2d-2)" if gap == 0 else "")
        print(f"n={n:2d}: min_rank={er:2d}, 2d-2={2*er-2:2d}, i(M)={n:2d}, S={S}{mark}")
    
run_circulants()

print("\n=== 2. ABELIAN GROUP CAYLEY MATRICES WITH i(M)=|G| ===")
def abelian_cayley_search(dims, max_states=150000):
    # G = Z_{d1} x Z_{d2} x ...
    elems = list(product(*[range(d) for d in dims]))
    N = len(elems)
    idx_map = {e: i for i, e in enumerate(elems)}
    def neg(e):
        return tuple((-x) % d for x, d in zip(e, dims))
    seen = set()
    pairs = []
    for e in elems:
        if all(x == 0 for x in e): continue
        ne = neg(e)
        if e == ne: continue # order 2 element cannot be in S
        if e in seen or ne in seen: continue
        seen.add(e); seen.add(ne)
        pairs.append((e, ne))
    if 3**len(pairs) > max_states:
        print(f"G={dims} (N={N}, pairs={len(pairs)}): too large for full enum ({3**len(pairs)})")
        return
    # Characters: chi_g(h) = exp(2pi i sum g_k h_k / d_k)
    chars = np.zeros((N, N), dtype=np.complex128)
    for i, g in enumerate(elems):
        for j, h in enumerate(elems):
            phase = sum(gk * hk / dk for gk, hk, dk in zip(g, h, dims))
            chars[i, j] = np.exp(2j * np.pi * phase)
    cols_x = [chars[:, idx_map[x]] for x, _ in pairs]
    cols_nx = [chars[:, idx_map[nx]] for _, nx in pairs]
    best_d = N + 1
    best_S = None
    def dfs(idx, cur_dft, cur_S, broken):
        nonlocal best_d, best_S
        if idx == len(pairs):
            r = int(np.sum(np.abs(cur_dft) > 1e-7))
            if r < best_d:
                best_d = r
                best_S = list(cur_S)
            return
        x, nx = pairs[idx]
        dfs(idx + 1, cur_dft, cur_S, broken)
        cur_S.append(x)
        dfs(idx + 1, cur_dft + cols_x[idx], cur_S, True)
        cur_S.pop()
        if broken:
            cur_S.append(nx)
            dfs(idx + 1, cur_dft + cols_nx[idx], cur_S, True)
            cur_S.pop()
    dfs(0, np.ones(N, dtype=np.complex128), [tuple([0]*len(dims))], False)
    # Build matrix and exact rank
    S_set = set(best_S)
    M = np.zeros((N, N), dtype=int)
    for i, g in enumerate(elems):
        for j, h in enumerate(elems):
            diff = tuple((hk - gk) % dk for gk, hk, dk in zip(g, h, dims))
            if diff in S_set:
                M[i, j] = 1
    er = exact_rank(M.tolist())
    assert check_diag_isolation(M)
    gap = N - (2 * er - 2)
    mark = " *** BEATS 2d-2! ***" if gap > 0 else (" (TIES 2d-2)" if gap == 0 else "")
    print(f"G={dims} (N={N:2d}): min_rank={er:2d}, 2d-2={2*er-2:2d}, i={N:2d}{mark}")

for dims in [(2,4), (3,3), (2,6), (2,2,3), (3,4), (2,2,4), (4,4), (2,8), (3,5), (3,6), (2,9), (4,5), (2,2,5), (2,10), (3,7), (5,5), (4,6)]:
    abelian_cayley_search(dims)
