import numpy as np
from fractions import Fraction
import time, multiprocessing as mp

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

# Objective: given N, target_d, minimize sum of (N - target_d) smallest singular values!
# Wait: rank(M) <= target_d iff the (target_d+1)-th singular value is 0, i.e., sum_{i=target_d}^{N-1} sigma_i^2 == 0!
# EVEN BETTER: sum_{i=target_d}^{N-1} sigma_i^2 is a SUPER SMOOTH, FAST-TO-COMPUTE tail energy!
# And we can compute singular values of M via eigvalsh(M.T @ M) which is 3x faster than SVD!

CHOICES = [(0, 0), (1, 0), (0, 1)]

def tail_energy(M, target_d):
    # M is N x N float64
    # eigvalsh returns eigenvalues in ascending order
    eigs = np.linalg.eigvalsh(M.T @ M)
    # Clamp tiny negatives
    tail = np.maximum(eigs[:M.shape[0] - target_d], 0.0)
    # Use sum of sqrt(tail) (nuclear tail norm) + 0.5*sum(tail) for sharp zero attraction
    return float(np.sum(np.sqrt(tail)) + 0.2 * np.sum(tail)), int(np.sum(eigs > 1e-9))

def worker(args):
    N, target_d, seed, restarts, max_sweeps = args
    rng = np.random.default_rng(seed)
    pairs = [(i, j) for i in range(N) for j in range(i+1, N)]
    best_r = N
    best_E = 1e9
    best_M = None
    for rep in range(restarts):
        M = np.eye(N, dtype=np.float64)
        # Random init with varying sparsity p0 in [0.1, 0.7]
        p0 = rng.uniform(0.15, 0.65)
        for i, j in pairs:
            u = rng.random()
            if u < p0:
                pass
            elif u < p0 + (1 - p0) / 2:
                M[i, j] = 1.0
            else:
                M[j, i] = 1.0
        cur_E, cur_r = tail_energy(M, target_d)
        if cur_r < best_r or (cur_r == best_r and cur_E < best_E):
            best_r, best_E, best_M = cur_r, cur_E, M.copy()
        if best_r <= target_d:
            return best_r, best_E, best_M
        
        # Coordinate descent + simulated annealing kicks
        no_imp = 0
        for sweep in range(max_sweeps):
            improved = False
            rng.shuffle(pairs)
            for i, j in pairs:
                old = (int(M[i, j]), int(M[j, i]))
                best_c = old
                best_loc_E = cur_E
                best_loc_r = cur_r
                for a, b in CHOICES:
                    if (a, b) == old: continue
                    M[i, j] = a; M[j, i] = b
                    E, r = tail_energy(M, target_d)
                    if E < best_loc_E - 1e-11:
                        best_loc_E = E
                        best_loc_r = r
                        best_c = (a, b)
                M[i, j], M[j, i] = best_c
                if best_c != old:
                    cur_E, cur_r = best_loc_E, best_loc_r
                    improved = True
                    if cur_r < best_r or (cur_r == best_r and cur_E < best_E):
                        best_r, best_E, best_M = cur_r, cur_E, M.copy()
                    if cur_r <= target_d:
                        return best_r, best_E, best_M
            if not improved:
                no_imp += 1
                if no_imp >= 2:
                    break
                # Small random kick: flip 3-5 random pairs
                for _ in range(rng.integers(3, 6)):
                    i, j = pairs[rng.integers(len(pairs))]
                    a, b = CHOICES[rng.integers(3)]
                    M[i, j] = a; M[j, i] = b
                cur_E, cur_r = tail_energy(M, target_d)
    return best_r, best_E, best_M

if __name__ == "__main__":
    targets = [
        (13, 7, 12, 30),  # d=7, N=13 > 12
        (14, 7, 12, 30),  # d=7, N=14 > 12
        (11, 6, 12, 40),  # d=6, N=11 > 10
        (12, 6, 12, 40),  # d=6, N=12 > 10
    ]
    with mp.Pool(12) as pool:
        for N, target_d, n_workers, reps_per in targets:
            t0 = time.time()
            jobs = [(N, target_d, 1000*N + 37*w, reps_per, 30) for w in range(n_workers)]
            res = pool.map(worker, jobs)
            best = min(res, key=lambda x: (x[0], x[1]))
            best_r, best_E, best_M = best
            Mi = np.round(best_M).astype(int)
            er = exact_rank(Mi.tolist())
            assert np.all(np.diag(Mi) == 1)
            assert not np.any((Mi & Mi.T) - np.eye(N, dtype=int) > 0)
            dt = time.time() - t0
            mark = " *** BEATS 2d-2! ***" if N > 2*er - 2 else ""
            print(f"N={N:2d}, target_d={target_d}: best_exact_rank={er:2d}, tail_E={best_E:.5f} ({dt:.1f}s){mark}", flush=True)
            if N > 2*er - 2:
                np.save(f"./higher_d/results/witness_d{er}_n{N}.npy", Mi)
                print(Mi, flush=True)
