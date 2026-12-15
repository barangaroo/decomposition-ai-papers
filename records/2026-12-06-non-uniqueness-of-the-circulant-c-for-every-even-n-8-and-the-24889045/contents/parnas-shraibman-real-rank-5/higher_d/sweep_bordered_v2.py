import numpy as np
from fractions import Fraction
import time, multiprocessing as mp
import sys
sys.path.insert(0, "./higher_d")
from search_bordered_circ import exact_rank, build_zm_choices, search_bordered_worker, reconstruct_bordered

if __name__ == "__main__":
    # Inspect the d=7, N=13 witness first!
    M13 = np.load("./higher_d/results/bordered_m4_k3_f1_d7_n13.npy")
    print("=== INSPECTING d=7, N=13 WITNESS (m=4, k=3, f=1) ===")
    print("shape:", M13.shape, "exact_rank:", exact_rank(M13.tolist()), "ones:", M13.sum())
    assert np.all(np.diag(M13) == 1)
    assert not np.any((M13 & M13.T) - np.eye(13, dtype=int) > 0)
    print("row sums:", M13.sum(axis=1).tolist())
    print("col sums:", M13.sum(axis=0).tolist())
    print(M13)
    # Check its Fourier block ranks!
    F4 = np.fft.fft(np.eye(4)) / 2.0
    # Block transform on first 12 indices
    P = np.zeros((13, 13), dtype=complex)
    for b in range(3):
        P[4*b:4*b+4, 4*b:4*b+4] = F4
    P[12, 12] = 1.0
    MH = P @ M13 @ P.conj().T
    for xi in range(4):
        idx = [4*b + xi for b in range(3)] + ([12] if xi == 0 else [])
        sub = MH[np.ix_(idx, idx)]
        print(f"  freq xi={xi} ({sub.shape}): rank={np.linalg.matrix_rank(sub, tol=1e-7)}")

    configs = [
        # Attack d=6 (need N >= 11, rank <= 6!)
        (4, 2, 3, 6, 80),   # N=11, target d=6
        (5, 2, 1, 6, 80),   # N=11, target d=6
        (3, 3, 2, 6, 120),  # N=11, target d=6
        (2, 5, 1, 6, 80),   # N=11, target d=6
        (2, 4, 3, 6, 80),   # N=11, target d=6
        (4, 2, 4, 6, 60),   # N=12, target d=6
        (6, 2, 0, 6, 40),   # N=12, target d=6
        # Attack d=7 (need N >= 14, rank <= 7!)
        (4, 3, 2, 7, 80),   # N=14, target d=7!
        (4, 3, 3, 7, 60),   # N=15, target d=7!
        (6, 2, 1, 7, 40),   # N=13, target d=7!
        (6, 2, 2, 7, 40),   # N=14, target d=7!
        (5, 2, 3, 7, 60),   # N=13, target d=7!
        (5, 2, 4, 7, 60),   # N=14, target d=7!
        # Attack d=8 (need N >= 16, rank <= 8!)
        (4, 4, 0, 8, 80),   # N=16, target d=8!
        (4, 4, 1, 8, 80),   # N=17, target d=8!
        (4, 3, 4, 8, 60),   # N=16, target d=8!
        (3, 5, 1, 8, 80),   # N=16, target d=8!
        (3, 5, 2, 8, 80),   # N=17, target d=8!
        (5, 3, 1, 8, 50),   # N=16, target d=8!
        # Attack d=9 (need N >= 19, rank <= 9!)
        (4, 4, 3, 9, 40),   # N=19, target d=9!
        (4, 5, 0, 9, 40),   # N=20, target d=9!
    ]
    print("\n=== BORDERED BLOCK-CIRCULANT SWEEP V2 (14 CORES) ===", flush=True)
    with mp.Pool(14) as pool:
        for m, k, f, tr, reps in configs:
            N = k * m + f
            t0 = time.time()
            jobs = [(m, k, f, tr, 50000 + 1000*N + 37*m + 13*f + w, reps) for w in range(14)]
            res = pool.map(search_bordered_worker, jobs)
            best_r, best_st = min(res, key=lambda x: x[0])
            M = reconstruct_bordered(m, k, f, best_st)
            assert np.all(np.diag(M) == 1)
            assert not np.any((M & M.T) - np.eye(N, dtype=int) > 0)
            er = exact_rank(M.tolist())
            dt = time.time() - t0
            mark = " *** BEATS 2d-2! ***" if N > 2*er - 2 else (" (TIES 2d-2)" if N == 2*er - 2 else "")
            print(f"m={m}, k={k}, f={f} (N={N:2d}, target<={tr}): exact_rank={er:2d}, 2d-2={2*er-2:2d}, i={N:2d} ({dt:.1f}s){mark}", flush=True)
            if N > 2*er - 2:
                np.save(f"./higher_d/results/bordered_m{m}_k{k}_f{f}_d{er}_n{N}.npy", M)
