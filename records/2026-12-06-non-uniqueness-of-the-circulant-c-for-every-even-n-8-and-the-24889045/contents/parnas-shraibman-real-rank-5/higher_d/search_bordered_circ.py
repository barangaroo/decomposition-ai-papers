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

# First inspect the d=8, N=15 witness we already found!
W3 = np.exp(2j * np.pi / 3)
OFF_M3 = []
for c0 in [(0,0),(1,0),(0,1)]:
    for c1 in [(0,0),(1,0),(0,1)]:
        for c2 in [(0,0),(1,0),(0,1)]:
            Sab = ([0] if c0[0] else []) + ([1] if c1[0] else []) + ([2] if c2[0] else [])
            Sba = ([0] if c0[1] else []) + ([2] if c1[1] else []) + ([1] if c2[1] else [])
            m0_ab = float(len(Sab)); m0_ba = float(len(Sba))
            m1_ab = sum(W3**s for s in Sab); m1_ba = sum(W3**s for s in Sba)
            OFF_M3.append((m0_ab, m0_ba, m1_ab, m1_ba, Sab, Sba))

diag_w = [0, 0, 0, 2, 2]
off_w = {(2, 4): 15, (2, 3): 23, (0, 3): 5, (1, 3): 25, (0, 2): 7, (0, 1): 1, (3, 4): 5, (1, 2): 5, (1, 4): 2, (0, 4): 25}
diag_sets = [[0], [0, 1], [0, 2]]
M15 = np.zeros((15, 15), dtype=int)
M0 = np.zeros((5, 5), dtype=float)
M1 = np.zeros((5, 5), dtype=complex)
for a in range(5):
    for s in diag_sets[diag_w[a]]:
        for x in range(3): M15[3*a + x, 3*a + (x + s) % 3] = 1
    M0[a, a] = len(diag_sets[diag_w[a]])
    M1[a, a] = sum(W3**s for s in diag_sets[diag_w[a]])
for (a, b), v in off_w.items():
    a0, b0, a1, b1, Sab, Sba = OFF_M3[v]
    M0[a, b], M0[b, a] = a0, b0
    M1[a, b], M1[b, a] = a1, b1
    for s in Sab:
        for x in range(3): M15[3*a + x, 3*b + (x + s) % 3] = 1
    for s in Sba:
        for x in range(3): M15[3*b + x, 3*a + (x + s) % 3] = 1

print("=== INSPECTING d=8, N=15 WITNESS ===")
print("Exact rank(M15):", exact_rank(M15.tolist()))
print("M0 (5x5, rank=%d):\n" % np.linalg.matrix_rank(M0), M0.astype(int))
print("rank(M1):", np.linalg.matrix_rank(M1))
print("M15 ones:", M15.sum(), "row sums:", M15.sum(axis=1).tolist(), "col sums:", M15.sum(axis=0).tolist())

# Bordered Z_m block-circulant search:
# k orbits of size m + f fixed vertices -> N = k*m + f!
# Fixed-to-fixed: F (f x f) with F_ii=1, F_ij*F_ji=0.
# Fixed-to-orbit (u in [f], a in [k]): either all-0 or all-1 in row u / block a, and all-0 or all-1 in col u / block a, NOT BOTH 1!
# Wait: entry (u, (a, x)) is constant c_{u, a} in {0, 1}, and ((a, x), u) is constant d_{a, u} in {0, 1}, with c_{u,a} * d_{a,u} == 0!
# In Fourier basis:
#   xi = 0: (k+f) x (k+f) matrix [[M0, sqrt(m)*D], [sqrt(m)*C, F]] -> rank same as [[M0, m*D], [C, F]] (or [[M0, D], [m*C, F]])!
#   xi = 1..m-1: k x k matrix M_xi (completely independent of fixed vertices!)
# Total rank = rank(M0_ext) + sum_{xi=1}^{m-1} rank(M_xi)!

def build_zm_choices(m):
    # Diagonal choices: S subset Z_m with 0 in S and S cap (-S) = {0}
    Wm = np.exp(2j * np.pi / m)
    pairs = []
    for x in range(1, (m + 1) // 2):
        pairs.append((x, m - x))
    # All diag sets: for each pair (x, m-x), 3 choices: none, x, m-x
    diags = []
    def gen_d(idx, cur):
        if idx == len(pairs):
            vals = [sum(Wm**(xi * s) for s in cur) for xi in range(m)]
            diags.append((list(cur), vals))
            return
        x, nx = pairs[idx]
        gen_d(idx + 1, cur)
        gen_d(idx + 1, cur + [x])
        gen_d(idx + 1, cur + [nx])
    gen_d(0, [0])
    # Off-diagonal choices: for each d in 0..m-1, pair (d in Sab, (-d)%m in Sba) has 3 choices: (0,0),(1,0),(0,1)
    offs = []
    def gen_o(d, Sab, Sba):
        if d == m:
            v_ab = [sum(Wm**(xi * s) for s in Sab) for xi in range(m)]
            v_ba = [sum(Wm**(xi * s) for s in Sba) for xi in range(m)]
            offs.append((list(Sab), list(Sba), v_ab, v_ba))
            return
        nd = (-d) % m
        gen_o(d + 1, Sab, Sba)
        gen_o(d + 1, Sab + [d], Sba)
        gen_o(d + 1, Sab, Sba + [nd])
    gen_o(0, [], [])
    return diags, offs

def search_bordered_worker(args):
    m, k, f, target_r, seed, restarts = args
    diags, offs = build_zm_choices(m)
    rng = np.random.default_rng(seed)
    # Unique frequencies to evaluate: 0, 1, ..., m//2 with weights (1 for 0, 1 for m/2 if even, 2 for others)
    freqs = [0]
    weights = [1]
    for xi in range(1, m // 2 + 1):
        freqs.append(xi)
        weights.append(1 if (m % 2 == 0 and xi == m // 2) else 2)
    
    n_off = len(offs)
    n_diag = len(diags)
    pairs_k = [(a, b) for a in range(k) for b in range(a + 1, k)]
    pairs_f = [(u, v) for u in range(f) for v in range(u + 1, f)]
    pairs_kf = [(u, a) for u in range(f) for a in range(k)]
    F_CHOICES = [(0, 0), (1, 0), (0, 1)]
    sqrt_m = np.sqrt(float(m))

    def eval_mats(M0_ext, M_hi):
        tot_r = 0
        sc = 0.0
        s0 = np.linalg.svd(M0_ext, compute_uv=False)
        r0 = int(np.sum(s0 > 1e-7))
        tot_r += r0
        sc += float(np.sum(np.minimum(s0, 1.0)**0.5))
        for idx in range(1, len(freqs)):
            w = weights[idx]
            si = np.linalg.svd(M_hi[idx], compute_uv=False)
            ri = int(np.sum(si > 1e-7))
            tot_r += w * ri
            sc += w * float(np.sum(np.minimum(si, 1.0)**0.5))
        return tot_r, tot_r * 100.0 + sc

    best_r = k * m + f
    best_state = None

    for rep in range(restarts):
        diag_c = [int(rng.integers(n_diag)) for _ in range(k)]
        off_c = {(a, b): int(rng.integers(n_off)) for a, b in pairs_k}
        ff_c = {(u, v): int(rng.integers(3)) for u, v in pairs_f}
        kf_c = {(u, a): int(rng.integers(3)) for u, a in pairs_kf}

        M0_ext = np.zeros((k + f, k + f), dtype=np.float64)
        M_hi = {idx: np.zeros((k, k), dtype=np.complex128) for idx in range(1, len(freqs))}

        for a in range(k):
            vals = diags[diag_c[a]][1]
            M0_ext[a, a] = vals[0].real
            for idx in range(1, len(freqs)):
                M_hi[idx][a, a] = vals[freqs[idx]]
        for a, b in pairs_k:
            _, _, vab, vba = offs[off_c[(a, b)]]
            M0_ext[a, b] = vab[0].real; M0_ext[b, a] = vba[0].real
            for idx in range(1, len(freqs)):
                xi = freqs[idx]
                M_hi[idx][a, b] = vab[xi]; M_hi[idx][b, a] = vba[xi]
        for u in range(f):
            M0_ext[k + u, k + u] = 1.0
        for u, v in pairs_f:
            c1, c2 = F_CHOICES[ff_c[(u, v)]]
            M0_ext[k + u, k + v] = c1; M0_ext[k + v, k + u] = c2
        for u, a in pairs_kf:
            c1, c2 = F_CHOICES[kf_c[(u, a)]]
            M0_ext[k + u, a] = sqrt_m * c1; M0_ext[a, k + u] = sqrt_m * c2

        cur_r, cur_sc = eval_mats(M0_ext, M_hi)
        if cur_r < best_r:
            best_r = cur_r
            best_state = (list(diag_c), dict(off_c), dict(ff_c), dict(kf_c))
        if best_r <= target_r:
            break

        for sweep in range(20):
            improved = False
            # Update diag
            for a in range(k):
                old = diag_c[a]; bv = old
                for v in range(n_diag):
                    if v == old: continue
                    vals = diags[v][1]
                    M0_ext[a, a] = vals[0].real
                    for idx in range(1, len(freqs)): M_hi[idx][a, a] = vals[freqs[idx]]
                    r, sc = eval_mats(M0_ext, M_hi)
                    if sc < cur_sc - 1e-9:
                        cur_sc, cur_r, bv = sc, r, v; improved = True
                diag_c[a] = bv
                vals = diags[bv][1]
                M0_ext[a, a] = vals[0].real
                for idx in range(1, len(freqs)): M_hi[idx][a, a] = vals[freqs[idx]]

            # Update off (subsample if n_off > 27)
            rng.shuffle(pairs_k)
            for a, b in pairs_k:
                old = off_c[(a, b)]; bv = old
                cand_vs = range(n_off) if n_off <= 30 else rng.choice(n_off, size=27, replace=False)
                for v in cand_vs:
                    if v == old: continue
                    _, _, vab, vba = offs[v]
                    M0_ext[a, b] = vab[0].real; M0_ext[b, a] = vba[0].real
                    for idx in range(1, len(freqs)):
                        xi = freqs[idx]
                        M_hi[idx][a, b] = vab[xi]; M_hi[idx][b, a] = vba[xi]
                    r, sc = eval_mats(M0_ext, M_hi)
                    if sc < cur_sc - 1e-9:
                        cur_sc, cur_r, bv = sc, r, int(v); improved = True
                off_c[(a, b)] = bv
                _, _, vab, vba = offs[bv]
                M0_ext[a, b] = vab[0].real; M0_ext[b, a] = vba[0].real
                for idx in range(1, len(freqs)):
                    xi = freqs[idx]
                    M_hi[idx][a, b] = vab[xi]; M_hi[idx][b, a] = vba[xi]

            # Update fixed-orbit and fixed-fixed
            for u, a in pairs_kf:
                old = kf_c[(u, a)]; bv = old
                for v in range(3):
                    if v == old: continue
                    c1, c2 = F_CHOICES[v]
                    M0_ext[k + u, a] = sqrt_m * c1; M0_ext[a, k + u] = sqrt_m * c2
                    r, sc = eval_mats(M0_ext, M_hi)
                    if sc < cur_sc - 1e-9:
                        cur_sc, cur_r, bv = sc, r, v; improved = True
                kf_c[(u, a)] = bv
                c1, c2 = F_CHOICES[bv]
                M0_ext[k + u, a] = sqrt_m * c1; M0_ext[a, k + u] = sqrt_m * c2

            for u, v in pairs_f:
                old = ff_c[(u, v)]; bv = old
                for w in range(3):
                    if w == old: continue
                    c1, c2 = F_CHOICES[w]
                    M0_ext[k + u, k + v] = c1; M0_ext[k + v, k + u] = c2
                    r, sc = eval_mats(M0_ext, M_hi)
                    if sc < cur_sc - 1e-9:
                        cur_sc, cur_r, bv = sc, r, w; improved = True
                ff_c[(u, v)] = bv
                c1, c2 = F_CHOICES[bv]
                M0_ext[k + u, k + v] = c1; M0_ext[k + v, k + u] = c2

            if cur_r < best_r:
                best_r = cur_r
                best_state = (list(diag_c), dict(off_c), dict(ff_c), dict(kf_c))
            if best_r <= target_r or not improved:
                break
        if best_r <= target_r:
            break
    return best_r, best_state

def reconstruct_bordered(m, k, f, state):
    diags, offs = build_zm_choices(m)
    diag_c, off_c, ff_c, kf_c = state
    F_CHOICES = [(0, 0), (1, 0), (0, 1)]
    N = k * m + f
    M = np.zeros((N, N), dtype=int)
    for a in range(k):
        for s in diags[diag_c[a]][0]:
            for x in range(m): M[m*a + x, m*a + (x + s) % m] = 1
    for (a, b), v in off_c.items():
        Sab, Sba, _, _ = offs[v]
        for s in Sab:
            for x in range(m): M[m*a + x, m*b + (x + s) % m] = 1
        for s in Sba:
            for x in range(m): M[m*b + x, m*a + (x + s) % m] = 1
    for u in range(f):
        M[k*m + u, k*m + u] = 1
    for (u, v), w in ff_c.items():
        c1, c2 = F_CHOICES[w]
        M[k*m + u, k*m + v] = c1; M[k*m + v, k*m + u] = c2
    for (u, a), w in kf_c.items():
        c1, c2 = F_CHOICES[w]
        for x in range(m):
            M[k*m + u, m*a + x] = c1; M[m*a + x, k*m + u] = c2
    return M

if __name__ == "__main__":
    configs = [
        # (m, k, f, target_r, reps_per_worker)
        (3, 3, 2, 6, 40),   # N=11, target d=6!
        (3, 4, 0, 6, 40),   # N=12, target d=6!
        (4, 3, 0, 6, 30),   # N=12, target d=6!
        (3, 4, 1, 7, 40),   # N=13, target d=7!
        (3, 4, 2, 7, 40),   # N=14, target d=7!
        (4, 3, 1, 7, 30),   # N=13, target d=7!
        (3, 5, 1, 8, 30),   # N=16, target d=8!
        (3, 6, 0, 8, 30),   # N=18, target d=8!
        (4, 4, 0, 8, 25),   # N=16, target d=8!
        (5, 3, 0, 7, 25),   # N=15, target d=7!
    ]
    print("\n=== BORDERED BLOCK-CIRCULANT SEARCH (12 CORES) ===", flush=True)
    with mp.Pool(12) as pool:
        for m, k, f, tr, reps in configs:
            N = k * m + f
            t0 = time.time()
            jobs = [(m, k, f, tr, 9000*N + 100*m + w, reps) for w in range(12)]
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
