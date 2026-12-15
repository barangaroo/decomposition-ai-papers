#!/usr/bin/env python3
"""
Adversarial search for counterexamples to:
1. Andre's Exterior-Power Semistability Conjecture (ranks 6, 7, 8)
   - Direct LLL on /\^c U for extreme/deformed semistable lattices U
     (E6, E6*, E7, E7*, D6, D6*, A6, A6*, E8, random deformed semistable lattices)
2. Geometric Capacity Inequality (GI_{delta, c}):
   - Local integer-perturbation / simulated annealing minimizing cap(A)
     starting from cap = 1.0 extremal frames (e.g. matchings / designs)
3. Quick check of Andre's Question 2 (polystability of tensor products).
"""
import itertools
import math
import time
import numpy as np
from scipy.linalg import expm, cholesky
from scipy.optimize import minimize

# Reuse core functions from probe_exterior
import sys
sys.path.insert(0, "02_DISCOVERIES/campaigns/bost-tensor-semistability/search")
from probe_exterior import combs, build_adj, compute_capacity, is_primitive_saturated, saturate_int_matrix

rng = np.random.default_rng(20261206)

def lll_reduce(G_in, delta_lll=0.99):
    """Exact-style LLL on a Gram matrix G_in; returns (U, G_red) with G_red = U^T G_in U."""
    n = G_in.shape[0]
    G = G_in.astype(float).copy()
    U = np.eye(n, dtype=int)

    def gram_schmidt(Gmat):
        m = Gmat.shape[0]
        mu = np.zeros((m, m))
        B = np.zeros(m)
        for i in range(m):
            B[i] = Gmat[i, i]
            for j in range(i):
                s = Gmat[i, j]
                for k in range(j):
                    s -= mu[i, k] * mu[j, k] * B[k]
                mu[i, j] = s / B[j]
                B[i] -= mu[i, j] ** 2 * B[j]
        return mu, B

    mu, B = gram_schmidt(G)
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            if abs(mu[k, j]) > 0.5:
                q = int(round(mu[k, j]))
                if q != 0:
                    U[:, k] -= q * U[:, j]
                    # Update G: row/col k -= q * row/col j
                    G[k, :] -= q * G[j, :]
                    G[:, k] -= q * G[:, j]
                    mu, B = gram_schmidt(G)
        if B[k] >= (delta_lll - mu[k, k - 1] ** 2) * B[k - 1]:
            k += 1
        else:
            # Swap k and k-1
            U[:, [k, k - 1]] = U[:, [k - 1, k]]
            G[[k, k - 1], :] = G[[k - 1, k], :]
            G[:, [k, k - 1]] = G[:, [k - 1, k]]
            mu, B = gram_schmidt(G)
            k = max(k - 1, 1)
    return U, G

def compound_gram(G, idx_list):
    idx = np.array(idx_list, dtype=int)
    sub = G[idx[:, None, :, None], idx[None, :, None, :]]
    return np.linalg.det(sub)

def check_prefix_slopes(G_red, target_mu, label=""):
    """Check all prefix sublattices of LLL-reduced Gram matrix G_red."""
    n = G_red.shape[0]
    worst_excess = -1e9
    worst_s = None
    for s in range(1, n):
        sign, ld = np.linalg.slogdet(G_red[:s, :s])
        if sign <= 0:
            continue
        mu_s = -0.5 * ld / s
        excess = mu_s - target_mu
        if excess > worst_excess:
            worst_excess = excess
            worst_s = s
    return worst_excess, worst_s

def root_lattice_gram(name, n=None):
    if name == "A":
        G = 2 * np.eye(n)
        for i in range(n - 1):
            G[i, i + 1] = G[i + 1, i] = -1.0
        return G
    if name == "D":
        G = 2 * np.eye(n)
        for i in range(n - 2):
            G[i, i + 1] = G[i + 1, i] = -1.0
        G[n - 3, n - 1] = G[n - 1, n - 3] = -1.0
        return G
    if name == "E6":
        G = 2 * np.eye(6)
        edges = [(0,1),(1,2),(2,3),(3,4),(2,5)]
        for i,j in edges: G[i,j] = G[j,i] = -1.0
        return G
    if name == "E7":
        G = 2 * np.eye(7)
        edges = [(0,1),(1,2),(2,3),(3,4),(4,5),(2,6)]
        for i,j in edges: G[i,j] = G[j,i] = -1.0
        return G
    if name == "E8":
        G = 2 * np.eye(8)
        edges = [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(2,7)]
        for i,j in edges: G[i,j] = G[j,i] = -1.0
        return G
    raise ValueError(name)

print("=== TEST 1: DIRECT LLL ON /\\^c U FOR KNOWN SEMISTABLE LATTICES ===")
# Note: root lattices scaled to det = 1 (and their duals!) are non-integral semistable!
# Wait: for dual of root lattice scaled to det = 1, det(G^{-1}) = 1/det(G), so scaling to det=1
# gives non-integral lattices with interesting geometry!
lattices = [
    ("A6", root_lattice_gram("A", 6)),
    ("A6*", np.linalg.inv(root_lattice_gram("A", 6))),
    ("D6", root_lattice_gram("D", 6)),
    ("D6*", np.linalg.inv(root_lattice_gram("D", 6))),
    ("E6", root_lattice_gram("E6")),
    ("E6*", np.linalg.inv(root_lattice_gram("E6"))),
    ("A7", root_lattice_gram("A", 7)),
    ("A7*", np.linalg.inv(root_lattice_gram("A", 7))),
    ("D7", root_lattice_gram("D", 7)),
    ("D7*", np.linalg.inv(root_lattice_gram("D", 7))),
    ("E7", root_lattice_gram("E7")),
    ("E7*", np.linalg.inv(root_lattice_gram("E7"))),
    ("E8", root_lattice_gram("E8")),
]

for name, G0 in lattices:
    delta = G0.shape[0]
    det0 = np.linalg.det(G0)
    G = G0 / (det0 ** (1.0 / delta))  # det(G) = 1 => mu(U) = 0
    for c in [2, 3]:
        if c > delta // 2:
            continue
        if math.comb(delta, c) > 28:
            continue
        idx_list = combs(delta, c)
        CG = compound_gram(G, idx_list)
        # Run LLL with several random unimodular permutations to escape local orderings
        best_ex = -1e9
        best_s = None
        for r in range(5):
            perm = rng.permutation(len(idx_list))
            CGp = CG[np.ix_(perm, perm)]
            _, G_red = lll_reduce(CGp, 0.99)
            ex, s = check_prefix_slopes(G_red, 0.0)
            if ex > best_ex:
                best_ex = ex
                best_s = s
        flag = " !!! VIOLATION !!!" if best_ex > 1e-7 else ""
        print(f"  {name:4s} (delta={delta}, c={c}, rk={len(idx_list):2d}): max_excess = {best_ex:+.6f} at s={best_s}{flag}")

print("\n=== TEST 2: ADVERSARIAL INTEGER PERTURBATION ON cap(A) FROM cap=1.0 ===")
def adversarial_search(delta, c, s, A_init, steps=120):
    idx_list = combs(delta, c)
    adj = build_adj(delta, c, idx_list)
    m = len(idx_list)
    A = A_init.copy()
    cap, st, mu_n, _ = compute_capacity(A, delta, c, idx_list, adj)
    best_cap = cap if st == "semistable" else float("inf")
    best_A = A.copy()
    cur_A = A.copy()
    cur_cap = best_cap

    for step in range(steps):
        cand = cur_A.copy()
        # Perturb 1 or 2 entries by +-1
        n_mut = 1 if rng.random() < 0.7 else 2
        for _ in range(n_mut):
            ri = int(rng.integers(0, m))
            ci = int(rng.integers(0, s))
            cand[ri, ci] += int(rng.choice([-1, 1]))
        if np.linalg.matrix_rank(cand) < s:
            continue
        if not is_primitive_saturated(cand):
            cand = saturate_int_matrix(cand)
            if cand is None or cand.shape[1] < s:
                continue
        c_cap, c_st, c_mu, _ = compute_capacity(cand, delta, c, idx_list, adj)
        if c_st == "semistable":
            if c_cap < best_cap - 1e-9:
                best_cap = c_cap
                best_A = cand.copy()
                if best_cap < 0.99999:
                    print(f"  !!! COUNTEREXAMPLE FOUND (delta={delta},c={c},s={s}): cap={best_cap:.10f}, ||mu||={c_mu:.2e} !!!")
                    return best_cap, best_A
            # Accept move with Metropolis criterion around cur_cap
            if c_cap <= cur_cap + 0.3 or rng.random() < 0.15:
                cur_A = cand
                cur_cap = c_cap
    return best_cap, best_A

# Build extremal starting points for (6,2,3), (6,2,6), (6,3,2), (6,3,4), (7,2,7), (7,3,7)
starts = []
# (6, 2, 3): e0^e1, e2^e3, e4^e5 (cap = 1)
idx62 = combs(6, 2); im62 = {t:i for i,t in enumerate(idx62)}
A = np.zeros((15, 3), dtype=int)
A[im62[(0,1)], 0] = 1; A[im62[(2,3)], 1] = 1; A[im62[(4,5)], 2] = 1
starts.append((6, 2, 3, A))

# (6, 2, 6): 6-cycle (0,1),(1,2),(2,3),(3,4),(4,5),(0,5) (cap = 1)
A = np.zeros((15, 6), dtype=int)
for k in range(6):
    a, b = sorted([k, (k+1)%6])
    A[im62[(a,b)], k] = 1
starts.append((6, 2, 6, A))

# (6, 3, 2): e012, e345 (cap = 1)
idx63 = combs(6, 3); im63 = {t:i for i,t in enumerate(idx63)}
A = np.zeros((20, 2), dtype=int)
A[im63[(0,1,2)], 0] = 1; A[im63[(3,4,5)], 1] = 1
starts.append((6, 3, 2, A))

# (6, 3, 4): 4 triples covering each vertex twice
A = np.zeros((20, 4), dtype=int)
for k, tr in enumerate([(0,1,2), (0,3,4), (1,3,5), (2,4,5)]):
    A[im63[tr], k] = 1
starts.append((6, 3, 4, A))

# (7, 2, 7): 7-cycle
idx72 = combs(7, 2); im72 = {t:i for i,t in enumerate(idx72)}
A = np.zeros((21, 7), dtype=int)
for k in range(7):
    a, b = sorted([k, (k+1)%7])
    A[im72[(a,b)], k] = 1
starts.append((7, 2, 7, A))

# (7, 3, 7): Fano plane 7 triples (each vertex in 3 triples -> cap = 1!)
idx73 = combs(7, 3); im73 = {t:i for i,t in enumerate(idx73)}
fano = [(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]
A = np.zeros((35, 7), dtype=int)
for k, tr in enumerate(fano):
    A[im73[tr], k] = 1
starts.append((7, 3, 7, A))

for delta, c, s, A0 in starts:
    t0 = time.time()
    bcap, _ = adversarial_search(delta, c, s, A0, steps=100)
    print(f"  Adversarial (delta={delta}, c={c}, s={s}): min_cap = {bcap:.10f} ({time.time()-t0:.1f}s)")

print("\n=== TEST 3: CONTINUOUS SEMISTABLE LATTICE DEFORMATIONS (RANK 6, c=2,3) ===")
# Generate random symmetric positive definite G with det=1, check semistability via LLL on G,
# and then run LLL on /\^2 G and /\^3 G!
def approx_is_semistable(G):
    """Quick necessary condition: all LLL prefixes of G and G^{-1} have slope <= 0."""
    n = G.shape[0]
    for M in [G, np.linalg.inv(G)]:
        _, Gr = lll_reduce(M, 0.99)
        ex, _ = check_prefix_slopes(Gr, 0.0)
        if ex > 1e-6:
            return False
    return True

n_tested = 0
max_ex2 = -1e9
max_ex3 = -1e9
idx62 = combs(6, 2)
idx63 = combs(6, 3)
# Perturb E6, E6*, D6, D6*, A6, A6*, I6
bases = [root_lattice_gram("E6"), np.linalg.inv(root_lattice_gram("E6")),
         root_lattice_gram("D6"), np.linalg.inv(root_lattice_gram("D6")),
         root_lattice_gram("A", 6), np.linalg.inv(root_lattice_gram("A", 6)), np.eye(6)]
for B0 in bases:
    B0 = B0 / (np.linalg.det(B0) ** (1.0 / 6.0))
    for _ in range(40):
        eps = rng.uniform(0.02, 0.25)
        X = rng.normal(0, eps, size=(6, 6))
        X = 0.5 * (X + X.T)
        X -= np.trace(X) / 6.0 * np.eye(6)
        E = expm(X)
        G = E @ B0 @ E.T
        G /= np.linalg.det(G) ** (1.0 / 6.0)
        if not approx_is_semistable(G):
            continue
        n_tested += 1
        _, Gr2 = lll_reduce(compound_gram(G, idx62), 0.99)
        ex2, s2 = check_prefix_slopes(Gr2, 0.0)
        if ex2 > max_ex2: max_ex2 = ex2
        if ex2 > 1e-6:
            print(f"  !!! VIOLATION in /\\^2 U: excess={ex2:.6f} at s={s2} !!!")
        _, Gr3 = lll_reduce(compound_gram(G, idx63), 0.99)
        ex3, s3 = check_prefix_slopes(Gr3, 0.0)
        if ex3 > max_ex3: max_ex3 = ex3
        if ex3 > 1e-6:
            print(f"  !!! VIOLATION in /\\^3 U: excess={ex3:.6f} at s={s3} !!!")
print(f"Tested {n_tested} deformed rank-6 semistable lattices: max_ex(/\\^2)={max_ex2:+.6f}, max_ex(/\\^3)={max_ex3:+.6f}")
