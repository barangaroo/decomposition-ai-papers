#!/usr/bin/env python3
"""Clean-room Monte Carlo spot check of R_surf = Per(Vor(L_unit)) / (n * omega_n^(1/n)).

Gate referee code, written without reading the lab's samplers. Method:
  * enumerate lattice vectors up to a norm bound (Fincke-Pohst) and confirm every
    nonzero class of L/2L is hit, so the list contains all Voronoi-relevant vectors;
  * sample x uniformly on the torus R^n/L, reduce to Vor(L) by the iterative slicer;
  * the ray from 0 through x leaves Vor(L) through the facet maximising 2<x,v>/|v|^2;
  * cone identity: Per = n * E[1/h], h = |v|/2, vol = 1.  R = E[1/h] / omega_n^(1/n).
Reports mean and standard error (estimates, not proofs).
"""
import math, sys, time
import numpy as np

def fp_enumerate(B, bound):
    """All integer c != 0 with |c B|^2 <= bound. B rows = basis (float)."""
    n = B.shape[0]
    G = B @ B.T
    # Cholesky-style: G = R^T R, upper-triangular R
    R = np.linalg.cholesky(G).T
    out = []
    c = [0] * n
    def rec(k, partial):
        # partial = sum over i>k of (contribution), we enumerate coordinate k
        # center: -sum_{j>k} R[k,j] c_j / R[k,k]
        center = -sum(R[k, j] * c[j] for j in range(k + 1, n)) / R[k, k]
        rem = bound - partial
        if rem < -1e-9: return
        r = math.sqrt(max(rem, 0)) / abs(R[k, k])
        lo, hi = math.ceil(center - r - 1e-9), math.floor(center + r + 1e-9)
        for t in range(lo, hi + 1):
            c[k] = t
            val = partial + (R[k, k] * (t - center)) ** 2
            if val <= bound + 1e-9:
                if k == 0:
                    if any(c): out.append(list(c))
                else:
                    rec(k - 1, val)
        c[k] = 0
    rec(n - 1, 0.0)
    return np.array(out, dtype=np.int64)

def relevant_superset(B, bound):
    C = fp_enumerate(B, bound)
    n = B.shape[0]
    keys = {tuple(r) for r in (C % 2).tolist()}
    assert len(keys) == 2 ** n - 1, f"only {len(keys)} of {2**n-1} classes hit; raise bound"
    V = C @ B
    nr = (V * V).sum(1)
    # exact Voronoi relevance: classes where the minimum is attained exactly twice
    cls = {}
    for i, k in enumerate((C % 2).tolist()): cls.setdefault(tuple(k), []).append(i)
    rel = []
    for idx in cls.values():
        m = nr[idx].min(); at = [i for i in idx if abs(nr[i] - m) < 1e-9]
        if len(at) == 2: rel += at
    return V[rel]

def mc_R(B, nsamp, seed, batch=20000, label=""):
    n = B.shape[0]
    covol = abs(np.linalg.det(B))
    B = B / covol ** (1.0 / n)
    G = B @ B.T
    bound = 1.0
    while True:
        try:
            V = relevant_superset(B, bound); break
        except AssertionError:
            bound *= 1.25
    W = V / ((V * V).sum(1) / 2)[:, None]       # so that t_v = <x, W_v> = 2<x,v>/|v|^2
    invh = 2.0 / np.sqrt((V * V).sum(1))        # 1/h_v
    omega = math.pi ** (n / 2) / math.gamma(n / 2 + 1)
    rng = np.random.default_rng(seed)
    vals = []
    shells = {}
    done = 0
    while done < nsamp:
        m = min(batch, nsamp - done)
        X = rng.random((m, n)) @ B
        for it in range(200):
            T = X @ W.T
            j = T.argmax(1); tm = T[np.arange(m), j]
            bad = tm > 1 + 1e-12
            if not bad.any(): break
            X[bad] -= V[j[bad]]
        else:
            raise RuntimeError("slicer did not converge")
        vals.append(invh[j])
        done += m
    v = np.concatenate(vals) / omega ** (1.0 / n)
    mean = v.mean(); se = v.std(ddof=1) / math.sqrt(len(v))
    hs = np.unique(np.round(invh, 9))
    print(f"{label:14s} n={n:2d} relevant={len(V):6d} heights(1/h)={np.round(hs,6).tolist()}  "
          f"R_surf = {mean:.6f} +- {se:.6f}  (N={len(v)})", flush=True)
    return mean, se

if __name__ == "__main__":
    t0 = time.time()
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 1_000_000
    res = {}
    # controls with closed forms
    bcc = np.array([[1, 1, -1], [1, -1, 1], [-1, 1, 1]], float) / 2  # A3* = BCC
    res["BCC"] = mc_R(bcc, N, 1, label="BCC (control)")
    print(f"   exact BCC: 3^(1/3)(1+2*sqrt3)/(4 pi^(1/3)) = {3**(1/3)*(1+2*math.sqrt(3))/(4*math.pi**(1/3)):.7f}")
    a2 = np.array([[1, 0], [0.5, math.sqrt(3) / 2]])
    res["A2"] = mc_R(a2, 200000, 2, label="A2 (control)")
    print(f"   exact A2: (12/pi^2)^(1/4) = {(12/math.pi**2)**0.25:.7f}")
    # D_n^+ for even n: D_n basis + glue (1/2,...,1/2)
    def dplus(n):
        rows = [[2] + [0] * (n - 1)]
        for i in range(1, n - 1):
            r = [0] * n; r[i - 1] = -1; r[i] = 1; rows.append(r)
        rows.append([0.5] * n)
        Bm = np.array(rows, float)
        # rows: 2e1, e_i - e_{i-1} (i=1..n-2), h  -> check generates D_n^+ (det 1)
        return Bm
    for n in (10, 12):
        Bm = dplus(n)
        assert abs(abs(np.linalg.det(Bm)) - 1) < 1e-9, np.linalg.det(Bm)
        res[f"D{n}+"] = mc_R(Bm, N, 10 + n, label=f"D{n}+")
    # K12 from the Eisenstein construction (real coordinates)
    w = np.array([-0.5, math.sqrt(3) / 2])
    def emb(z):  # z: 12 ints (a_i, b_i) -> R^12
        out = []
        for i in range(6):
            a, b = z[2 * i], z[2 * i + 1]
            out += [a + b * w[0], b * w[1]]
        return np.array(out) * math.sqrt(2 / 3)
    # basis of K: generators (theta e_i - theta e_j etc.) -> take a Z-basis by HNF-free route:
    # K = {z in E^6: z_i = z_j mod theta, sum z = 0 mod 3}; generators: 3e_i, 3w e_i, (theta)(e_i - e_j),
    # (1,...,1), (w,...,w), theta*e_i - theta*e_j ... we simply LLL-free pick 12 independent short vectors with det check.
    from itertools import product
    cand = []
    units = [(a, b) for a in range(-2, 3) for b in range(-2, 3) if a * a - a * b + b * b <= 3]
    def inK(z):
        a = z[0::2]; b = z[1::2]
        r = [(x + y) % 3 for x, y in zip(a, b)]
        return len(set(r)) == 1 and sum(a) % 3 == 0 and sum(b) % 3 == 0
    rng = np.random.default_rng(5)
    G0 = np.zeros((12, 12))
    for i in range(6):
        G0[2*i, 2*i] = G0[2*i+1, 2*i+1] = 2; G0[2*i, 2*i+1] = G0[2*i+1, 2*i] = -1
    mins = []
    # min vectors of K: norm 4 <=> z^T G0 z = 12
    import itertools
    for zs in itertools.product(units, repeat=6):
        z = [t for p in zs for t in p]
        q = np.array(z) @ G0 @ np.array(z)
        if q == 12 and inK(z): mins.append(z)
    mins = np.array(mins)
    assert len(mins) == 756, len(mins)
    for attempt in range(5000):
        idx = []; M = np.zeros((0, 12))
        for i in rng.permutation(len(mins)):
            cand = np.vstack([M, mins[i]])
            if np.linalg.matrix_rank(cand) > M.shape[0]: M = cand; idx.append(i)
            if len(idx) == 12: break
        Gk = mins[idx] @ G0 @ mins[idx].T / 3
        if abs(np.linalg.det(Gk) - 729) < 1e-6: break
    BK = np.array([emb(z) for z in mins[idx]])
    assert abs(abs(np.linalg.det(BK)) - 27) < 1e-6
    res["K12"] = mc_R(BK, N, 99, label="K12")
    print(f"elapsed {time.time()-t0:.1f}s")
