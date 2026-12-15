#!/usr/bin/env python3
"""Monte Carlo estimates of R_surf = Per(cell) / (n * omega_n^(1/n)) for the Voronoi cell of a
covolume-1 lattice (and of one non-lattice periodic packing, D9+), dimensions 8 to 15.

THESE ARE MONTE CARLO ESTIMATES, NOT PROOFS. This script prints estimates and their standard
errors; it prints no verdict. It does assert the structural facts it relies on (exact Gram
determinants, minimal norms and kissing numbers against the catalogue, coverage of every class
of L/2L, convergence of the slicer, the a-posteriori neighbour-radius check for D9+).

Two estimators are run for each cell:
  (A) "cone" sampler: X uniform on the torus R^n/L, reduced into Vor(L) by an iterative slicer;
      the ray from 0 through X leaves the cell through the facet maximising 2<X,v>/|v|^2;
      R_surf = E[1/h] / omega_n^(1/n), h = |v|/2  (cone identity of Novaga-Song).
  (B) "ray" sampler: U uniform on the unit sphere; rho(U) = exit distance of the ray from 0,
      h(U) = height of the exit facet; R_surf = E[rho^n/h] / E[rho^n]^((n-1)/n),
      and omega_n E[rho^n] estimates vol = 1 (printed as a check).
Both use the same list of Voronoi-relevant vectors (Voronoi's criterion: v is relevant iff
+-v are the only shortest vectors of v + 2L), computed with exact integer norms.

Usage: python3 rsurf_mc.py [NA] [NB] [names...]
  NA, NB = samples per lattice for samplers A and B (default 400000 each).
  names  = optional subset of lattice names (default: all).
Output: one line per lattice and per sampler, and data/mc_estimates_fresh.json.
"""
import json, math, os, sys, time
from fractions import Fraction
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")


# ----------------------------------------------------------------------------- exact Gram tools
def frac_det(G):
    n = len(G); A = [[Fraction(x) for x in r] for r in G]; det = Fraction(1)
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        if p != c: A[c], A[p] = A[p], A[c]; det = -det
        det *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            if f: A[r] = [A[r][k] - f * A[c][k] for k in range(n)]
    return det


def frac_inv(G):
    n = len(G)
    A = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(G)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        pv = A[c][c]; A[c] = [x / pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [A[r][k] - f * A[c][k] for k in range(2 * n)]
    return [r[n:] for r in A]


def lll_gram(G, delta=0.99):
    """LLL-reduce a basis given by its exact Gram matrix. Floating point is used only to choose the
    unimodular integer transformation U; the returned Gram U G U^T is exact."""
    n = len(G)
    U = np.eye(n, dtype=object)
    Gf = np.array([[float(x) for x in r] for r in G])
    B = np.linalg.cholesky(Gf)          # rows = vectors
    Ui = np.eye(n, dtype=np.int64)
    k = 1
    def gso(B):
        Bs = np.zeros_like(B); mu = np.zeros((n, n))
        for i in range(n):
            v = B[i].copy()
            for j in range(i):
                mu[i, j] = B[i] @ Bs[j] / (Bs[j] @ Bs[j]); v -= mu[i, j] * Bs[j]
            Bs[i] = v
        return Bs, mu
    Bs, mu = gso(B)
    it = 0
    while k < n:
        it += 1; assert it < 100000
        for j in range(k - 1, -1, -1):
            r = int(round(mu[k, j]))
            if r:
                B[k] -= r * B[j]; Ui[k] -= r * Ui[j]; Bs, mu = gso(B)
        if Bs[k] @ Bs[k] >= (delta - mu[k, k - 1] ** 2) * (Bs[k - 1] @ Bs[k - 1]):
            k += 1
        else:
            B[[k, k - 1]] = B[[k - 1, k]]; Ui[[k, k - 1]] = Ui[[k - 1, k]]; Bs, mu = gso(B); k = max(k - 1, 1)
    Uq = [[int(x) for x in r] for r in Ui]
    assert abs(round(float(np.linalg.det(Ui.astype(float))))) == 1
    Gq = [[Fraction(x) for x in r] for r in G]
    GU = [[sum(Gq[i][k2] * Uq[j][k2] for k2 in range(n)) for j in range(n)] for i in range(n)]
    return [[sum(Uq[i][k2] * GU[k2][j] for k2 in range(n)) for j in range(n)] for i in range(n)]


def int_scale(G):
    """Return (Gi, D): integer matrix Gi = D*G."""
    D = 1
    for r in G:
        for x in r: D = D * Fraction(x).denominator // math.gcd(D, Fraction(x).denominator)
    return [[int(Fraction(x) * D) for x in r] for r in G], D


def gram_from_rows(rows):
    return [[sum(Fraction(a) * Fraction(b) for a, b in zip(r, s)) for s in rows] for r in rows]


# ----------------------------------------------------------------------------- constructions
def gram_An_star(n):   # dual of A_n, standard Gram n/(n+1) on the diagonal, -1/(n+1) off it
    return [[Fraction(n if i == j else -1, n + 1) for j in range(n)] for i in range(n)]


def rows_Dn_plus(n):   # even n: D_n together with the glue vector (1/2,...,1/2)
    assert n % 2 == 0
    rows = [[Fraction(1, 2)] * n]
    for i in range(1, n - 1):
        r = [Fraction(0)] * n; r[i], r[i + 1] = Fraction(1), Fraction(-1); rows.append(r)
    r = [Fraction(0)] * n; r[n - 2] = r[n - 1] = Fraction(1); rows.append(r)
    return rows


def rows_An_glue(n, s):  # A_n (in the zero-sum hyperplane of R^(n+1)) plus the glue vector [s]
    m = n + 1
    g = [Fraction(s, m)] * (m - s) + [Fraction(s - m, m)] * s
    rows = [g]
    for i in range(1, n):
        r = [Fraction(0)] * m; r[i], r[i + 1] = Fraction(1), Fraction(-1); rows.append(r)
    return rows


def rows_Dn(n):
    rows = []
    r = [0] * n; r[0] = r[1] = 1; rows.append(r)
    for i in range(n - 1):
        r = [0] * n; r[i], r[i + 1] = 1, -1; rows.append(r)
    return rows


def rows_An(n):
    rows = []
    for i in range(n):
        r = [0] * (n + 1); r[i], r[i + 1] = 1, -1; rows.append(r)
    return rows


def catalogue():
    cat = json.load(open(os.path.join(DATA, "catalogue_grams.json")))["lattices"]
    L = {}
    def add(name, G, src, expect=None):
        L[name] = {"G": [[Fraction(x) for x in r] for r in G], "source": src, "expect": expect}
    for nm, v in cat.items():
        add(nm, v["gram"], "Nebe-Sloane catalogue " + v["page"], v["catalogue"])
    for nm in ["Lambda13max", "Lambda13mid", "Lambda13min", "Lambda14", "Lambda15"]:
        add(nm + "*", frac_inv(L[nm]["G"]), "dual of " + nm + " (inverse Gram matrix)")
    for n in range(8, 16):
        add(f"A{n}*", gram_An_star(n), f"dual of A_{n}")
    for n in (10, 12, 14):
        add(f"D{n}+", gram_from_rows(rows_Dn_plus(n)), f"D_{n} with glue (1/2)^{n}")
    for n, s in ((11, 3), (13, 2), (14, 3), (15, 2)):
        add(f"A{n}[{s}]", gram_from_rows(rows_An_glue(n, s)), f"A_{n} with glue vector [{s}]")
    # controls with closed forms (exact values in verify_exact_table.py)
    add("D9", gram_from_rows(rows_Dn(9)), "D_9 (control)")
    add("A9", gram_from_rows(rows_An(9)), "A_9 (control)")
    add("E8", gram_from_rows(rows_Dn_plus(8)), "E_8 = D_8 with glue (1/2)^8 (control)")
    return L


# ----------------------------------------------------------------------------- enumeration
def enumerate_upto(Gi, bound):
    """All integer coefficient vectors c != 0 with c^T Gi c <= bound (Gi integer, bound integer).
    Breadth-first Fincke-Pohst with float pruning (with slack) and an exact integer filter."""
    G = np.array(Gi, dtype=float); n = G.shape[0]
    R = np.linalg.cholesky(G).T          # G = R^T R
    C = np.zeros((1, 0), dtype=np.int64)   # coefficients for coords k+1..n-1
    part = np.zeros(1)
    for k in range(n - 1, -1, -1):
        if C.shape[1]:
            center = -(C.astype(float) @ R[k, k + 1:]) / R[k, k]
        else:
            center = np.zeros(C.shape[0])
        rem = np.maximum(bound - part, 0.0) + 1e-6
        r = np.sqrt(rem) / R[k, k]
        lo = np.ceil(center - r - 1e-9).astype(np.int64); hi = np.floor(center + r + 1e-9).astype(np.int64)
        cnt = np.maximum(hi - lo + 1, 0)
        idx = np.repeat(np.arange(len(lo)), cnt)
        off = np.arange(cnt.sum()) - np.repeat(np.cumsum(cnt) - cnt, cnt)
        t = lo[idx] + off
        newpart = part[idx] + (R[k, k] * (t - center[idx])) ** 2
        keep = newpart <= bound + 1e-6
        C = np.hstack([t[keep, None], C[idx[keep]]]); part = newpart[keep]
    C = C[np.any(C != 0, axis=1)]
    Gi64 = np.array(Gi, dtype=np.int64)
    q = np.einsum("ij,jk,ik->i", C, Gi64, C)       # exact integer norms (values are small)
    m = q <= bound
    return C[m], q[m]


def relevant_vectors(Gi):
    """Voronoi-relevant vectors via Voronoi's criterion, exact integer norms. Returns (C, q)."""
    n = len(Gi)
    bound = max(Gi[i][i] for i in range(n))
    while True:
        C, q = enumerate_upto(Gi, bound)
        keys = (C % 2) @ (1 << np.arange(n, dtype=np.int64))
        nz = keys != 0                      # vectors in 2L are never relevant
        C, q, keys = C[nz], q[nz], keys[nz]
        if len(np.unique(keys)) == 2 ** n - 1:
            break
        bound = int(bound * 1.3) + 1
    order = np.lexsort((q, keys))
    ks, qs = keys[order], q[order]
    first = np.r_[True, ks[1:] != ks[:-1]]
    start = np.flatnonzero(first); grp = np.cumsum(first) - 1
    qmin = qs[start][grp]
    atmin = qs == qmin
    nmin = np.bincount(grp[atmin], minlength=len(start))
    rel = atmin & (nmin[grp] == 2)
    sel = order[rel]
    return C[sel], q[sel], bound, int(nmin.max())


def invariants(Gi):
    n = len(Gi)
    b = min(Gi[i][i] for i in range(n))
    C, q = enumerate_upto(Gi, b)
    m = int(q.min())
    return m, int((q == m).sum())


# ----------------------------------------------------------------------------- samplers
def basis_unit(G):
    Gf = np.array([[float(x) for x in r] for r in G])
    n = Gf.shape[0]
    B = np.linalg.cholesky(Gf)          # rows = basis vectors, B B^T = G
    det = float(frac_det(G))
    return B / det ** (1.0 / (2 * n))   # covolume 1


def omega(n):
    return math.pi ** (n / 2) / math.gamma(n / 2 + 1)


def sampler_A(B, V, N, seed, batch=8000):
    n = B.shape[0]; rng = np.random.default_rng(seed)
    nv = (V * V).sum(1); W = V / (nv / 2)[:, None]; invh = 2 / np.sqrt(nv)
    s1 = s2 = 0.0; done = 0
    while done < N:
        m = min(batch, N - done)
        X = rng.random((m, n)) @ B
        for it in range(500):
            T = X @ W.T
            j = T.argmax(1); tm = T[np.arange(m), j]
            bad = tm > 1 + 1e-12
            if not bad.any(): break
            X[bad] -= V[j[bad]]
        else:
            raise AssertionError("slicer did not converge")
        v = invh[j]; s1 += v.sum(); s2 += (v * v).sum(); done += m
    mean = s1 / N; var = max(s2 / N - mean ** 2, 0.0) * N / (N - 1)
    w = omega(n) ** (1.0 / n)
    return mean / w, math.sqrt(var / N) / w


def ray_stats(U, W, invh, n):
    T = U @ W.T
    j = T.argmax(1); tm = T[np.arange(len(U)), j]
    assert (tm > 0).all()
    rho = 1.0 / tm
    return rho, invh[j]


def sampler_B(V, n, N, seed, batch=8000, exit_fn=None):
    rng = np.random.default_rng(seed)
    if exit_fn is None:
        nv = (V * V).sum(1); W = V / (nv / 2)[:, None]; invh = 2 / np.sqrt(nv)
        exit_fn = lambda U: ray_stats(U, W, invh, n)
    a = []; b = []; done = 0
    while done < N:
        m = min(batch, N - done)
        U = rng.standard_normal((m, n)); U /= np.linalg.norm(U, axis=1)[:, None]
        rho, ih = exit_fn(U)
        rn = rho ** n; a.append(rn * ih); b.append(rn); done += m
    a = np.concatenate(a); b = np.concatenate(b)
    ma, mb = a.mean(), b.mean()
    R = ma / mb ** ((n - 1) / n)
    # delta method for f(ma, mb) = ma * mb^(-(n-1)/n)
    ga = mb ** (-(n - 1) / n); gb = -(n - 1) / n * ma * mb ** (-(n - 1) / n - 1)
    cov = np.cov(np.vstack([a, b]))
    se = math.sqrt((ga * ga * cov[0, 0] + 2 * ga * gb * cov[0, 1] + gb * gb * cov[1, 1]) / N)
    vol = omega(n) * mb
    return R, se, vol


# ----------------------------------------------------------------------------- D9+ (non-lattice)
def d9plus_setup(bound2=8.0):
    """Points of P = D9 u (D9 + s), s = (1/2)^9, with 0 < |p|^2 <= bound2, in doubled integer
    coordinates. P has one point per unit volume, so no rescaling is needed."""
    pts = []
    r = int(math.isqrt(int(4 * bound2)))
    import itertools
    # D9 part: integer vectors, even sum, |x|^2 <= bound2
    def rec(prefix, left, out, vals):
        if len(prefix) == 9:
            out.append(tuple(prefix)); return
        for v in vals:
            if v * v <= left: rec(prefix + [v], left - v * v, out, vals)
    ints = []
    rec([], int(bound2), ints, range(-3, 4))
    for x in ints:
        if any(x) and sum(x) % 2 == 0: pts.append([2 * t for t in x])
    halfs = []
    rec([], int(4 * bound2), halfs, [-5, -3, -1, 1, 3, 5])   # doubled half-integer coordinates
    for x in halfs:
        if sum((t - 1) // 2 for t in x) % 2 == 0:        # x/2 - s has even integer coordinate sum
            pts.append(list(x))
    P2 = np.array(pts, dtype=np.int64)
    return P2


def d9plus_checks(P2):
    """Exact checks: phi(x) = sigma(x) + s maps P to P (sigma = sign change of x1), so all cells
    are congruent; P has density 1."""
    s2 = np.ones(9, dtype=np.int64)
    sig = np.ones(9, dtype=np.int64); sig[0] = -1
    def inP(y2):   # doubled coordinates
        if (y2 % 2 == 0).all():
            return (y2 // 2).sum() % 2 == 0
        if (y2 % 2 != 0).all():
            return ((y2 - 1) // 2).sum() % 2 == 0
        return False
    rng = np.random.default_rng(3)
    for _ in range(2000):
        x = rng.integers(-4, 5, 9)
        x2 = 2 * x if x.sum() % 2 == 0 else 2 * x + 2 * np.eye(9, dtype=np.int64)[0]
        assert inP(x2)
        for p2 in (x2, x2 + s2):
            assert inP(p2) and inP(sig * p2 + s2)
    assert not inP(2 * s2)   # 2s not in P, so P is not a lattice


def d9plus_cvp(X):
    """Nearest point of P to each row of X; returns (p, in_s_coset)."""
    def cvp_Dn(Y):
        R = np.rint(Y); odd = (R.sum(1) % 2) != 0
        if odd.any():
            D = Y - R; k = np.abs(D).argmax(1); rows = np.flatnonzero(odd)
            kk = k[rows]; R[rows, kk] += np.where(D[rows, kk] > 0, 1, -1)
        return R
    s = np.full(9, 0.5)
    p0 = cvp_Dn(X); p1 = cvp_Dn(X - s) + s
    d0 = ((X - p0) ** 2).sum(1); d1 = ((X - p1) ** 2).sum(1)
    use1 = d1 < d0
    return np.where(use1[:, None], p1, p0), use1


def d9plus_run(NA, NB, seed=909):
    P2 = d9plus_setup(8.0); d9plus_checks(P2)
    Pf = P2 / 2.0
    bound = 8.0
    nv = (Pf * Pf).sum(1); W = Pf / (nv / 2)[:, None]; invh = 2 / np.sqrt(nv)
    n = 9; rng = np.random.default_rng(seed)
    # basis of D9 (covolume 2); sample X uniform on R^9/D9, which contains two cells of P
    BD = np.array(rows_Dn(9), dtype=float)
    s1 = s2 = 0.0; done = 0; rmax = 0.0; hits = set()
    while done < NA:
        m = min(8000, NA - done)
        X = rng.random((m, n)) @ BD
        p, c1 = d9plus_cvp(X)
        Y = X - p
        Y[c1, 0] *= -1                  # phi^{-1} maps the cell of p (s-coset) to the cell of 0
        T = Y @ W.T; j = T.argmax(1); tm = T[np.arange(m), j]
        assert (tm <= 1 + 1e-9).all()   # Y lies in the cell of 0
        U = Y / np.linalg.norm(Y, axis=1)[:, None]
        Tu = U @ W.T; ju = Tu.argmax(1)
        rmax = max(rmax, float((1 / Tu[np.arange(m), ju]).max()))
        hits.update(np.unique(ju).tolist())
        v = invh[ju]; s1 += v.sum(); s2 += (v * v).sum(); done += m
    assert 2 * rmax <= math.sqrt(bound), (rmax, bound)   # a-posteriori: all possible facets were included
    mean = s1 / NA; var = max(s2 / NA - mean ** 2, 0) * NA / (NA - 1); w = omega(n) ** (1 / n)
    A = (mean / w, math.sqrt(var / NA) / w)
    rmaxB = [0.0]
    def exit_fn(U):
        rho, ih = ray_stats(U, W, invh, n)
        rmaxB[0] = max(rmaxB[0], float(rho.max())); return rho, ih
    Bres = sampler_B(None, n, NB, seed + 1, exit_fn=exit_fn)
    assert 2 * rmaxB[0] <= math.sqrt(bound), (rmaxB[0], bound)
    norms_hit = sorted({round(float(nv[k]), 6) for k in hits})
    return A, Bres, {"candidates": int(len(Pf)), "facet_norms_hit": norms_hit, "facets_hit": len(hits),
                     "max_exit_radius": max(rmax, rmaxB[0]), "candidate_norm_bound": bound}


# ----------------------------------------------------------------------------- main
def main():
    args = sys.argv[1:]
    NA = int(args[0]) if args else 400000
    NB = int(args[1]) if len(args) > 1 else 400000
    only = set(args[2:])
    L = catalogue()
    print(f"MONTE CARLO ESTIMATES (not proofs). Samples per lattice: A={NA}, B={NB}. numpy {np.__version__}", flush=True)
    out = {"_note": "Monte Carlo estimates, not proofs. mean and one standard error; covolume 1.",
           "samples": {"A": NA, "B": NB}, "rows": []}
    t00 = time.time()
    order = sorted(L.items(), key=lambda kv: (len(kv[1]["G"]), kv[0]))
    for name, d in order:
        if only and name not in only: continue
        t0 = time.time()
        G = lll_gram(d["G"]); n = len(G)
        assert frac_det(G) == frac_det(d["G"])
        Gi, D = int_scale(G)
        det = frac_det(G)
        mn, kiss = invariants(Gi)
        if d["expect"]:
            e = d["expect"]
            assert det == e["det"] and Fraction(mn, D) == e["min_norm"] and kiss == e["kissing"], (name, det, mn, kiss, e)
        C, q, bound, maxmult = relevant_vectors(Gi)
        B = basis_unit(G)
        V = C.astype(float) @ B
        shells = {}
        for x in q.tolist(): shells[x] = shells.get(x, 0) + 1
        A = sampler_A(B, V, NA, seed=1000 + n)
        Bres = sampler_B(V, n, NB, seed=2000 + n)
        row = {"name": name, "n": n, "source": d["source"], "det": str(det), "min_norm": str(Fraction(mn, D)),
               "kissing": kiss, "relevant_vectors": int(len(C)),
               "relevant_norms_raw": {str(Fraction(k, D)): v for k, v in sorted(shells.items())},
               "A": [A[0], A[1]], "B": [Bres[0], Bres[1]], "B_volume_check": Bres[2],
               "z_A_minus_B": (A[0] - Bres[0]) / math.hypot(A[1], Bres[1]) if A[1] + Bres[1] > 0 else 0.0,
               "seconds": round(time.time() - t0, 1)}
        out["rows"].append(row)
        print(f"{name:13s} n={n:2d} det={str(det):>10s} min={str(Fraction(mn, D)):>5s} kiss={kiss:5d} "
              f"relevant={len(C):6d}  A: {A[0]:.6f} +- {A[1]:.6f}   B: {Bres[0]:.6f} +- {Bres[1]:.6f} "
              f"(vol {Bres[2]:.4f})  z={row['z_A_minus_B']:+.2f}  [{row['seconds']}s]", flush=True)
    if not only or "D9+" in only:
        t0 = time.time()
        A, Bres, info = d9plus_run(NA, NB)
        row = {"name": "D9+", "n": 9, "source": "non-lattice packing D_9 u (D_9 + (1/2)^9)", **info,
               "A": list(A), "B": [Bres[0], Bres[1]], "B_volume_check": Bres[2],
               "z_A_minus_B": (A[0] - Bres[0]) / math.hypot(A[1], Bres[1]), "seconds": round(time.time() - t0, 1)}
        out["rows"].append(row)
        print(f"{'D9+':13s} n= 9 non-lattice, candidates={info['candidates']}, facet norms hit {info['facet_norms_hit']} "
              f"({info['facets_hit']} facets hit)  A: {A[0]:.6f} +- {A[1]:.6f}   B: {Bres[0]:.6f} +- {Bres[1]:.6f} "
              f"(vol {Bres[2]:.4f})  z={row['z_A_minus_B']:+.2f}  [{row['seconds']}s]", flush=True)
    out["elapsed_seconds"] = round(time.time() - t00, 1)
    path = os.path.join(DATA, "mc_estimates_fresh.json") if not only else os.path.join(DATA, "mc_estimates_subset.json")
    json.dump(out, open(path, "w"), indent=1)
    print(f"elapsed {out['elapsed_seconds']} s; wrote {os.path.relpath(path, os.path.join(HERE, '..'))}")


if __name__ == "__main__":
    main()
