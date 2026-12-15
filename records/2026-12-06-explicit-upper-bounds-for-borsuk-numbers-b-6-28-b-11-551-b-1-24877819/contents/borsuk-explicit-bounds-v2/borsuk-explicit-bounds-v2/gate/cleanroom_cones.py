#!/usr/bin/env python3
"""Gate clean-room check of K(10,401/10000)<=550, K(11,3/100)<=1104,
K(12,3/100)<=2136 and hence b(11)<=551, b(12)<=1105, b(13)<=2137.

Written from cones.tex only; the lab checkers (check_cones.py,
replay_cones.py, check_hyperstar.py, replay_hyperstar.py, unified_cones.py)
were NOT read.  Exact rational/integer arithmetic throughout.

Part A (exact): half-cube cones via Tolmachev Lemmas 3.8/3.9 (ell, tolerance).
Part B (exact): extreme rays of the sorted cones P_j by brute-force over
        constraint subsets; nonnegativity of G_j on all ray pairs; positive
        definiteness of mu*s*I +/- M by leading minors.
Part C (exact): the strict reduction inequalities of Tolmachev Prop. 3.3.
Part D (numerical, falsification only): SLSQP search for the worst pair in
        the actual Voronoi-type cones C_v (all three site families), to test
        the sorting/rearrangement reduction against the real geometry.
"""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, comb
import sys

PARAMS = {  # m: (k, a, b, (c_j), mu, |V|)
    10: (1, F(210, 100), F(196, 100), (F(275, 100),), F(401, 10000), 550),
    11: (2, F(218, 100), F(110, 100), (F(260, 100), F(198, 100)), F(3, 100), 1104),
    12: (2, F(223, 100), F(106, 100), (F(262, 100), F(198, 100)), F(3, 100), 2136),
}
SCALE = {10: 10 ** 9, 11: 10 ** 8, 12: 10 ** 8}
ZSTAR = {10: ('L1', 'H1', 'L2', 'L3'), 11: ('L1', 'L2', 'L3', 'H1', 'H2'), 12: ('L1', 'L2', 'L3', 'H1', 'H2')}
MAT = {
    10: [[4473353, 20364669, 32966269, 5774954], [20364669, -29099969, 15325452, -8408535],
         [32966269, 15325452, -12017942, -1047203], [5774954, -8408535, -1047203, 37422054]],
    11: [[758242, 778821, 243714, 850947, 1050480], [778821, 774208, 180809, 853059, 1057273],
         [243714, 180809, -71304, 305611, 89798], [850947, 853059, 305611, 939647, -1920643],
         [1050480, 1057273, 89798, -1920643, 120337]],
    12: [[1245608, 1252005, 278349, 665719, 702282], [1252005, 1233600, 323163, 666291, 699300],
         [278349, 323163, 580372, 17700, 42542], [665719, 666291, 17700, 355840, -2707633],
         [702282, 699300, 42542, -2707633, 1679]],
}
PAPER_MINIMA = {10: [299005, 10401], 11: [1525076, 103, 206], 12: [4983218, 103, 206]}
PAPER_RAYS = {10: [44, 30], 11: [68, 51, 48], 12: [76, 57, 54]}


def det(M):
    M = [[F(x) for x in r] for r in M]
    n = len(M)
    d = F(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if M[i][c] != 0), None)
        if piv is None:
            return F(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = -d
        d *= M[c][c]
        for i in range(c + 1, n):
            f = M[i][c] / M[c][c]
            if f:
                M[i] = [x - f * y for x, y in zip(M[i], M[c])]
    return d


def kernel(rows, n):
    """1-dim kernel of (n-1) x n matrix by signed maximal minors."""
    v = []
    for c in range(n):
        sub = [[r[k] for k in range(n) if k != c] for r in rows]
        v.append((-1) ** c * det(sub))
    return v


def prim(v):
    den = 1
    for x in v:
        den = den * F(x).denominator // gcd(den, F(x).denominator)
    w = [int(F(x) * den) for x in v]
    g = 0
    for x in w:
        g = gcd(g, x)
    return tuple(x // g for x in w)


def partA(m):
    k, a, b, c, mu, _ = PARAMS[m]
    r = m - 2
    ell = max(F(m - 3) - k * b, F(0)) / (a - 1) if True else None
    ell = max((F(m - 3) - k * b) / (a - 1), F(m - 3) / (c[0] - 1))
    assert a >= 2 and c[0] >= 2, "need S >= 2|x_i| (Lemma 3.8)"
    assert 1 <= ell < r
    tol = max(F(0), (2 * ell - r) / (ell * ell + r + 1))
    assert tol < mu
    return ell, tol


def build(m):
    """Coordinates z = (L1..Ld, H1..Hk). Returns d, k, base constraints, f-rows."""
    k, a, b, c, mu, _ = PARAMS[m]
    d = m - k
    n = m
    base = []
    for i in range(d - 1):                 # L_i - L_{i+1} >= 0
        r = [F(0)] * n; r[i] = F(1); r[i + 1] = F(-1); base.append(r)
    r = [F(0)] * n; r[d - 1] = F(1); base.append(r)   # L_d >= 0
    for i in range(k - 1):
        r = [F(0)] * n; r[d + i] = F(1); r[d + i + 1] = F(-1); base.append(r)
    r = [F(0)] * n; r[d + k - 1] = F(1); base.append(r)  # H_k >= 0
    f = []
    f0 = [F(0)] * n; f0[0] = a
    for i in range(k):
        f0[d + i] = b
    f.append(f0)
    for j in range(1, k + 1):
        fj = [F(0)] * n
        for i in range(j):
            fj[d + i] = c[j - 1]
        f.append(fj)
    hc1 = [F(1)] * n; hc1[d - 1] -= 2      # sum z - 2 L_d
    hc2 = [F(1)] * n; hc2[d + k - 1] -= 2  # sum z - 2 H_k
    return d, k, base, f, hc1, hc2


def rays_of(rows, n):
    out = set()
    for S in combinations(range(len(rows)), n - 1):
        v = kernel([rows[i] for i in S], n)
        if not any(v):
            continue
        for s in (1, -1):
            w = [s * x for x in v]
            if all(sum(x * y for x, y in zip(r, w)) >= 0 for r in rows):
                out.add(prim(w))
    return sorted(out)


def partB(m):
    k, a, b, c, mu, _ = PARAMS[m]
    d, k, base, f, hc1, hc2 = build(m)
    n = m
    p, q = mu.numerator, mu.denominator
    s = SCALE[m]
    Mm = MAT[m]
    # positive definiteness of mu s I +/- M (leading principal minors)
    for sign in (1, -1):
        A = [[mu * s * (i == j) + sign * Mm[i][j] for j in range(len(Mm))] for i in range(len(Mm))]
        for t in range(1, len(Mm) + 1):
            assert det([row[:t] for row in A[:t]]) > 0
    idx = {('L%d' % (i + 1)): i for i in range(d)}
    idx.update({('H%d' % (i + 1)): d + i for i in range(k)})
    zs = [idx[nm] for nm in ZSTAR[m]]
    minima, counts = [], []
    for j in range(k + 1):
        rows = list(base)
        for i in range(k + 1):
            if i != j:
                rows.append([x - y for x, y in zip(f[j], f[i])])
        rows.append([x - y for x, y in zip(f[j], hc1)])
        rows.append([x - y for x, y in zip(f[j], hc2)])
        R = rays_of(rows, n)
        counts.append(len(R))
        best = None
        for z in R:
            L, H = z[:d], z[d:]
            for w in R:
                Lw, Hw = w[:d], w[d:]
                if j == 0:
                    D = L[0] * Lw[0] - sum(L[i] * Lw[i] for i in range(1, d)) + \
                        sum(H[i] * Hw[k - 1 - i] for i in range(k))
                    zz = [z[i] for i in zs]; ww = [w[i] for i in zs]
                    G = s * D + sum(zz[u] * Mm[u][v] * ww[v] for u in range(len(zs)) for v in range(len(zs)))
                else:
                    D = -sum(L[i] * Lw[i] for i in range(d)) + \
                        sum(H[i] * Hw[j - 1 - i] for i in range(j)) - \
                        sum(H[i] * Hw[i] for i in range(j, k))
                    G = q * D + p * sum(x * y for x, y in zip(z, w))
                best = G if best is None else min(best, G)
        assert best >= 0, (m, j, best)
        minima.append(best)
    return counts, minima


def partC():
    out = {}
    for n, mu in ((11, F(401, 10000)), (12, F(3, 100)), (13, F(3, 100)), (14, F(3, 100))):
        lhs = (1 + (n + 1) * mu) ** 2
        rhs = F(2 * n, n - 1)
        assert lhs < rhs
        p, q = mu.numerator, mu.denominator
        out[n] = 2 * n * q * q - (n - 1) * (q + (n + 1) * p) ** 2
    return out


def sites(m):
    import itertools
    k, a, b, c, mu, N = PARAMS[m]
    d = m - k
    V = []
    for s in itertools.product((-1, 1), repeat=m):
        if eval('*'.join(map(str, s))) == 1:
            V.append([float(x) for x in s])
    hubs = list(range(d, m))
    for leaf in range(d):
        for sg in itertools.product((-1, 1), repeat=k + 1):
            v = [0.0] * m
            v[leaf] = sg[0] * float(a)
            for t, h in enumerate(hubs):
                v[h] = sg[t + 1] * float(b)
            V.append(v)
    for j in range(1, k + 1):
        for S in itertools.combinations(hubs, j):
            for sg in itertools.product((-1, 1), repeat=j):
                v = [0.0] * m
                for t, h in enumerate(S):
                    v[h] = sg[t] * float(c[j - 1])
                V.append(v)
    assert len(V) == N, (len(V), N)
    return V


def partD(m, starts=60, seed=1):
    import numpy as np
    from scipy.optimize import minimize
    rng = np.random.default_rng(seed)
    V = np.array(sites(m))
    k, a, b, c, mu, N = PARAMS[m]
    d = m - k
    reps = {'halfcube': [1.0] * m}
    sp = [0.0] * m; sp[0] = float(a)
    for h in range(d, m):
        sp[h] = float(b)
    reps['spoke'] = sp
    for j in range(1, k + 1):
        hv = [0.0] * m
        for h in range(d, d + j):
            hv[h] = float(c[j - 1])
        reps['hub%d' % j] = hv
    worst = {}
    for name, v in reps.items():
        v = np.array(v)
        A = v[None, :] - V
        A = A[np.linalg.norm(A, axis=1) > 1e-12]
        best = 1.0
        for _ in range(starts):
            # random point of the cone: v plus noise, pushed in by LP-free retries
            def obj(X):
                x, y = X[:m], X[m:]
                return x @ y
            cons = [{'type': 'ineq', 'fun': lambda X: A @ X[:m]},
                    {'type': 'ineq', 'fun': lambda X: A @ X[m:]},
                    {'type': 'eq', 'fun': lambda X: X[:m] @ X[:m] - 1},
                    {'type': 'eq', 'fun': lambda X: X[m:] @ X[m:] - 1}]
            x0 = v / np.linalg.norm(v) + 0.6 * rng.standard_normal(m) / np.sqrt(m)
            y0 = v / np.linalg.norm(v) + 0.6 * rng.standard_normal(m) / np.sqrt(m)
            res = minimize(obj, np.concatenate([x0, y0]), constraints=cons, method='SLSQP',
                           options={'maxiter': 500, 'ftol': 1e-12})
            X = res.x
            x, y = X[:m], X[m:]
            if np.min(A @ x) > -1e-9 and np.min(A @ y) > -1e-9:
                val = (x @ y) / (np.linalg.norm(x) * np.linalg.norm(y))
                best = min(best, val)
        worst[name] = best
    return worst


def main():
    numeric = '--numeric' in sys.argv
    for m in (10, 11, 12):
        ell, tol = partA(m)
        counts, minima = partB(m)
        print(f"m={m}: |V|={PARAMS[m][5]} half-cube ell={ell} tol={tol} < mu={PARAMS[m][4]}; "
              f"rays={counts} (paper {PAPER_RAYS[m]}); G minima={minima} (paper {PAPER_MINIMA[m]})", flush=True)
        if numeric:
            print(f"   numeric worst normalized inner products by cone family: {partD(m)}  (need >= -{float(PARAMS[m][4])})", flush=True)
    print("reduction margins D(n,p,q):", partC())
    print("PASS: K(10,401/10000)<=550, K(11,3/100)<=1104, K(12,3/100)<=2136 => b(11)<=551, b(12)<=1105, b(13)<=2137")


if __name__ == '__main__':
    main()
