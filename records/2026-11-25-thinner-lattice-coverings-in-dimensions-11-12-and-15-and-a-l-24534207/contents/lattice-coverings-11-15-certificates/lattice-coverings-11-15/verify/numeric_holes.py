"""Certificate-independent numerical sanity check of the covering radius.
Uses ONLY the Gram matrix (G_num/G_den) from the certificate. For many random starts:
  1. enumerate all lattice points within a big radius of the start (Fincke-Pohst, float),
  2. maximise f(x) = min_v |x - v|_G^2 by soft-min gradient ascent with annealing,
  3. snap: circumcentre of the n+1 nearest affinely independent points, re-evaluate exactly-ish by enumeration.
Reports max f found / claimed R^2 (a value > 1 + 1e-9 would refute the certificate's R_cov), plus
plain random sampling max.
"""
import json, sys, math
import numpy as np, warnings
warnings.filterwarnings("ignore")

path = sys.argv[1]; nstart = int(sys.argv[2]); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
D = json.load(open(path))
G = np.array(D['G_num'], float) / D['G_den']; n = G.shape[0]
R2c = D['claimed_metrics']['R_cov2_float']
L = np.linalg.cholesky(G)          # G = L L^T ; lattice vector with coords u is  L^T u
B = L.T                            # columns? point = B @ u  (|B u|^2 = u^T G u)
Binv = np.linalg.inv(B)
rng = np.random.default_rng(seed)

# Fincke-Pohst enumeration around centre y (in coordinate space) radius^2 r2 with Q = G
Lc = np.linalg.cholesky(G[::-1, ::-1])[::-1, ::-1]  # upper-triangular style: G = U^T U ?


def enum(cu, r2):
    # Q(u) = (u-c)^T G (u-c). Use R upper triangular with G = R^T R (R = chol^T)
    R = np.linalg.cholesky(G).T
    res = []
    u = np.zeros(n)

    def rec(i, rem):
        s = cu[i] - sum(R[i, j] * (u[j] - cu[j]) for j in range(i + 1, n)) / R[i, i]
        w = math.sqrt(max(rem, 0) ) / abs(R[i, i])
        for k in range(math.ceil(s - w), math.floor(s + w) + 1):
            u[i] = k
            t = (R[i, i] * (k - cu[i]) + sum(R[i, j] * (u[j] - cu[j]) for j in range(i + 1, n))) ** 2
            if t <= rem + 1e-12:
                if i == 0:
                    res.append(u.copy())
                else:
                    rec(i - 1, rem - t)
        u[i] = 0
    rec(n - 1, r2)
    r_ = np.array(res); assert np.isfinite(r_).all(); return r_


def nearest_d2(xpt, pts):
    d = pts - xpt
    return np.einsum('ij,ij->i', d, d)

best = 0.0; best_rand = 0.0
for s_ in range(nstart):
    cu = rng.random(n)
    x = B @ cu
    T = 0.05
    for rnd in range(5):
        xu = Binv @ x
        P = enum(xu, 2.6 * R2c) @ B.T
        if rnd == 0:
            best_rand = max(best_rand, nearest_d2(x, P).min())
        for it in range(120):
            d2 = nearest_d2(x, P)
            m = d2.min()
            w = np.exp(-(d2 - m) / T); w /= w.sum()
            g = 2 * ((x - P) * w[:, None]).sum(0)
            x = x + 0.02 * g
            T = max(T * 0.97, 2e-6)
    d2 = nearest_d2(x, P)
    order = np.argsort(d2)
    sel = [order[0]]
    for j in order[1:]:
        M = P[sel + [j]] - P[sel[0]]
        if np.linalg.matrix_rank(M[1:], tol=1e-8) == len(sel):
            sel.append(j)
        if len(sel) == n + 1: break
    if len(sel) == n + 1:
        S = P[sel]
        A = 2 * (S[1:] - S[0]); bb = (S[1:] ** 2).sum(1) - (S[0] ** 2).sum()
        try:
            c = np.linalg.solve(A, bb)
            if np.linalg.norm(c - x) < 0.2:
                Q = enum(Binv @ c, 1.5 * R2c) @ B.T
                if nearest_d2(c, Q).min() > d2.min(): x = c
        except np.linalg.LinAlgError:
            pass
    Q = enum(Binv @ x, 1.5 * R2c) @ B.T
    fx = nearest_d2(x, Q).min() if len(Q) else float('inf')
    best = max(best, fx)
print('cert', D['name'], 'n', n, 'starts', nstart)
print('claimed R^2 = %.12f' % R2c)
print('max random-sample d^2/R^2 = %.6f' % (best_rand / R2c))
print('max ascent  d^2/R^2       = %.9f' % (best / R2c))
print('REFUTED' if best > R2c * (1 + 1e-7) else 'consistent (no point farther than claimed R found)')
