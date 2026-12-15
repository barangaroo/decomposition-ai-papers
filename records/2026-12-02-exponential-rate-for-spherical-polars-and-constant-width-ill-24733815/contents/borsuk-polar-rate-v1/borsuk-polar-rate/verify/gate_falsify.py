#!/usr/bin/env python3
"""Floating-point falsification test of the geometric chain in Theorem 2
(not a proof). For random finite F with pairwise inner products >= 1/2 it
checks:
  (i)  <f,u> >= sqrt(m) for the nearest point hu of conv F,
  (ii) the lifted generators (v_f, h(p_f)) are pairwise nonnegative,
  (iii) for random eta with |Pi_C eta|^2 <= q and |z| <= 1/2:
        min(H(theta), H(-theta)) <= T_z = sqrt(X/(1-z^2) - 1),
  (iv) the pairing threshold: min(H(theta),H(-theta)) <= sqrt(tau(r)) for
        the latitude r of the theta-maximizer (tau found by float bisection
        with the same closed form as the exact verifier, then slightly
        enlarged), for every random theta.
"""
import numpy as np
from scipy.optimize import nnls, minimize

rng = np.random.default_rng(12345)
m = 0.49999999
q = 0.356
X = 1.38819
k = 0.913


def hfun(p):
    hk = (1 - k) / 0.205
    return np.where(p <= k, (1 - p) / 0.205, hk + (0.205 - hk) * (p - k) / (1 - k))


def pair_val(r, tau):
    a = r * r / m - 1
    b = 1 / m - 1
    if a <= tau:
        return -1.0
    V2 = (a - tau) / (1 + a); W2 = (b - tau) / (1 + b)
    g = (1 - tau) / (1 + tau)
    R2 = g * g * (1 - V2) + V2
    if V2 <= W2 * R2:
        return np.sqrt(R2)
    return g * np.sqrt((1 - V2) * (1 - W2)) + np.sqrt(V2 * W2)


def tau_of(r):
    lo, hi = 0.0, 1.0
    for _ in range(60):
        mid = (lo + hi) / 2
        if pair_val(r, mid) < m:
            hi = mid
        else:
            lo = mid
    return hi


def sample_F(n, N, radius_deg):
    c = rng.normal(size=n); c /= np.linalg.norm(c)
    pts = []
    tries = 0
    while len(pts) < N and tries < 200000:
        tries += 1
        x = rng.normal(size=n); x -= x.dot(c) * c; x /= np.linalg.norm(x)
        ang = np.radians(radius_deg) * rng.uniform() ** (1.0 / (n - 1))
        f = np.cos(ang) * c + np.sin(ang) * x
        if all(f.dot(g) >= 0.5 for g in pts):
            pts.append(f)
    return np.array(pts)


def nearest(F):
    N = len(F)
    G = F @ F.T
    res = minimize(lambda l: l @ G @ l, np.ones(N) / N, jac=lambda l: 2 * G @ l,
                   bounds=[(0, 1)] * N,
                   constraints=[{"type": "eq", "fun": lambda l: l.sum() - 1}],
                   method="SLSQP", options={"ftol": 1e-15, "maxiter": 1000})
    y = res.x @ F
    return y / np.linalg.norm(y), np.linalg.norm(y)


viol = {"i": 0, "ii": 0, "iii": 0, "iv": 0}
counts = {"sets": 0, "E_events": 0, "thetas": 0}
worst_iii = -9; worst_iv = -9
for trial in range(120):
    n = int(rng.integers(4, 9))
    N = int(rng.integers(n + 2, 4 * n))
    F = sample_F(n, N, radius_deg=rng.choice([30.0, 45.0, 60.0]))
    if len(F) < 3:
        continue
    counts["sets"] += 1
    u, hn = nearest(F)
    cu = F @ u
    if cu.min() < np.sqrt(m) - 1e-7:
        viol["i"] += 1
    # basis of u-perp
    Q, _ = np.linalg.qr(np.column_stack([u, rng.normal(size=(n, n - 1))]))
    B = Q[:, 1:]
    Vt = (F / cu[:, None] - u) @ B           # coordinates in u-perp
    p = np.sqrt(m) / cu
    p = np.clip(p, 0.70711, 1.0)
    hv = hfun(p)
    Gen = np.column_stack([Vt, hv])          # rows are lifted generators
    Gram = Gen @ Gen.T
    if Gram.min() < -1e-9:
        viol["ii"] += 1
    taus = np.array([tau_of(r) for r in p])
    for _ in range(400):
        eta = rng.normal(size=n); eta /= np.linalg.norm(eta)
        lam, _ = nnls(Gen.T, eta)
        proj = Gen.T @ lam
        z = eta[-1]
        th = eta[:-1] / np.linalg.norm(eta[:-1])
        sup = Vt @ th; supm = Vt @ (-th)
        Hp, Hm = sup.max(), supm.max()
        # (iv) pairing threshold for theta maximizer (and symmetric)
        counts["thetas"] += 1
        i = int(sup.argmax())
        val = min(Hp, Hm) - np.sqrt(taus[i]) * (1 + 1e-9)
        worst_iv = max(worst_iv, val)
        if val > 1e-9:
            viol["iv"] += 1
        if proj @ proj <= q and abs(z) <= 0.5:
            counts["E_events"] += 1
            T = np.sqrt(X / (1 - z * z) - 1)
            val = min(Hp, Hm) - T
            worst_iii = max(worst_iii, val)
            if val > 1e-9:
                viol["iii"] += 1
print("counts", counts)
print("violations", viol)
print("worst (iii) slack min(H,H-)-T_z =", worst_iii)
print("worst (iv)  slack min(H,H-)-sqrt(tau) =", worst_iv)
