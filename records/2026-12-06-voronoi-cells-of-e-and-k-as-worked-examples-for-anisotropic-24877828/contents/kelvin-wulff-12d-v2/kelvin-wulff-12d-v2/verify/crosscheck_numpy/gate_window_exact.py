#!/usr/bin/env python3
"""Clean-room gate check of the 12D quartic Wulff convexity window.

Written by the gate referee without reading the lab's verifiers.

Phi_eps(x) = |x| (1 + eps * H4(x/|x|)),  H4(u) = sum u_i^4 - 3/(n+2),  n = 12.

Checks
  1. The full Hessian formula (derived by hand below) against central finite
     differences at random points (float sanity), and exactly at rational unit
     vectors: H u = 0 and v^T H v = 1 + eps*Q(u,v) for unit v orthogonal to u.
  2. The range of Q(u,v) = 12 sum u_i^2 v_i^2 - 3 sum u_i^4 - 3/(n+2) over
     orthonormal pairs is [-3 - c, 9/2 - c] (proof in paper/ Lemma 1, numerical
     search here), with both endpoints attained at rational points.
  3. Resulting window eps in [-1/(9/2 - c), 1/(3 + c)] = [-7/30, 14/45] for n=12.
  4. The lab's exact Jensen witness values at eps = -7/15 and -4/15.
  5. Reparametrisation: with the phase-field (Karma) normalisation
     a(n) = 1 - 3e + 4e sum n_i^4 the window is |e| <= 1/15 in EVERY dimension.
"""
from fractions import Fraction as F
import math, random, sys
import numpy as np

n = 12
c = F(3, n + 2)
ok = True

def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name)
    ok &= bool(cond)

# ---------- Hessian (hand derivation) ----------
# Phi = r + eps*(P r^-3 - c r), P = sum x^4.
# Hess r = (I - x x^T / r^2)/r
# Hess(P r^-3) = diag(12 x^2) r^-3 + (4x^3)(-3 r^-5 x)^T + (-3 r^-5 x)(4x^3)^T + P(-3 r^-5 I + 15 r^-7 x x^T)
def hess_exact(x, r, eps):
    """x: list of Fractions, r: Fraction with r^2 = |x|^2."""
    P = sum(xi ** 4 for xi in x)
    H = [[F(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            hr = ((1 if i == j else 0) - x[i] * x[j] / r ** 2) / r
            hp = (12 * x[i] ** 2 / r ** 3 if i == j else 0)
            hp += -12 * x[i] ** 3 * x[j] / r ** 5 - 12 * x[j] ** 3 * x[i] / r ** 5
            hp += P * ((-3 / r ** 5 if i == j else 0) + 15 * x[i] * x[j] / r ** 7)
            H[i][j] = hr + eps * (hp - c * hr)
    return H

def phi_float(x, eps):
    r = np.linalg.norm(x)
    return r + eps * ((x ** 4).sum() / r ** 3 - float(c) * r)

def hess_float_formula(x, eps):
    r = np.linalg.norm(x); P = (x ** 4).sum()
    I = np.eye(n)
    hr = (I - np.outer(x, x) / r ** 2) / r
    hp = np.diag(12 * x ** 2) / r ** 3 - 12 * np.outer(x ** 3, x) / r ** 5 - 12 * np.outer(x, x ** 3) / r ** 5
    hp += P * (-3 * I / r ** 5 + 15 * np.outer(x, x) / r ** 7)
    return hr + eps * (hp - float(c) * hr)

rng = np.random.default_rng(12345)
maxerr = 0.0
for _ in range(20):
    x = rng.normal(size=n); eps = rng.uniform(-0.5, 0.5); h = 1e-4
    Hn = np.zeros((n, n))
    for i in range(n):
        for j in range(n):
            ei = np.zeros(n); ej = np.zeros(n); ei[i] = h; ej[j] = h
            Hn[i, j] = (phi_float(x + ei + ej, eps) - phi_float(x + ei - ej, eps)
                        - phi_float(x - ei + ej, eps) + phi_float(x - ei - ej, eps)) / (4 * h * h)
    maxerr = max(maxerr, np.abs(Hn - hess_float_formula(x, eps)).max())
check(f"Hessian formula vs finite differences (max abs err {maxerr:.2e})", maxerr < 1e-5)

# rational orthonormal frames via Cayley transform of a rational skew matrix
def mat_inv(A):
    m = len(A); M = [row[:] + [F(int(i == j)) for j in range(m)] for i, row in enumerate(A)]
    for col in range(m):
        piv = next(r for r in range(col, m) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]; M[col] = [v / pv for v in M[col]]
        for r in range(m):
            if r != col and M[r][col] != 0:
                f = M[r][col]; M[r] = [a - f * b for a, b in zip(M[r], M[col])]
    return [row[m:] for row in M]

def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]

def cayley(seed):
    rnd = random.Random(seed)
    S = [[F(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            v = F(rnd.randint(-3, 3), rnd.randint(1, 4)); S[i][j] = v; S[j][i] = -v
    I = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    A = [[I[i][j] - S[i][j] for j in range(n)] for i in range(n)]
    B = [[I[i][j] + S[i][j] for j in range(n)] for i in range(n)]
    return matmul(A, mat_inv(B))  # orthogonal, rational

def Q(u, v):
    return 12 * sum(a * a * b * b for a, b in zip(u, v)) - 3 * sum(a ** 4 for a in u) - c

exact_ok = True
for seed in range(3):
    O = cayley(seed)
    OT = [list(col) for col in zip(*O)]
    assert all(sum(OT[i][k] * OT[j][k] for k in range(n)) == (1 if i == j else 0) for i in range(n) for j in range(n))
    u, v = OT[0], OT[1]
    for eps in (F(-7, 30), F(14, 45), F(1, 7), F(-4, 15)):
        H = hess_exact(u, F(1), eps)
        Hu = [sum(H[i][j] * u[j] for j in range(n)) for i in range(n)]
        vHv = sum(v[i] * H[i][j] * v[j] for i in range(n) for j in range(n))
        exact_ok &= all(z == 0 for z in Hu) and vHv == 1 + eps * Q(u, v)
check("exact: H(u) u = 0 and v^T H v = 1 + eps*Q(u,v) at rational orthonormal (u,v)", exact_ok)

# ---------- range of Q ----------
e = lambda i: [F(int(k == i)) for k in range(n)]
Qmin_pt = Q(e(0), e(1))
s = [F(0)] * n
# u=(1,1,0..)/sqrt2, v=(1,-1,0..)/sqrt2: Q is a polynomial in squares, so use p,q directly
p = [F(1, 2), F(1, 2)] + [F(0)] * (n - 2)
Qmax_pt = 12 * sum(a * b for a, b in zip(p, p)) - 3 * sum(a * a for a in p) - c
check(f"Q(e1,e2) = {Qmin_pt} = -3 - c = -45/14", Qmin_pt == -3 - c == F(-45, 14))
check(f"Q((e1+e2)/v2,(e1-e2)/v2) = {Qmax_pt} = 9/2 - c = 30/7", Qmax_pt == F(9, 2) - c == F(30, 7))

# numerical search on the Stiefel manifold for extremes of Q (sanity, not proof)
def Qf(u, v):
    return 12 * (u * u * v * v).sum() - 3 * (u ** 4).sum() - float(c)
best_hi, best_lo = -1e9, 1e9
for trial in range(4000):
    k = rng.integers(2, n + 1)
    M = np.zeros((n, 2)); M[:k] = rng.normal(size=(k, 2))
    for sign in (+1, -1):
        X = np.linalg.qr(M)[0]
        for it in range(200):
            u, v = X[:, 0], X[:, 1]
            gu = 24 * u * v * v - 12 * u ** 3; gv = 24 * v * u * u
            G = np.stack([gu, gv], 1) * sign
            X = np.linalg.qr(X + 0.05 * G)[0]
        val = Qf(X[:, 0], X[:, 1])
        best_hi = max(best_hi, val); best_lo = min(best_lo, val)
check(f"numerical max Q = {best_hi:.12f} <= 30/7 = {30/7:.12f}", best_hi <= 30 / 7 + 1e-9)
check(f"numerical min Q = {best_lo:.12f} >= -45/14 = {-45/14:.12f}", best_lo >= -45 / 14 - 1e-9)

lo, hi = -1 / (F(9, 2) - c), 1 / (3 + c)
check(f"window = [{lo}, {hi}]", (lo, hi) == (F(-7, 30), F(14, 45)))

# ---------- Jensen witnesses (lab's numbers, recomputed) ----------
def phi_exact(x, r, eps):
    return r * (1 + eps * (sum(F(t) ** 4 for t in x) / F(r) ** 4 - c))
M_ = [1200, 1260] + [0] * 10; Xp = [969, 1480] + [0] * 10; Xm = [1431, 1040] + [0] * 10
assert sum(t * t for t in M_) == 1740 ** 2 and sum(t * t for t in Xp) == 1769 ** 2 == sum(t * t for t in Xm)
assert [a + b for a, b in zip(Xp, Xm)] == [2 * t for t in M_]
for eps, claimed in ((F(-7, 15), F(4414207079441, 166075188270)), (F(-4, 15), F(1604143469137, 581263158945))):
    gap = phi_exact(M_, 1740, eps) - (phi_exact(Xp, 1769, eps) + phi_exact(Xm, 1769, eps)) / 2
    check(f"Jensen gap at eps={eps}: {gap} (lab claims {claimed})", gap == claimed and gap > 0)
for eps in (F(-7, 30), F(14, 45), F(0)):
    gap = phi_exact(M_, 1740, eps) - (phi_exact(Xp, 1769, eps) + phi_exact(Xm, 1769, eps)) / 2
    check(f"no Jensen violation at eps={eps} (gap {float(gap):.6f} <= 0)", gap <= 0)

# ---------- Karma normalisation: |e| <= 1/15 in every dimension ----------
allk = True
for nn in range(2, 41):
    cc = F(3, nn + 2)
    lo_n, hi_n = -1 / (F(9, 2) - cc), 1 / (3 + cc)
    # a = 1-3e+4e sum n^4 = (1-3e+4e cc) * (1 + d (sum n^4 - cc)),  d = 4e/(1-3e+4e cc)
    d = lambda e_: 4 * e_ / (1 - 3 * e_ + 4 * e_ * cc)
    allk &= d(F(1, 15)) == hi_n and d(F(-1, 15)) == lo_n
check("Karma form 1-3e+4e*sum n_i^4: window maps to |e| <= 1/15 for all n = 2..40", allk)
print("n=2 window:", -1 / (F(9, 2) - F(3, 4)), 1 / (3 + F(3, 4)), "(eps*H4 = (eps/4) cos 4theta, so |eps/4| <= 1/15)")
print("n=3 window:", -1 / (F(9, 2) - F(3, 5)), 1 / (3 + F(3, 5)))

print("\nOVERALL:", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
