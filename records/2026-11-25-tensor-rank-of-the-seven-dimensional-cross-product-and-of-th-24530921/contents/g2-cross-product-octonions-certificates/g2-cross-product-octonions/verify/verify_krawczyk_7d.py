"""Row 27: independent rigorous re-check of the real rank-19 decomposition of the 7D cross product.

Only x0 (exact dyadic rationals) and the list of active columns are taken from the certificate.
Everything else (target tensor, F, Jacobian, approximate inverse Y, all bounds) is recomputed here.
Rigorous part uses exact integer arithmetic; numpy is used ONLY to compute a floating approximate inverse Y,
which is then rounded to dyadic rationals and treated as an exact matrix.

Krawczyk / Moore theorem used (inf-norm, box X = x0 + [-r,r]^n in the active variables):
  If  ||Y F(x0)|| + kappa * r < r  with  kappa >= sup_{xi in X} ||I - Y J(xi)||,
  then F has a unique zero in X (and Y is nonsingular).   [Krawczyk 1969; Moore 1977; Rump 1983]
Here J(xi)-J(x0) is bounded entrywise; F is trilinear so each Jacobian entry is a product of two variables.
"""
import json, sys, os, time
from fractions import Fraction
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import algebras as A

import os as _os
CERT = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), "..", "data", "oct7d_real_R19_cert.json")
d = json.load(open(CERT))
R, n = d["rank"], 7
S = d["exact_x0_scale_pow2"]
num = d["x0_numerators"]
act = d["active_cols"]
assert len(num) == 3 * R * n == d["Nvar"] and len(act) == 343 and len(set(act)) == 343
T = A.cross7_from_oct(A.octonions_fano())


def layouts():
    # (name, function var-index -> (factor, r, i))
    yield "blocks[A|B|C], term-major", lambda v: (v // (R * n), (v % (R * n)) // n, v % n)
    yield "per-term [a|b|c]", lambda v: ((v % (3 * n)) // n, v // (3 * n), v % n)
    yield "blocks, coord-major", lambda v: (v // (R * n), v % R, (v % (R * n)) // R)


def residual(loc):
    X = [[[0] * n for _ in range(R)] for _ in range(3)]
    for v, q in enumerate(num):
        f, r, i = loc(v)
        X[f][r][i] = q
    # integer residual scaled by 2^(3S)
    F = {}
    for i in range(n):
        for j in range(n):
            for k in range(n):
                s = sum(X[0][r][i] * X[1][r][j] * X[2][r][k] for r in range(R))
                F[(i, j, k)] = s - T.get((i, j, k), 0) * (1 << (3 * S))
    return X, F


best = None
for name, loc in layouts():
    X, F = residual(loc)
    m = max(abs(v) for v in F.values()) / 2 ** (3 * S)
    print(f"layout {name}: ||F(x0)||_inf = {m:.3e}")
    if best is None or m < best[0]:
        best = (m, name, loc, X, F)
m, name, loc, X, F = best
print("using layout:", name)
assert m < 1e-9

eqs = [(i, j, k) for i in range(n) for j in range(n) for k in range(n)]
N = len(eqs)


def jac_entry_int(e, v, Xv):
    """d F_e / d var_v at X (integers scaled 2^S); returns integer scaled by 2^(2S)."""
    i, j, k = e
    f, r, t = loc(v)
    if f == 0:
        return Xv[1][r][j] * Xv[2][r][k] if t == i else 0
    if f == 1:
        return Xv[0][r][i] * Xv[2][r][k] if t == j else 0
    return Xv[0][r][i] * Xv[1][r][j] if t == k else 0


t0 = time.time()
Jint = [[jac_entry_int(e, v, X) for v in act] for e in eqs]   # exact J * 2^(2S)
Jf = np.array([[float(x) / 2 ** (2 * S) for x in row] for row in Jint])
sv = np.linalg.svd(Jf, compute_uv=False)
print(f"J(x0) active 343x343: smin={sv[-1]:.3e} smax={sv[0]:.3e}")
Yf = np.linalg.inv(Jf)
YS = 40
Yint = [[int(round(x * 2 ** YS)) for x in row] for row in Yf]  # exact Y = Yint / 2^YS

# delta = ||Y F(x0)||_inf exactly
Fvec = [F[e] for e in eqs]  # scaled 2^(3S)
YF = [sum(y * f for y, f in zip(row, Fvec)) for row in Yint]
delta = Fraction(max(abs(x) for x in YF), 2 ** (YS + 3 * S))
normY = Fraction(max(sum(abs(y) for y in row) for row in Yint), 2 ** YS)
print(f"delta = ||Y F(x0)||_inf <= {float(delta):.4e};  ||Y||_inf = {float(normY):.4f}")

# E0 = ||I - Y J(x0)||_inf exactly (integer matmul)
Jcols = list(zip(*Jint))
E0num = 0
scale = 2 ** (YS + 2 * S)
for a, row in enumerate(Yint):
    s_row = 0
    for b, col in enumerate(Jcols):
        p = sum(y * jv for y, jv in zip(row, col) if jv)
        if a == b:
            p -= scale
        s_row += abs(p)
    E0num = max(E0num, s_row)
E0 = Fraction(E0num, scale)
print(f"E0 = ||I - Y J(x0)||_inf = {float(E0):.4e}   (exact integer matmul, {time.time()-t0:.0f}s)")

# Lipschitz-type bound: for xi in X = x0 + [-r,r] (inactive vars fixed exactly at x0),
# |J_ev(xi) - J_ev(x0)| <= (|p0| + |q0|) r + r^2 where J_ev = p*q (two variables). Row sums:
Mx = Fraction(max(abs(q) for q in num), 2 ** S)
# each equation has 3R = 57 nonzero Jacobian entries in the full variable set (at most that many active)
for r in [Fraction(1, 10 ** 8), Fraction(1, 10 ** 9), Fraction(1, 10 ** 10)]:
    rowD = 0
    for e in eqs:
        i, j, k = e
        s = Fraction(0)
        for v in act:
            f, rr, t = loc(v)
            if f == 0 and t == i:
                p, q = X[1][rr][j], X[2][rr][k]
            elif f == 1 and t == j:
                p, q = X[0][rr][i], X[2][rr][k]
            elif f == 2 and t == k:
                p, q = X[0][rr][i], X[1][rr][j]
            else:
                continue
            s += Fraction(abs(p) + abs(q), 2 ** S) * r + r * r
        rowD = max(rowD, s)
    kappa = E0 + normY * rowD
    ok = delta + kappa * r < r
    print(f"r={float(r):.0e}: kappa <= {float(kappa):.4e};  delta + kappa*r = {float(delta + kappa*r):.4e} < r ? {ok}")
print("Max |x0| =", float(Mx))
