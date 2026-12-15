#!/usr/bin/env python3
"""Checks, in exact arithmetic, that the Gram matrix in each certificate is the lattice described
in the paper.  Run from the package root:  python3 verify/construct_check.py
Standard library only."""
import json
from fractions import Fraction as F

def certG(name):
    d = json.load(open('data/' + name + '_orbit_cert.json'))
    return [[F(int(x), int(d['G_den'])) for x in r] for r in d['G_num']]

def gram(B, w):          # rows of B are vectors in R^n, metric diag(w)
    return [[sum(w[k] * a[k] * b[k] for k in range(len(w))) for b in B] for a in B]

def hnf_rows(V):         # row Hermite normal form of an integer matrix (rows span a lattice)
    A = [r[:] for r in V]; m = len(A[0]); out = []; col = 0
    while A and col < m:
        A = [r for r in A if any(r)]
        piv = [r for r in A if r[col] != 0]
        if not piv: col += 1; continue
        while len([r for r in A if r[col] != 0]) > 1:
            piv = sorted([r for r in A if r[col] != 0], key=lambda r: abs(r[col]))
            p = piv[0]
            for r in piv[1:]:
                q = r[col] // p[col]
                for k in range(m): r[k] -= q * p[k]
        p = [r for r in A if r[col] != 0][0]
        if p[col] < 0: p[:] = [-x for x in p]
        out.append(p); A.remove(p); col += 1
    for i, p in enumerate(out):                      # reduce entries above pivots
        c = next(k for k in range(m) if p[k]); 
        for j in range(i):
            q = out[j][c] // p[c]
            out[j] = [a - q * b for a, b in zip(out[j], p)]
    return out

# L_{n,m}(c): Z^n + Z*(1/m)(1,...,1), metric I + cJ; basis e_1..e_{n-1}, (1/m)1
def Lnm(n, m, c):
    B = [[F(int(i == j)) for j in range(n)] for i in range(n - 1)] + [[F(1, m)] * n]
    M = lambda a, b: sum(x * y for x, y in zip(a, b)) + c * sum(a) * sum(b)
    return [[M(a, b) for b in B] for a in B]

ok = True
r = certG('d12_theta_L12_5_S12') == Lnm(12, 5, F(79, 100)); ok &= r
print('Theta_12 lattice = L_{12,5}(79/100):', r)
r = certG('d15_theta_L15_7_S15') == Lnm(15, 7, F(1, 2)); ok &= r
print('Theta_15 lattice = L_{15,7}(1/2):', r)

# Theta_11: Z^10 + Z*(1/6)(1^10, 3) in R^11 with quadratic form
#   Q(x) = sum_{i<=10} x_i^2 + b x_11^2 + c1 (sum_{i<=10} x_i)^2 + 2 c12 (sum_{i<=10} x_i) x_11
n = 11; b, c1, c12 = F(321, 250), F(36, 125), F(2, 125)
def Q(u, v):
    su, sv = sum(u[:10]), sum(v[:10])
    return sum(u[i] * v[i] for i in range(10)) + b * u[10] * v[10] + c1 * su * sv + c12 * (su * v[10] + sv * u[10])
E = lambda i: [F(int(k == i)) for k in range(n)]
B = [E(i) for i in range(9)] + [E(10)] + [[F(1, 6)] * 10 + [F(3, 6)]]
r = certG('d11_theta_L11_m6r3_S10xS1') == [[Q(x, y) for y in B] for x in B]; ok &= r
print('Theta_11 lattice = Z^10 + Z(1/6)(1^10,3) with the stated form (basis e1..e9, e11, glue):', r)
# that basis spans the same lattice as e1..e11 and the glue: e10 = 6g - (e1+..+e9) - 3 e11
g = [F(1, 6)] * 10 + [F(3, 6)]
e10 = [6 * g[k] - sum(E(i)[k] for i in range(9)) - 3 * E(10)[k] for k in range(n)]
r = e10 == E(9); ok &= r
print('   basis spans Z^10 + Z*glue:', r)

# gamma_13: L = A_14 + Z v0 in R^15 (Coxeter lattice A_14^5), v0 = (1/15)(3^12, (-12)^3);
# project orthogonally to v0, then use the metric diag(1^12, (13/8)^3).
m = 15
v0 = [F(3, 15)] * 12 + [F(-12, 15)] * 3
roots = [[F(int(k == i)) - F(int(k == i + 1)) for k in range(m)] for i in range(m - 1)]
# (a) {v0, e_1-e_2, ..., e_13-e_14} (0-based e_k) is a basis of A_14 + Z v0
big = lambda V: [[int(15 * x) for x in v] for v in V]
r = hnf_rows(big(roots + [v0])) == hnf_rows(big([v0] + roots[1:14])); ok &= r
print('gamma_13: {v0, e1-e2..e13-e14} spans A_14 + Z v0:', r)
v0sq = sum(x * x for x in v0)
P = [[u[k] - sum(a * c for a, c in zip(u, v0)) / v0sq * v0[k] for k in range(m)] for u in roots[1:14]]
w = [F(1)] * 12 + [F(13, 8)] * 3
r = certG('d13_gamma_projA14r3_S12xS3') == gram(P, w); ok &= r
print('gamma_13 lattice = projection of A_14 + Z v0 along v0, metric diag(1^12,(13/8)^3):', r)
print('ALL OK' if ok else 'MISMATCH')
