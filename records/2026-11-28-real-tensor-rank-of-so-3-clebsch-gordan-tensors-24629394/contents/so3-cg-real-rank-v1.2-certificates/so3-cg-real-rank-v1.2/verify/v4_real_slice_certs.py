"""Rows 12 & 13 lower-bound certificates, re-derived on MY OWN exact model (so3poly.py), not the
project's tensors.  For a channel with output A_d and slice M(c) (c in A_d^*, real), I compute all
k x k minors (row 12: 2x2 minors) or 4x4 Pfaffians (row 13, skew slices), solve EXACTLY for the
so(3)-invariant quadratic form in their linear span, and check it is definite by exact LDL^T.
Definite => no nonzero real c makes all those minors vanish => min real slice rank >= 2 (row 12) / >= 4 (row 13)."""
import os as _os
_DATA = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), "..", "data")
import sys, time
from fractions import Fraction as F
from itertools import combinations
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from so3poly import *

def quad_from_bilinear_products(terms, n3):
    """terms: list of (coef, vecA, vecB) meaning coef*(c.vecA)*(c.vecB) -> symmetric matrix"""
    Q = [[F(0)] * n3 for _ in range(n3)]
    for s, a, b in terms:
        for i in range(n3):
            if a[i] == 0: continue
            for j in range(n3):
                if b[j] == 0: continue
                v = s * a[i] * b[j] / 2; Q[i][j] += v; Q[j][i] += v
    return Q

def invariant_definite_in_span(Qs, l3):
    n3 = 2 * l3 + 1; Ls = [Lmat(ax, l3) for ax in range(3)]
    # unknown lambda_m ; constraint sum_m lambda_m (L Q_m + Q_m L^T) = 0
    rows = []
    for L in Ls:
        cons = []
        for Q in Qs:
            LQ = [[sum(L[i][k] * Q[k][j] for k in range(n3)) for j in range(n3)] for i in range(n3)]
            cons.append([LQ[i][j] + LQ[j][i] for i in range(n3) for j in range(i, n3)])
        for e in range(len(cons[0])):
            rows.append([cons[m][e] for m in range(len(Qs))])
    ns = nullspace(rows, len(Qs))
    for v in ns:
        Q = [[sum(v[m] * Qs[m][i][j] for m in range(len(Qs))) for j in range(n3)] for i in range(n3)]
        if any(x != 0 for r in Q for x in r):
            piv = ldl_signs(Q)
            definite = piv is not None and (all(p > 0 for p in piv) or all(p < 0 for p in piv))
            return Q, piv, definite, len(ns)
    return None, None, False, len(ns)

def row12(l1, l2):
    t = time.time(); d = l1 + l2; T = stretched(l1, l2)
    eq = check_equivariant(T, l1, l2, d); nz = nonzero(T)
    n1, n2, n3 = 2*l1+1, 2*l2+1, 2*d+1
    Qs = []
    for i1, i2 in combinations(range(n1), 2):
        for j1, j2 in combinations(range(n2), 2):
            Qs.append(quad_from_bilinear_products([(F(1), T[i1][j1], T[i2][j2]), (F(-1), T[i1][j2], T[i2][j1])], n3))
    Q, piv, definite, dimns = invariant_definite_in_span(Qs, d)
    print(f"row12 ({l1},{l2}->{d}): my model so(3)-equivariant={eq}, nonzero={nz}; #2x2 minors={len(Qs)}; "
          f"invariant combos found={dimns}; invariant form definite={definite}  [{time.time()-t:.1f}s]", flush=True)
    return eq and nz and definite

def pf4(M, a, b, c, d):
    # Pf of 4x4 principal skew submatrix as list of (coef, vecA, vecB) with M entries linear in c
    return [(F(1), M[a][b], M[c][d]), (F(-1), M[a][c], M[b][d]), (F(1), M[a][d], M[b][c])]

def row13():
    t = time.time(); l = 3; T = bracket(3, 3); d = 5
    eq = check_equivariant(T, 3, 3, 5); nz = nonzero(T)
    skew = all(T[i][j] == [-x for x in T[j][i]] for i in range(7) for j in range(7))
    Qs = [quad_from_bilinear_products(pf4(T, *q), 11) for q in combinations(range(7), 4)]
    Q, piv, definite, dimns = invariant_definite_in_span(Qs, 5)
    print(f"row13 (3,3->5) bracket model: equivariant={eq}, nonzero={nz}, skew={skew}; #4x4 Pfaffians={len(Qs)}; "
          f"invariant combos={dimns}; invariant form definite={definite}  [{time.time()-t:.1f}s]", flush=True)
    # complex side sanity: there is a complex slice of rank 2 (highest weight); real slice of rank exactly 4 exists:
    import random
    best = None
    for i in range(11):
        c = [F(0)] * 11; c[i] = F(1)
        M = [[sum(c[k] * T[a][b][k] for k in range(11)) for b in range(7)] for a in range(7)]
        r = rank(M); best = r if best is None else min(best, r)
    print(f"   min rank over the 11 real coordinate slices of my model = {best} (so min real slice rank is exactly 4 if this is 4)")
    return eq and nz and skew and definite

def their_identity():
    """also check the project's 7-term identity on THEIR integer tensor (cg_3_3_5.json)"""
    import json
    d = json.load(open(_os.path.join(_DATA, "discovery", "tensors", "cg_3_3_5.json")))
    T = [[[F(0)] * 11 for _ in range(7)] for _ in range(7)]
    for i, j, k, v in d["entries"]: T[i][j][k] = F(v)
    terms = [(-F(1, 315), (0, 1, 3, 4)), (F(1, 126), (0, 1, 5, 6)), (F(1, 315), (0, 2, 3, 5)), (F(1, 315), (0, 2, 4, 6)),
             (F(1, 315), (1, 2, 3, 6)), (-F(1, 210), (1, 2, 4, 5)), (F(1, 315), (3, 4, 5, 6))]
    Q = [[F(0)] * 11 for _ in range(11)]
    for s, q in terms:
        Qq = quad_from_bilinear_products(pf4(T, *q), 11)
        for i in range(11):
            for j in range(11): Q[i][j] += s * Qq[i][j]
    D2 = [126, 315, 70, 105, 15, 1, 15, 105, 70, 315, 126]
    target = [[(F(1, D2[i]) if i == j else F(0)) for j in range(11)] for i in range(11)]
    print(f"project's 7-term Pfaffian identity on their T_Z: holds exactly = {Q == target}")
    return Q == target

ok = True
for l1, l2 in ((1, 1), (1, 2), (2, 2), (1, 3), (2, 3), (1, 4), (3, 3)):
    ok &= row12(l1, l2)
ok &= row13()
ok &= their_identity()
print("ALL CERTIFICATES PASS" if ok else "SOME CERTIFICATE FAILED")
