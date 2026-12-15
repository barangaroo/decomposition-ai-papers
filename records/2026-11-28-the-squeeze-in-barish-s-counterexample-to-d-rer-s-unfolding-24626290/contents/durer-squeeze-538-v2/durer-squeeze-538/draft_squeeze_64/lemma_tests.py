"""Numerical tests of the draft lemmas on real unfoldings (decimal arithmetic, squeeze 2^-e).

T1  error law on a tilted cell: heights s*(x + y + 2^-16 tZ)  (the slope of the face BCD), cut edges with a subtree:
    |a|d| + eps^2 E(x)|  <=  c * s^2 * eps^2 |d| Lambda_x ;  the draft proves c <= 417, report the largest c seen.
T2  overlap step on the flat cell: for every x whose edge score stays negative with allowance beta = 2^-100
    (path-aware, actual subtree), the faces left and right of the cut edge x->p must overlap in the layout;
    same for forests with the hub witness and the faces (0,4,3), (3,14,15)."""
import os, sys
_HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(_HERE, "..", "verify"))
import sys, random
from fractions import Fraction as F
from decimal import Decimal, getcontext
import unfold as U
rows0 = list(U.rows); faces = U.faces; INT = U.INT
P = [(F(x, 2**168), F(y, 2**168)) for x, y, h in rows0]; Z = [F(h, 2**296) for x, y, h in rows0]
sub = lambda a, b: (a[0]-b[0], a[1]-b[1]); dot = lambda a, b: a[0]*b[0]+a[1]*b[1]; det = lambda a, b: a[0]*b[1]-a[1]*b[0]
l1 = lambda a: abs(a[0]) + abs(a[1])
left = {}
for fi, f in enumerate(faces):
    for i in range(3): left[(f[i], f[(i+1) % 3])] = fi
def grad(f):
    d1, d2 = sub(P[f[1]], P[f[0]]), sub(P[f[2]], P[f[0]]); h1, h2 = Z[f[1]]-Z[f[0]], Z[f[2]]-Z[f[0]]; D = det(d1, d2)
    return ((h1*d2[1]-h2*d1[1])/D, (h2*d1[0]-h1*d2[0])/D)
G = [grad(f) for f in faces]; K = {}
for z in INT:
    s_ = 0
    for fi, f in enumerate(faces):
        if z in f:
            w = f[(f.index(z)+1) % 3]; s_ += det(G[left[(w, z)]], G[fi])
    K[z] = s_/2
Dd = lambda q: Decimal(q.numerator) / Decimal(q.denominator)
def subtree_data(par, kids, x):
    """lists (w, l2 path length as Decimal, l1 path length as Fraction) for w in S_x \\ {x}"""
    out = []; stack = [(c, Dd(dot(sub(P[c], P[x]), sub(P[c], P[x]))).sqrt(), l1(sub(P[c], P[x]))) for c in kids[x]]
    while stack:
        w, ln2, ln1 = stack.pop(); out.append((w, ln2, ln1))
        for c in kids[w]:
            e = sub(P[c], P[w]); stack.append((c, ln2 + Dd(dot(e, e)).sqrt(), ln1 + l1(e)))
    return out
e = int(sys.argv[1]); M = int(sys.argv[2]); rng = random.Random(21)
getcontext().prec = int((2*e + 3000) * 0.30103) + 10      # before any Decimal power: 2^-2e must be exact
s2 = Decimal(2) ** (-2*e); eps2 = s2 * Decimal(2) ** (-32)
# ---- T1
U.rows = [(x, y, h + (x + y) * 2**144) for x, y, h in rows0]
worst = Decimal(0); n1 = 0; agree = 0
for it in range(M):
    par = U.wilson(rng); tris, _ = U.unfold(par, e)
    kids = {z: [] for z in INT}
    for z in INT:
        if par[z] >= 3: kids[par[z]].append(z)
    for x in INT:
        if not kids[x]: continue
        p = par[x]; d = sub(P[p], P[x]); dl = Dd(dot(d, d)).sqrt(); sd = subtree_data(par, kids, x)
        E = sum(K[w] * dot(d, sub(P[x], P[w])) for w, _, _ in sd); Lam = sum(Dd(K[w]) * ln2 for w, ln2, _ in sd)
        fL, fR = left[(x, p)], left[(p, x)]
        TL = dict(zip(faces[fL], tris[fL])); TR = dict(zip(faces[fR], tris[fR]))
        ex, ey = TL[p][0]-TL[x][0], TL[p][1]-TL[x][1]; el = (ex*ex+ey*ey).sqrt()
        a = (-ey*(TR[x][0]-TL[x][0]) + ex*(TR[x][1]-TL[x][1])) / el
        r = abs(a*dl + eps2*Dd(E)) / (s2 * eps2 * dl * Lam); n1 += 1
        if r > worst: worst = r
print(f"T1 tilted cell, squeeze 2^-{e}: {M} forests, {n1} cut edges: largest error / (s^2 eps^2 |d| Lambda) = {float(worst):.3f}  (draft bound 416)")
# ---- T2
U.rows = rows0; BETA = F(1, 2**100)
HUB = 3; ARC = [4, 5, 1, 11, 17, 14]; SPOKES = [0, 4, 5, 1, 11, 17, 14, 15, 48, 49, 47, 16, 50, 52, 51, 2]
LSTAR = sum(l1(sub(P[u], P[v])) for u in INT for f in faces if u in f for v in f if v >= 3 and u < v) / 2
E1 = sub(P[3], P[14]); E2 = sub(P[4], P[3]); J = lambda a: (-a[1], a[0])
fa = faces.index((0, 4, 3)) if (0, 4, 3) in faces else [i for i, f in enumerate(faces) if set(f) == {0, 4, 3}][0]
fb = [i for i, f in enumerate(faces) if set(f) == {3, 14, 15}][0]
ne = ok = nh = okh = 0
for it in range(M):
    par = U.wilson(rng); tris, _ = U.unfold(par, e)
    kids = {z: [] for z in INT}
    for z in INT:
        if par[z] >= 3: kids[par[z]].append(z)
    for x in INT:
        if not kids[x]: continue
        p = par[x]; d = sub(P[p], P[x]); sd = subtree_data(par, kids, x)
        Eb = sum(K[w] * (dot(d, sub(P[x], P[w])) + BETA * l1(d) * ln1) for w, _, ln1 in sd)
        if Eb < 0:
            ne += 1; ok += U.overlap(tris[left[(x, p)]], tris[left[(p, x)]])
    s_ = 2 if par[HUB] in ARC else 1
    ch = [v for v in (ARC if s_ == 1 else [v for v in SPOKES if v not in ARC]) if v >= 3 and par[v] == HUB]
    A = [w for c in ch for w in [c] + [t[0] for t in subtree_data(par, kids, c)]]
    sg = 1 if s_ == 1 else -1
    mom = [(sg * K[w] * det(E1, J(sub(P[w], P[HUB]))) - BETA * LSTAR * K[w] * l1(E1),
            sg * K[w] * det(J(sub(P[w], P[HUB])), E2) - BETA * LSTAR * K[w] * l1(E2)) for w in A]
    if A and sum(m[0] for m in mom) > 0 and sum(m[1] for m in mom) > 0:
        nh += 1; okh += U.overlap(tris[fa], tris[fb])
print(f"T2 flat cell, squeeze 2^-{e}: {ne} edge witnesses with allowance 2^-100, faces overlap in {ok}; {nh} hub witnesses, faces overlap in {okh}")
