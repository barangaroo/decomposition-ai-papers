"""Measure the true second-order error of the first-order edge score on real unfoldings.
For a cut forest and squeeze s = 2^-e, for every interior x with parent p:
  a  = signed distance by which the right copy of x sits to the left of the left copy of edge x->p
  first-order prediction:  a * |d|  ~  - s^2 * 2^-32 * E(x)        (E = edge score, d = P_p - P_x)
  scale for the error:     B = s^2 2^-32 * sigma^2 * |d| * sum_{w in S_x, w != x} kappa_w * len_T(x, w),
                           sigma^2 = 25 * 2^-32 * s^2 (squared slope bound), len_T = tree path length.
Reports the largest |a|d| + s^2 2^-32 E| / B seen: the constant c for which  error <= c * B  held."""
import os, sys
_HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(_HERE, "..", "verify"))
import sys, random, math
from fractions import Fraction as F
from decimal import Decimal, getcontext
import unfold as U
rows, faces = U.rows, U.faces
N = 71; INT = U.INT
P = [(F(x, 2**168), F(y, 2**168)) for x, y, h in rows]; Z = [F(h, 2**296) for x, y, h in rows]
sub = lambda a, b: (a[0]-b[0], a[1]-b[1]); dot = lambda a, b: a[0]*b[0]+a[1]*b[1]; det = lambda a, b: a[0]*b[1]-a[1]*b[0]
left = {}
for fi, f in enumerate(faces):
    for i in range(3): left[(f[i], f[(i+1) % 3])] = fi
def grad(f):
    d1, d2 = sub(P[f[1]], P[f[0]]), sub(P[f[2]], P[f[0]]); h1, h2 = Z[f[1]]-Z[f[0]], Z[f[2]]-Z[f[0]]; D = det(d1, d2)
    return ((h1*d2[1]-h2*d1[1])/D, (h2*d1[0]-h1*d2[0])/D)
G = [grad(f) for f in faces]
K = {}
for z in INT:
    s_ = 0
    for fi, f in enumerate(faces):
        if z in f:
            w = f[(f.index(z)+1) % 3]; s_ += det(G[left[(w, z)]], G[fi])
    K[z] = s_/2
def D_(q): return Decimal(q.numerator) / Decimal(q.denominator)
e = int(sys.argv[1]); M = int(sys.argv[2]); rng = random.Random(11)
worst = Decimal(0); ratios = []; nsign = 0; ntot = 0
for it in range(M):
    par = U.wilson(rng); tris, _ = U.unfold(par, e)
    s2 = Decimal(2) ** (-2*e); c32 = Decimal(2) ** (-32); sig2 = 25 * c32 * s2
    kids = {z: [] for z in INT}
    for z in INT:
        if par[z] >= 3: kids[par[z]].append(z)
    for x in INT:
        if not kids[x]: continue
        p = par[x]; d = sub(P[p], P[x]); dl = D_(F(dot(d, d))).sqrt()
        # subtree with tree path lengths from x
        Evals = F(0); Bsum = Decimal(0); stack = [(c, D_(dot(sub(P[c], P[x]), sub(P[c], P[x]))).sqrt()) for c in kids[x]]
        while stack:
            w, ln = stack.pop()
            Evals += K[w] * dot(d, sub(P[x], P[w])); Bsum += D_(K[w]) * ln
            for c in kids[w]: stack.append((c, ln + D_(dot(sub(P[c], P[w]), sub(P[c], P[w]))).sqrt()))
        fL = left[(x, p)]; fR = left[(p, x)]
        TL = dict(zip(faces[fL], tris[fL])); TR = dict(zip(faces[fR], tris[fR]))
        ex, ey = TL[p][0]-TL[x][0], TL[p][1]-TL[x][1]; el = (ex*ex+ey*ey).sqrt()
        a = (-ey*(TR[x][0]-TL[x][0]) + ex*(TR[x][1]-TL[x][1])) / el
        pred = -s2 * c32 * D_(Evals) / dl
        B = s2 * c32 * sig2 * Bsum
        if B == 0: continue
        r = abs(a - pred) / B; ratios.append(r); ntot += 1
        if (a > 0) == (pred > 0): nsign += 1
        if r > worst: worst = r
ratios.sort()
print(f"squeeze 2^-{e}: {M} forests, {ntot} cut edges with a subtree; sign of a agrees with first order in {nsign}; "
      f"error/B: median {float(ratios[len(ratios)//2]):.3g}, 99th pct {float(ratios[int(len(ratios)*0.99)]):.3g}, max {float(worst):.3g}")
