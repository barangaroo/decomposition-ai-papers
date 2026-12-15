"""Exact (rational) check of every numerical constant used in DRAFT_PROOF_squeeze_64.md."""
import os, sys
_HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(_HERE, "..", "verify"))
from fractions import Fraction as F
from template_data import load
rows, faces, _ = load()
P = [(F(x, 2**168), F(y, 2**168)) for x, y, h in rows]; Z = [F(h, 2**296) for x, y, h in rows]
sub = lambda a, b: (a[0]-b[0], a[1]-b[1]); det = lambda a, b: a[0]*b[1]-a[1]*b[0]; dot = lambda a, b: a[0]*b[0]+a[1]*b[1]
INT = range(3, 71); left = {}
for f in faces:
    for i in range(3): left[(f[i], f[(i+1) % 3])] = f
def grad(f):
    d1, d2 = sub(P[f[1]], P[f[0]]), sub(P[f[2]], P[f[0]]); h1, h2 = Z[f[1]]-Z[f[0]], Z[f[2]]-Z[f[0]]; D = det(d1, d2)
    return ((h1*d2[1]-h2*d1[1])/D, (h2*d1[0]-h1*d2[0])/D)
g2 = {f: dot(grad(f), grad(f)) for f in faces}
assert max(g2.values()) <= 21;                                              print("C1a  max |g_F|^2 <= 21")
Astar = sum(sum(g2[f] for f in faces if z in f) for z in INT) / 2
assert Astar <= 1605;                                                       print("C1b  A* = sum_z (1/2) sum_{F ni z} |g_F|^2 <= 1605")
K = {}
for z in INT:
    s = 0
    for f in faces:
        if z in f:
            w = f[(f.index(z)+1) % 3]; s += det(grad(left[(w, z)]), grad(f))
    K[z] = s/2
assert all(k > 0 for k in K.values()) and sum(K.values()) <= F(154, 10);    print("C1c  all kappa_z > 0, K_tot <= 15.4")
assert sum(1 for z in INT for f in faces if z in f) <= 411;                 print("C1d  corners at interior vertices <= 411")
E = {frozenset((f[i], f[(i+1) % 3])) for f in faces for i in range(3)}
L1 = sum(abs(P[a][0]-P[b][0]) + abs(P[a][1]-P[b][1]) for a, b in map(tuple, E) if a >= 3 and b >= 3)
assert L1 <= F(91, 100);                                                    print("C1e  L* (total l1 length of interior edges) <= 0.91")
def sin2(a, b, c):
    u, v = sub(P[b], P[a]), sub(P[c], P[a]); return F(det(u, v)**2) / (dot(u, u)*dot(v, v))
worst = None; worst_sin = None
for (x, p) in left:
    if x < 3 or (p, x) not in left: continue
    best = 0
    for a, b in ((x, p), (p, x)):
        t = [z for z in left[(a, b)] if z not in (x, p)][0]
        best = max(best, min(sin2(x, p, t), sin2(p, x, t)))
    d = sub(P[p], P[x]); val = dot(d, d) * min(F(1), best) / 64          # (|d| * min(1/8, sin/8))^2
    worst = val if worst is None else min(worst, val); worst_sin = best if worst_sin is None else min(worst_sin, best)
assert worst >= F(1, 2**278) and worst_sin >= F(1, 2**202)
print("C2   for every interior edge: |d| * min(1/8, sin/8) >= 2^-139 (best adjacent face), and that sine >= 2^-101 (so the angle exceeds sigma^2 <= 2^-126)")
E1 = sub(P[3], P[14]); E2 = sub(P[4], P[3]); Kh = det(E1, E2)
assert Kh >= F(1, 2**49) and dot(E1, E1) <= F(1, 2**48) and dot(E2, E2) <= F(1, 2**48)
assert all(det(E1, g) >= 0 and det(g, E2) >= 0 for g in (sub(P[0], P[3]), E2, E1, sub(P[3], P[15])))
print("C3   hub: det(E1,E2) >= 2^-49, |E1|,|E2| <= 2^-24, and E1, E2 are the extreme rays of the cone")
s2 = F(1, 2**128); eps2 = s2 / 2**32; beta = F(1, 2**100)
assert 3308 * eps2 <= beta and 832 * s2 <= beta;                            print("C4a  required allowance at s = 2^-64: flat 3308 eps^2, tilted 832 s^2, both <= 2^-100")
assert F(1403, 100) * eps2 < F(1, 2**139);                                  print("C4b  displacement bound 14.03 eps^2 < 2^-139 (smallness for the overlap step)")
assert eps2 * 2**30 < 1;                                                    print("C4c  hub: crossing parameters below 1")
print("ALL CONSTANT CHECKS PASSED")
