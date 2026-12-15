"""Build data/certificate.json from data/source_candidate.json.

This script FINDS things (with numpy/scipy floats): the Voronoi-relevant
vectors, the cell's vertices, and a separating direction for each short
same-color vector. Every number it writes is exact (rational), and
verify/verify.py re-checks all of it from scratch using only the Python
standard library. Nothing here needs to be trusted.

Run:  python tools/export_certificate.py   (needs numpy, scipy)
"""
import itertools, json
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from scipy.optimize import minimize
from scipy.spatial import HalfspaceIntersection

ROOT = Path(__file__).resolve().parent.parent
src = json.loads((ROOT / "data" / "source_candidate.json").read_text())
d = 5
L = [[F(x) for x in row] for row in src["L"]]            # columns = basis vectors
S = src["sublattice"]                                     # columns = sublattice generators (integer coords)


def point(z):           # Cartesian point L z
    return [sum(L[i][j] * z[j] for j in range(d)) for i in range(d)]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def solve(A, b):
    n = len(A)
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        for r in range(n):
            if r != c and M[r][c]:
                f = M[r][c] / M[c][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]


Lf = np.array([[float(x) for x in r] for r in L])

# 1. Voronoi-relevant vectors: +-v are the unique shortest vectors of their class mod 2
cands = [z for z in itertools.product(range(-3, 4), repeat=d) if any(z)]
best = {}
for z in cands:
    p = Lf @ np.array(z, float)
    best.setdefault(tuple(t % 2 for t in z), []).append((float(p @ p), z))
rel = []
for lst in best.values():
    lst.sort()
    if len(lst) >= 2 and abs(lst[0][0] - lst[1][0]) < 1e-12 and (len(lst) < 3 or lst[2][0] > lst[0][0] + 1e-9):
        rel += [lst[0][1], lst[1][1]]
relv = [point(z) for z in rel]

# 2. exact vertices
Af = np.array([[float(x) for x in v] for v in relv])
bf = np.array([float(dot(v, v)) / 2 for v in relv])
hs = HalfspaceIntersection(np.hstack([Af, -bf[:, None]]), np.zeros(d))
verts = {}
for p in hs.intersections:
    tight = list(np.argsort(bf - np.einsum("ij,j->i", Af, p))[: d + 3])
    for combo in itertools.combinations(tight, d):
        x = solve([relv[i] for i in combo], [dot(relv[i], relv[i]) / 2 for i in combo])
        if x is not None and max(abs(float(a) - q) for a, q in zip(x, p)) < 1e-9:
            verts[tuple(x)] = 1
            break
verts = [list(v) for v in verts]
# keep only facets that actually carry a facet (>= d vertices on them)
facets = [z for z, v in zip(rel, relv) if sum(dot(x, v) == dot(v, v) / 2 for x in verts) >= d]
print(f"relevant vectors {len(rel)}, facets {len(facets)}, vertices {len(verts)}")

# 3. separation certificates for every same-color s with |s|^2 <= 4
Sv = [[S[i][j] for i in range(d)] for j in range(d)]      # generator coefficient vectors
Sf = np.array([Lf @ np.array(c, float) for c in Sv])
W2f = 2 * np.array([[float(a) for a in x] for x in verts])
fac_v = [point(z) for z in facets]
A2 = np.array([[float(a) for a in v] for v in fac_v])
b2 = np.array([float(dot(v, v)) for v in fac_v])          # 2V = {y : y.v <= |v|^2}
Ginv = np.linalg.inv(Sf)
cb = int(np.ceil(2.0 * np.abs(Ginv).sum(axis=0).max())) + 1
seps = []
for c in itertools.product(range(-cb, cb + 1), repeat=d):
    if not any(c):
        continue
    sf = np.einsum("i,ij->j", np.array(c, float), Sf)
    if sf @ sf > 4.0 + 1e-9:
        continue
    res = minimize(lambda y: np.sum((sf - y) ** 2), np.zeros(d), jac=lambda y: -2 * (sf - y),
                   constraints={"type": "ineq", "fun": lambda y: b2 - A2 @ y, "jac": lambda y: -A2},
                   method="SLSQP", options={"maxiter": 500, "ftol": 1e-16})
    g = [F(x).limit_denominator(10**9) for x in (sf - res.x)]
    z = [sum(c[k] * Sv[k][j] for k in range(d)) for j in range(d)]   # lattice coords of s
    seps.append({"z": z, "g": [str(x) for x in g]})
print(f"separation certificates: {len(seps)}")

out = {
    "description": "Exact certificate for chi(R^5) <= 124. All entries rational. Checked by verify/verify.py.",
    "convention": "points are L z (z in Z^5, L's COLUMNS are the basis); z, z' have the same color iff z - z' in S Z^5 (S's COLUMNS generate)",
    "L": [[str(x) for x in r] for r in L],
    "S": S,
    "coloring_map": {"moduli": [2, 2, 31], "rows": [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [27, 27, 1, 23, 20]],
                      "note": "phi(z) = (z1 mod 2, z2 mod 2, 27 z1 + 27 z2 + z3 + 23 z4 + 20 z5 mod 31); ker phi = S Z^5"},
    "facet_vectors_z": [list(z) for z in facets],
    "vertices": [[str(a) for a in x] for x in verts],
    "separations": seps,
}
(ROOT / "data" / "certificate.json").write_text(json.dumps(out, indent=1))
print("wrote data/certificate.json")
