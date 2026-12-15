"""Build data/certificate.json from data/source_candidate.json.

This script FINDS things (with numpy/scipy floats): the Voronoi-relevant
vectors, the cell's vertices, an explicit coloring map, and a separating
direction for each short same-color vector. Every number it writes is exact
(rational or integer), and verify/verify.py re-checks all of it from scratch
using only the Python standard library. Nothing here needs to be trusted.

Run:  python tools/export_certificate.py   (needs numpy, scipy)
"""
import itertools, json, sys
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from scipy.optimize import minimize
from scipy.spatial import HalfspaceIntersection

ROOT = Path(__file__).resolve().parent.parent
src = json.loads((ROOT / "data" / "source_candidate.json").read_text())
d = int(src["d"])
L = [[F(x) for x in row] for row in src["L"]]            # columns = basis vectors
S = [[int(x) for x in r] for r in src["sublattice"]]     # columns = sublattice generators (integer coords)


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


def smith(A):
    """Integer Smith normal form: returns (U, D) with U A V = diag(D), U unimodular."""
    n = len(A)
    M = [list(r) for r in A]
    U = [[int(i == j) for j in range(n)] for i in range(n)]
    for t in range(n):
        while True:
            nz = [(abs(M[i][j]), i, j) for i in range(t, n) for j in range(t, n) if M[i][j]]
            _, pi, pj = min(nz)
            M[t], M[pi] = M[pi], M[t]; U[t], U[pi] = U[pi], U[t]
            for r in M:
                r[t], r[pj] = r[pj], r[t]
            done = True
            for i in range(t + 1, n):                      # clear column t (row ops, tracked in U)
                q = M[i][t] // M[t][t]
                if q:
                    M[i] = [a - q * b for a, b in zip(M[i], M[t])]
                    U[i] = [a - q * b for a, b in zip(U[i], U[t])]
                done &= M[i][t] == 0
            for j in range(t + 1, n):                      # clear row t (column ops, not tracked)
                q = M[t][j] // M[t][t]
                if q:
                    for r in M:
                        r[j] -= q * r[t]
                done &= M[t][j] == 0
            if done:
                bad = [(i, j) for i in range(t + 1, n) for j in range(t + 1, n) if M[i][j] % M[t][t]]
                if not bad:
                    break
                i, _ = bad[0]                              # enforce divisibility chain
                M[t] = [a + b for a, b in zip(M[t], M[i])]
                U[t] = [a + b for a, b in zip(U[t], U[i])]
        if M[t][t] < 0:
            M[t] = [-a for a in M[t]]; U[t] = [-a for a in U[t]]
    return U, [M[i][i] for i in range(n)]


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
    order = list(np.argsort(bf - np.einsum("ij,j->i", Af, p)))
    tight = order[: d + 3]
    # simple polytope: the d smallest slacks are the tight facets; fall back to combinations
    for combo in itertools.chain([tuple(order[:d])], itertools.combinations(tight, d)):
        x = solve([relv[i] for i in combo], [dot(relv[i], relv[i]) / 2 for i in combo])
        if x is not None and max(abs(float(a) - q) for a, q in zip(x, p)) < 1e-9:
            verts[tuple(x)] = 1
            break
verts = [list(v) for v in verts]
Xf = np.array([[float(a) for a in x] for x in verts])
facets = []
for z, v, vf in zip(rel, relv, Af):
    h = dot(v, v) / 2
    near = np.nonzero(np.abs(Xf @ vf - float(h)) < 1e-9)[0]          # floats only pick candidates
    if sum(dot(verts[i], v) == h for i in near) >= d:                  # exact count decides
        facets.append(z)
sys.stdout.flush(); print(f"relevant vectors {len(rel)}, facets {len(facets)}, vertices {len(verts)}")

# 3. explicit coloring map phi(z) = (U z) mod D  (rows of U with D_i > 1); ker phi = S Z^d
U, Dg = smith(S)
rows = [U[i] for i in range(d) if Dg[i] > 1]
moduli = [Dg[i] for i in range(d) if Dg[i] > 1]
rows = [[x % m for x in r] for r, m in zip(rows, moduli)]
print(f"Smith invariants {Dg}; quotient = " + " x ".join(f"Z/{m}" for m in moduli))

# 4. separation certificates for every same-color s with |s|^2 <= 4
Sv = [[S[i][j] for i in range(d)] for j in range(d)]      # generator coefficient vectors
Sf = np.array([Lf @ np.array(c, float) for c in Sv])
fac_v = [point(z) for z in facets]
A2 = np.array([[float(a) for a in v] for v in fac_v])
b2 = np.array([float(dot(v, v)) for v in fac_v])          # 2V = {y : y.v <= |v|^2}
sys.path.insert(0, str(ROOT / "verify"))
from verify import lattice_points, inverse                     # exact short-vector enumeration
qden = 1
for r in L:
    for x in r:
        qden = qden * x.denominator // __import__("math").gcd(qden, x.denominator)
Li = [[int(x * qden) for x in r] for r in L]
Sinv = inverse(S)
seps = []
for z in lattice_points(Li, qden, F(4)):
    if any(sum(Sinv[i][j] * z[j] for j in range(d)).denominator != 1 for i in range(d)):
        continue                                              # different color
    sf = Lf @ np.array(z, float)
    res = minimize(lambda y: np.sum((sf - y) ** 2), np.zeros(d), jac=lambda y: -2 * (sf - y),
                   constraints={"type": "ineq", "fun": lambda y: b2 - A2 @ y, "jac": lambda y: -A2},
                   method="SLSQP", options={"maxiter": 1000, "ftol": 1e-16})
    g = [F(x).limit_denominator(10**9) for x in (sf - res.x)]
    seps.append({"z": list(z), "g": [str(x) for x in g]})
print(f"separation certificates: {len(seps)}")

k = 1
for m in moduli:
    k *= m
qname = " x ".join(f"Z/{m}" for m in moduli)
out = {
    "description": f"Exact certificate for chi(R^{d}) <= {k}. All entries rational. Checked by verify/verify.py.",
    "d": d,
    "k": k,
    "convention": f"points are L z (z in Z^{d}, L's COLUMNS are the basis); z, z' have the same color iff z - z' in S Z^{d} (S's COLUMNS generate)",
    "L": [[str(x) for x in r] for r in L],
    "S": S,
    "coloring_map": {"moduli": moduli, "rows": rows,
                     "note": f"phi(z) = (row_i . z mod moduli_i)_i in {qname}; ker phi = S Z^{d}"},
    "facet_vectors_z": [list(z) for z in facets],
    "vertices": [[str(a) for a in x] for x in verts],
    "separations": seps,
}
(ROOT / "data" / "certificate.json").write_text(json.dumps(out, indent=1))
print("wrote data/certificate.json")
