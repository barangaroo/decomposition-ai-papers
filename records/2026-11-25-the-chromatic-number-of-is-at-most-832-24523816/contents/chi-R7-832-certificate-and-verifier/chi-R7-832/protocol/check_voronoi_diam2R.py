"""Independent exact check of a lattice Voronoi coloring certificate.
(Written from scratch; shares no code with the swarm's verifier.)

Coloring: tile R^d by Voronoi cells V of lattice L; cells whose lattice points
differ by a vector of sublattice S get the same color, k = [L:S] colors.
No two same-colored points are at distance exactly 1 if
    D         = diam(V)                          < 1
    min_inter = min_{s in S, s != 0} dist(V, V+s) > 1
(both strict, so the boundary convention doesn't matter).

Convention (matches verifier/certify.py): points = L @ z, same color iff
z in S Z^d  -> lattice basis = COLUMNS of L, sublattice gens = COLUMNS of S.

Every decisive inequality is checked in exact rational arithmetic.
Floats are only used to FIND candidates.
"""
import itertools, json, sys, time
from fractions import Fraction as F
import numpy as np
from scipy.spatial import HalfspaceIntersection
from scipy.optimize import minimize


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def comb(c, B):  # integer combination of basis rows
    return [sum(c[i] * B[i][j] for i in range(len(B)) if c[i]) for j in range(len(B[0]))]


def short_vectors(Bf, radius):
    """All nonzero integer c with |c @ Bf| <= radius (complete: |c_i| <= radius*||Binv[:,i]||)."""
    d = len(Bf)
    Binv = np.linalg.inv(Bf)
    cbs = [int(np.floor(radius * np.linalg.norm(Binv[:, i]) + 1e-9)) for i in range(d)]
    grids = np.array(list(itertools.product(*[range(-b, b + 1) for b in cbs])), dtype=np.int64)
    pts = np.einsum("ni,ij->nj", grids.astype(np.float64), Bf)
    assert np.all(np.isfinite(pts))
    keep = (np.einsum("ij,ij->i", pts, pts) <= radius * radius) & grids.any(axis=1)
    return grids[keep]


def solve_exact(A, b):
    n = len(A)
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != 0), None)
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col] / M[col][col]
                M[r] = [x - f * y for x, y in zip(M[r], M[col])]
    return [M[i][n] / M[i][i] for i in range(n)]


def main(path, ell=None):
    t0 = time.time()
    data = json.load(open(path))
    d = data["d"]
    Lm = [[F(x) for x in row] for row in data["L"]]
    B = [[Lm[i][j] for i in range(d)] for j in range(d)]          # rows = basis vectors
    Sc = [[data["sublattice"][i][j] for i in range(d)] for j in range(d)]
    Bf = np.array([[float(x) for x in r] for r in B])
    k = round(abs(np.linalg.det(np.array(Sc, float))))
    print(f"file: {path}\nd={d}  k=[L:S]={k}  (file claims {data['meta']['k']})")

    # --- 1. Voronoi-relevant vectors: v relevant iff +-v are the ONLY minimal vectors of v+2L
    C = short_vectors(Bf, 3.0)
    P = np.einsum("ni,ij->nj", C.astype(np.float64), Bf)
    n2 = np.einsum("ij,ij->i", P, P)
    best = {}
    for c, q in zip(map(tuple, C), n2):
        key = tuple(x % 2 for x in c)
        best.setdefault(key, []).append((q, c))
    rel = []
    for key, lst in best.items():
        lst.sort()
        if len(lst) >= 2 and lst[1][0] < lst[0][0] + 1e-9 and (len(lst) < 3 or lst[2][0] > lst[0][0] + 1e-9):
            rel += [lst[0][1], lst[1][1]]          # the +-pair
    relv = [comb(c, B) for c in rel]
    print(f"relevant vectors (facets): {len(relv)}")

    Af = np.array([[float(x) for x in v] for v in relv])
    bf = np.array([float(dot(v, v)) / 2 for v in relv])
    hs = HalfspaceIntersection(np.hstack([Af, -bf[:, None]]), np.zeros(d))
    verts = {}
    for p in hs.intersections:
        tight = list(np.argsort(bf - Af @ p)[: d + 4])
        for combo in itertools.combinations(tight, d):
            x = solve_exact([relv[i] for i in combo], [dot(relv[i], relv[i]) / 2 for i in combo])
            if x is not None and max(abs(float(a) - q) for a, q in zip(x, p)) < 1e-7:
                verts[tuple(x)] = 1
                break
        else:
            sys.exit("could not pin a vertex exactly")
    verts = [list(v) for v in verts]
    nfac = 0
    for v in relv:
        h = dot(v, v) / 2
        on = [x for x in verts if dot(x, v) == h]
        if len(on) >= d and np.linalg.matrix_rank(np.array([[float(a - b) for a, b in zip(x, on[0])] for x in on[1:]])) == d - 1:
            nfac += 1
    print(f"Voronoi cell: {len(verts)} exact rational vertices, {nfac} facets (max possible {2*(2**d-1)})")

    # exact completeness: every vertex satisfies x.v <= |v|^2/2 for EVERY lattice v
    # (only |v| <= 2*|x| can bind)  => polytope == Voronoi cell exactly
    rmax = max(float(dot(x, x)) ** 0.5 for x in verts)
    allc = short_vectors(Bf, 2 * rmax + 1e-6)
    allv = [comb(tuple(int(t) for t in c), B) for c in allc]
    for v in allv:
        h = dot(v, v) / 2
        for x in verts:
            if dot(x, v) > h:
                sys.exit("FAIL: vertex outside Voronoi cell -> facet list incomplete")
    print(f"  exact completeness check vs {len(allv)} lattice vectors (|v| <= {2*rmax:.4f}): OK")

    # --- 2. exact diameter
    # DIAMETER PATCH (7D): V = -V for a lattice Voronoi cell, so for x, y in V
    # |x - y| <= |x| + |y| <= 2R, with equality at a max-norm vertex x and y = -x.
    # Hence diam(V)^2 = 4 * max |vertex|^2 exactly; O(V) instead of O(V^2).
    # The vertex list's closure under negation is checked exactly first.
    vset = {tuple(x) for x in verts}
    assert all(tuple(-a for a in x) in vset for x in verts), "vertex list not centrally symmetric"
    D2 = 4 * max(sum(a * a for a in x) for x in verts)
    print(f"D^2 = {float(D2):.15f}   D = {float(D2)**0.5:.10f}   D < 1 exactly: {D2 < 1}")

    # --- 3. min distance between same-colored cells = min_s dist(s, 2V)
    S = [comb(c, B) for c in Sc]                           # sublattice basis vectors
    Sf = np.array([[float(x) for x in r] for r in S])
    bound = 2 * rmax + 1.2                                  # dist(s,2V) >= |s| - 2*rmax
    SC = short_vectors(Sf, bound)
    W2 = [[2 * a for a in x] for x in verts]
    worst = None
    for c in SC:
        sf = c.astype(np.float64) @ Sf
        # float QP: min |sf - z|^2  s.t. Af z <= 2 bf   (z in 2V)
        res = minimize(lambda z: np.sum((sf - z) ** 2), np.zeros(d), jac=lambda z: -2 * (sf - z),
                       constraints={"type": "ineq", "fun": lambda z: 2 * bf - Af @ z, "jac": lambda z: -Af},
                       method="SLSQP", options={"maxiter": 300, "ftol": 1e-16})
        g_f = sf - res.x
        s = comb(tuple(int(t) for t in c), S)
        g = [F(x).limit_denominator(10**9) for x in g_f]
        gap = dot(s, g) - max(dot(w, g) for w in W2)        # exact: dist >= gap/|g|
        lb2 = gap * gap / dot(g, g) if gap > 0 else F(0)
        if worst is None or lb2 < worst[0]:
            worst = (lb2, tuple(int(t) for t in c), float(np.linalg.norm(g_f)))
    lb2, cw, fl = worst
    print(f"short same-color vectors checked: {len(SC)} (complete for |s| <= {bound:.3f})")
    print(f"min_inter >= {float(lb2)**0.5:.10f} (exact bound; float estimate {fl:.10f}), worst s coeffs {cw}")
    print(f"min_inter > 1 exactly: {lb2 > 1}")
    ok = D2 < 1 and lb2 > 1
    print(f"RESULT: {'VALID' if ok else 'NOT PROVEN'} -- {k}-coloring of R^{d} with no monochromatic unit distance"
          f"  [{time.time()-t0:.1f}s]")

    # --- 4. optional forbidden interval [1, ell]: proper if  min_inter > ell * D  (rescale by ~1/D).
    # Same-color s with |s| > (1+ell) D satisfy dist(s, 2V) >= |s| - D > ell D automatically,
    # so the window above must reach (1+ell) D; that is asserted (with float slack) before deciding.
    if ell is not None:
        if not bound > (1 + float(ell)) * 2 * rmax + 1e-6:
            sys.exit("FAIL: enumeration window too small for this ell")
        iok = ok and lb2 > ell * ell * D2
        print(f"interval check: min_inter^2 / D^2 >= {float(lb2 / D2):.12f}  vs  ell^2 = {float(ell*ell):.12f}")
        print(f"RESULT (interval): {'VALID' if iok else 'NOT PROVEN'} -- chi(R^{d}, [1, {ell}]) <= {k}")
        return iok
    return ok


if __name__ == "__main__":
    ell = F(sys.argv[2]) if len(sys.argv) > 2 else None
    main(sys.argv[1], ell)
