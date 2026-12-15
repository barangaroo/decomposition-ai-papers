#!/usr/bin/env python3
"""Second, independently written exact verifier for lattice covering radius certificates.

Standard library only, exact rational arithmetic only. It shares nothing with the
delaunay-sister-campaign code except the certificate JSON it reads.

A lattice is given by an integer Gram matrix G_num / G_den (basis coordinates).
Covering radius^2 = max circumradius^2 over the Delaunay polytopes. Two certificate types:

  "simplices" (certificate_hints.delaunay_simplices_z): a list of lattice simplices.
     Checked: each has an empty circumsphere (no lattice point strictly inside),
     positive orientation, distinct mod Z^n; every oriented facet is cancelled by exactly
     one oppositely oriented facet mod Z^n; sum of |det| = n!.  Then the simplices tile
     R^n / Z^n exactly once, so they are a Delaunay triangulation and R^2 = max R_i^2.

  "orbits" (polytope_orbits): Delaunay polytopes up to Aut(G) x Z^n.
     Checked for each polytope P: the lattice points on its circumsphere are exactly its
     listed vertices and none lie strictly inside (so P is a Delaunay polytope); the given
     triangulation is positively oriented, internal facets cancel, and every boundary facet
     lies on a supporting hyperplane of P (so the boundary facets are exactly the facets of
     P); every facet F has a witness (U, t) with U integral, det U = +-1, U^T G U = G, such
     that U P_nbr + t meets the hyperplane of F exactly in F and lies strictly on the other
     side.  So the set of polytopes is closed under crossing facets; by connectedness of
     the Delaunay tessellation every Delaunay polytope is equivalent to a listed one, and
     R^2 = max R_i^2.

Also computes lambda_1^2 by exact enumeration, det G, Theta and gamma = 2R/lambda_1.

Usage: python3 indep_delaunay_verify.py CERT.json [CERT2.json ...]
"""
import json, math, sys, time
from fractions import Fraction as Fr


# ---------- exact linear algebra ----------
def det(M):
    M = [list(map(Fr, r)) for r in M]; n = len(M); d = Fr(1)
    for i in range(n):
        p = next((r for r in range(i, n) if M[r][i] != 0), None)
        if p is None: return Fr(0)
        if p != i: M[i], M[p] = M[p], M[i]; d = -d
        d *= M[i][i]; inv = 1 / M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] * inv
            if f:
                Mr, Mi = M[r], M[i]
                for c in range(i, n): Mr[c] -= f * Mi[c]
    return d

def solve(A, b):
    n = len(A); M = [list(map(Fr, A[i])) + [Fr(b[i])] for i in range(n)]
    for i in range(n):
        p = next(r for r in range(i, n) if M[r][i] != 0)
        M[i], M[p] = M[p], M[i]; inv = 1 / M[i][i]
        M[i] = [x * inv for x in M[i]]
        for r in range(n):
            if r != i and M[r][i] != 0:
                f = M[r][i]; M[r] = [a - f * c for a, c in zip(M[r], M[i])]
    return [M[i][n] for i in range(n)]

def ldl(G):
    """G = sum_i d_i (x_i + sum_{j>i} m[i][j] x_j)^2 ; requires all d_i > 0 (positive definite)."""
    n = len(G); A = [list(map(Fr, r)) for r in G]; d = [Fr(0)] * n; m = [[Fr(0)] * n for _ in range(n)]
    for i in range(n):
        d[i] = A[i][i]
        if d[i] <= 0: raise ValueError("G is not positive definite")
        for j in range(i + 1, n): m[i][j] = A[i][j] / d[i]
        for j in range(i + 1, n):
            for k in range(i + 1, n): A[j][k] -= d[i] * m[i][j] * m[i][k]
    return d, m

def qf(G, x):
    return sum(x[i] * G[i][j] * x[j] for i in range(len(x)) for j in range(len(x)))


# ---------- exact enumeration of lattice points in an ellipsoid ----------
def points_within(D, Mu, c, r2):
    """All integer p with (p - c)^T G (p - c) <= r2, G = given by its LDL data (D, Mu)."""
    n = len(D); out = []; p = [0] * n
    def rec(i, used):
        s = sum(Mu[i][j] * (p[j] - c[j]) for j in range(i + 1, n)) - c[i]   # coordinate i term: p_i + s
        rem = r2 - used
        if rem < 0: return
        w = math.sqrt(float(rem / D[i])) + 1e-9
        lo, hi = math.floor(-float(s) - w) - 1, math.ceil(-float(s) + w) + 1
        for v in range(lo, hi + 1):
            t = D[i] * (v + s) ** 2
            if used + t <= r2:
                p[i] = v
                if i == 0: out.append(tuple(p))
                else: rec(i - 1, used + t)
        p[i] = 0
    rec(n - 1, Fr(0))
    return out

def lambda1(G, D, Mu):
    b = min(G[i][i] for i in range(len(G)))
    pts = [q for q in points_within(D, Mu, [Fr(0)] * len(G), Fr(b)) if any(q)]
    return min(qf(G, q) for q in pts)


# ---------- Delaunay polytope checks ----------
def circum(G, V):
    """Circumcenter (rational) of lattice points V (first n+1 affinely independent ones used)."""
    n = len(G); v0 = V[0]; q0 = qf(G, v0)
    rows, rhs = [], []
    for v in V[1:]:
        dv = [v[i] - v0[i] for i in range(n)]
        row = [2 * sum(dv[i] * G[i][j] for i in range(n)) for j in range(n)]
        trial = rows + [row]
        if len(trial) <= n and rank(trial) == len(trial):
            rows.append(row); rhs.append(qf(G, v) - q0)
        if len(rows) == n: break
    if len(rows) < n: raise ValueError("vertices not full-dimensional")
    c = solve(rows, rhs)
    R2 = qf(G, [Fr(v0[i]) - c[i] for i in range(n)])
    for v in V:
        if qf(G, [Fr(v[i]) - c[i] for i in range(n)]) != R2: raise ValueError("vertices not cospherical")
    return c, R2

def rank(rows):
    M = [list(map(Fr, r)) for r in rows]; rk = 0; ncol = len(M[0])
    for col in range(ncol):
        p = next((r for r in range(rk, len(M)) if M[r][col] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        for r in range(len(M)):
            if r != rk and M[r][col] != 0:
                f = M[r][col] / M[rk][col]; M[r] = [a - f * b for a, b in zip(M[r], M[rk])]
        rk += 1
    return rk

def empty_sphere(G, D, Mu, V, exact_vertices):
    c, R2 = circum(G, V)
    inside = points_within(D, Mu, c, R2)
    strict = [p for p in inside if qf(G, [Fr(p[i]) - c[i] for i in range(len(G))]) < R2]
    if strict: raise ValueError(f"lattice point strictly inside circumsphere: {strict[0]}")
    if exact_vertices and set(inside) != set(map(tuple, V)):
        raise ValueError("points on circumsphere differ from the listed vertices")
    return c, R2

def orient(S):
    v0 = S[0]; return det([[S[k][i] - v0[i] for i in range(len(v0))] for k in range(1, len(S))])

def perm_parity(seq):
    inv = sum(1 for i in range(len(seq)) for j in range(i + 1, len(seq)) if seq[i] > seq[j])
    return -1 if inv % 2 else 1

def canon_mod_Z(S):
    """Translate a list of lattice points so that its lexicographically smallest point is 0; sort."""
    base = min(S); T = [tuple(a - b for a, b in zip(v, base)) for v in S]
    return tuple(sorted(T))

def oriented_facets(S, sign):
    """Facets of an oriented simplex S (sign = orientation), as (canonical vertex tuple mod Z^n, orientation)."""
    out = []
    for i in range(len(S)):
        F = [tuple(S[k]) for k in range(len(S)) if k != i]
        o = sign * (-1) ** i
        base = min(F); T = [tuple(a - b for a, b in zip(v, base)) for v in F]
        out.append((tuple(sorted(T)), o * perm_parity(T)))
    return out

def facet_pairing(simplices, modZ):
    count = {}
    for S in simplices:
        for key, o in oriented_facets(S, 1):
            if not modZ: key = None
            count.setdefault(key, [0, 0])[0 if o > 0 else 1] += 1
    return count


def verify_simplices(G, D, Mu, simps):
    n = len(G); seen = set(); R2max = Fr(0); vol = Fr(0); fac = {}
    for S in simps:
        S = [tuple(v) for v in S]
        o = orient(S)
        if o == 0: raise ValueError("degenerate simplex")
        if o < 0: S = [S[1], S[0]] + S[2:]; o = -o
        key = canon_mod_Z(S)
        if key in seen: raise ValueError("simplex repeated mod Z^n")
        seen.add(key)
        _, R2 = empty_sphere(G, D, Mu, S, exact_vertices=False)
        R2max = max(R2max, R2); vol += o
        for fkey, fo in oriented_facets(S, 1):
            fac.setdefault(fkey, [0, 0])[0 if fo > 0 else 1] += 1
    if vol != math.factorial(n): raise ValueError(f"volume sum {vol} != n! = {math.factorial(n)}")
    bad = [k for k, (a, b) in fac.items() if (a, b) != (1, 1)]
    if bad: raise ValueError(f"{len(bad)} facets not paired exactly once with opposite orientation")
    return R2max, f"{len(simps)} simplices, volume sum = n!, {len(fac)} facet classes all paired"


def hyperplane(G, F, n):
    """Integer normal a and offset b with a.x = b on the affine span of the n points F (dimension n-1)."""
    v0 = F[0]; rows = [[Fr(v[i] - v0[i]) for i in range(n)] for v in F[1:]]
    # nullspace of rows (n-1 x n) -> 1-dim
    M = [r[:] for r in rows]; piv = []; rk = 0
    for col in range(n):
        p = next((r for r in range(rk, len(M)) if M[r][col] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]; inv = 1 / M[rk][col]; M[rk] = [x * inv for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][col] != 0:
                f = M[r][col]; M[r] = [a - f * b for a, b in zip(M[r], M[rk])]
        piv.append(col); rk += 1
    if rk != n - 1: raise ValueError("facet not (n-1)-dimensional")
    free = next(c for c in range(n) if c not in piv)
    a = [Fr(0)] * n; a[free] = Fr(1)
    for r, col in enumerate(piv): a[col] = -M[r][free]
    L = 1
    for x in a: L = L * x.denominator // math.gcd(L, x.denominator)
    a = [int(x * L) for x in a]; g = 0
    for x in a: g = math.gcd(g, abs(x))
    a = [x // g for x in a]
    return a, sum(a[i] * v0[i] for i in range(n))


def verify_orbits(G, D, Mu, orbits):
    n = len(G); R2max = Fr(0); polys = []
    for P in orbits:
        V = [tuple(v) for v in P['vertices_z']]
        _, R2 = empty_sphere(G, D, Mu, V, exact_vertices=True)
        R2max = max(R2max, R2); polys.append(V)
    total_facets = 0
    for oi, P in enumerate(orbits):
        V = polys[oi]; Vset = set(V)
        # triangulation: positive orientation, vertices in V, unique, internal facets cancel
        tri = []
        for S in P['triangulation_z']:
            S = [tuple(v) for v in S]
            if not set(S) <= Vset: raise ValueError("triangulation uses a non-vertex")
            o = orient(S)
            if o == 0: raise ValueError("degenerate simplex in triangulation")
            if o < 0: S = [S[1], S[0]] + S[2:]
            tri.append(S)
        if len({tuple(sorted(S)) for S in tri}) != len(tri): raise ValueError("repeated simplex")
        fc = {}
        for S in tri:
            for i in range(n + 1):
                F = tuple(sorted(S[k] for k in range(n + 1) if k != i))
                o = (-1) ** i * perm_parity([S[k] for k in range(n + 1) if k != i])
                fc[F] = fc.get(F, 0) + o
        boundary = [F for F, s in fc.items() if s != 0]
        if any(abs(fc[F]) != 1 for F in boundary): raise ValueError("boundary multiplicity != 1")
        # boundary facets lie on supporting hyperplanes of P; merge into facets of P
        facets = {}
        for F in boundary:
            a, b = hyperplane(G, list(F), n)
            vals = [sum(a[i] * v[i] for i in range(n)) for v in V]
            if all(x >= b for x in vals): a, b = [-x for x in a], -b; vals = [-x for x in vals]
            if not all(x <= b for x in vals): raise ValueError("boundary simplex facet is not on a supporting hyperplane")
            key = (tuple(a), b)
            facets[key] = frozenset(v for v, x in zip(V, vals) if x == b)
        listed = {frozenset(V[i] for i in f['facet_vertex_indices']): f for f in P['facets']}
        if set(facets.values()) != set(listed):
            raise ValueError(f"orbit {oi}: listed facets differ from the facets found ({len(facets)} vs {len(listed)})")
        for (a, b), Fset in facets.items():
            w = listed[Fset]; U = w['witness_U']; t = w['witness_t']
            if abs(det(U)) != 1: raise ValueError("witness U not unimodular")
            UtGU = [[sum(U[k][i] * G[k][l] * U[l][j] for k in range(n) for l in range(n)) for j in range(n)] for i in range(n)]
            if UtGU != [list(r) for r in G]: raise ValueError("witness U is not an isometry of G")
            Vn = [tuple(sum(U[i][j] * v[j] for j in range(n)) + t[i] for i in range(n)) for v in polys[w['neighbor_orbit']]]
            on = frozenset(v for v in Vn if sum(a[i] * v[i] for i in range(n)) == b)
            if on != Fset: raise ValueError("neighbor does not meet the facet hyperplane exactly in the facet")
            if not all(sum(a[i] * v[i] for i in range(n)) > b for v in Vn if v not in on):
                raise ValueError("neighbor is not strictly on the other side of the facet")
        total_facets += len(facets)
    return R2max, f"{len(orbits)} polytope orbits, {total_facets} facets, all closed under facet crossing"


def main(path):
    t0 = time.time()
    d = json.load(open(path)); n = len(d['G_num']); den = d['G_den']
    G = [[int(x) for x in r] for r in d['G_num']]
    if any(G[i][j] != G[j][i] for i in range(n) for j in range(n)): raise ValueError("G not symmetric")
    D, Mu = ldl(G)                                   # raises unless positive definite
    if 'polytope_orbits' in d: R2, info = verify_orbits(G, D, Mu, d['polytope_orbits'])
    else: R2, info = verify_simplices(G, D, Mu, d['certificate_hints']['delaunay_simplices_z'])
    l1 = lambda1(G, D, Mu)
    R2, l1 = R2 / den, Fr(l1, den)
    detG = det(G) / Fr(den) ** n
    Vn = math.pi ** (n / 2) / math.gamma(n / 2 + 1)
    theta = Vn * float(R2) ** (n / 2) / math.sqrt(float(detG))
    gamma = 2 * math.sqrt(float(R2 / l1))
    print(f"VERIFIED {d.get('name')} (n={n}): {info}")
    print(f"  R_cov^2 = {R2} = {float(R2):.15f};  lambda_1^2 = {l1};  det G = {float(detG):.15g}")
    print(f"  Theta = {theta:.12f};  gamma = 2R/lambda_1 = {gamma:.12f};  gamma^2 = 4R^2/lambda_1^2 = {4 * R2 / l1}   [{time.time() - t0:.1f}s]")
    sys.stdout.flush()

if __name__ == '__main__':
    for p in sys.argv[1:]: main(p)
