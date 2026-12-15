#!/usr/bin/env python3
"""Clean-room referee verifier for the covering radius of L_{16,7}(1/2).

Written independently (does not import or read the attacker's scripts).
Uses only exact integer / Fraction arithmetic for every decision.

Proof strategy (different from a facet-closed Delaunay-polytope check):
  Upper bound R^2 <= max r_k^2:
   (A) For each orbit representative P_k = conv(V_k), V_k lies on a sphere of
       squared radius r_k^2 (checked exactly).  For y in conv(V) with V on a
       sphere of centre c, radius r:  sum_i lam_i Q(y-v_i) = r^2 - Q(y-c), so
       min_v Q(y-v) <= r^2.  Hence every point covered by some image of some
       P_k is within r_max of the lattice.
   (B) Simplex-level closure: every facet of every simplex in the given
       triangulation of P_k either has a partner simplex of the same
       triangulation on the opposite side, or is a boundary facet (all of V_k
       weakly on one side).  This shows the simplices cover P_k (segment argument).
   (C) For every boundary simplex facet F (hyperplane H), there is an image
       P'' = A V_k' + t, with A an exact lattice isometry (A^T G A = G,
       det A = +-1, A integral) and t in Z^16, such that vert(F) subset vert(P'')
       and all of vert(P'') lies weakly on the far side of H.
   (B)+(C) and a generic-segment argument give: the (locally finite) family of
   all isometric lattice images of all simplices covers R^16.
  Lower bound: the circumcentre of the max-radius orbit has no lattice point
  strictly inside its sphere (exact Fincke-Pohst-style enumeration).
"""
import json, sys, time
from fractions import Fraction as Fr
from itertools import product

path = sys.argv[1]
D = json.load(open(path))
n = D['dim']
assert n == 16
Gn = D['G_num']; Gd = D['G_den']

# ---- 1. check the Gram matrix really is L_{16,7}(1/2) in basis e1..e15, (1/7)1
c = Fr(1, 2)
basis = []
for i in range(15):
    v = [Fr(0)] * 16; v[i] = Fr(1); basis.append(v)
basis.append([Fr(1, 7)] * 16)
def Qstd(x, y):
    return sum(a * b for a, b in zip(x, y)) + c * sum(x) * sum(y)
for i in range(16):
    for j in range(16):
        assert Fr(Gn[i][j], Gd) == Qstd(basis[i], basis[j]), (i, j)
# basis matrix det = 1/7 and generates Z^16 + Z(1/7)1 (e16 = 7*b16 - sum e_i)
print('Gram matrix matches |x|^2 + (1/2)(sum x)^2 on basis e1..e15,(1/7)1: OK')
G = [[Fr(Gn[i][j], Gd) for j in range(16)] for i in range(16)]

def det_frac(M):
    M = [row[:] for row in M]; m = len(M); det = Fr(1)
    for col in range(m):
        piv = next((r for r in range(col, m) if M[r][col] != 0), None)
        if piv is None: return Fr(0)
        if piv != col: M[col], M[piv] = M[piv], M[col]; det = -det
        det *= M[col][col]
        for r in range(col + 1, m):
            f = M[r][col] / M[col][col]
            if f:
                for k in range(col, m): M[r][k] -= f * M[col][k]
    return det
detG = det_frac(G)
print('det G =', detG); assert detG == Fr(9, 49)

def inv_frac(M):
    m = len(M); A = [list(map(Fr, row)) + [Fr(int(i == j)) for j in range(m)] for i, row in enumerate(M)]
    for col in range(m):
        piv = next((r for r in range(col, m) if A[r][col] != 0), None)
        if piv is None: return None
        A[col], A[piv] = A[piv], A[col]
        p = A[col][col]
        A[col] = [x / p for x in A[col]]
        for r in range(m):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [x - f * y for x, y in zip(A[r], A[col])]
    return [row[m:] for row in A]

def Qb(x):  # quadratic form in basis coords (Fractions or ints)
    return sum(x[i] * G[i][j] * x[j] for i in range(16) for j in range(16) if x[i] and x[j])

orbits = D['polytope_orbits']
K = len(orbits)
t0 = time.time()

# ---- 2. circumspheres of each orbit representative
centers = []; radii = []; firstsimp = []
for k, P in enumerate(orbits):
    V = [tuple(v) for v in P['vertices_z']]
    assert len(set(V)) == len(V)
    S = [tuple(v) for v in P['triangulation_z'][0]]
    v0 = S[0]
    # 2 (v_i - v0)^T G c = Q(v_i) - Q(v0)
    A = []; b = []
    for vi in S[1:]:
        dvec = [vi[j] - v0[j] for j in range(16)]
        A.append([2 * sum(dvec[i] * G[i][j] for i in range(16)) for j in range(16)])
        b.append(Qb(vi) - Qb(v0))
    Ai = inv_frac(A); assert Ai is not None, 'degenerate first simplex'
    cen = [sum(Ai[i][j] * b[j] for j in range(16)) for i in range(16)]
    r2 = None
    for v in V:
        dv = [v[i] - cen[i] for i in range(16)]
        q = Qb(dv)
        if r2 is None: r2 = q
        assert q == r2, ('vertex off sphere', k)
    centers.append(cen); radii.append(r2)
rmax = max(radii)
print('circumspheres OK; max r^2 =', rmax, float(rmax), ' orbits with max:', [k for k in range(K) if radii[k] == rmax], 't=%.1fs' % (time.time() - t0))

# ---- 3. (B) simplex closure inside each orbit + collect boundary facets
boundary = []   # (k, facet vertex tuple list, affine functional (row, const) with near side >0)
nsimp = 0; nint = 0
for k, P in enumerate(orbits):
    V = [tuple(v) for v in P['vertices_z']]; Vset = set(V)
    simps = [[tuple(v) for v in s] for s in P['triangulation_z']]
    bary = []
    for s in simps:
        assert len(s) == 17 and all(v in Vset for v in s) and len(set(s)) == 17
        M = [[Fr(s[j][i]) for j in range(17)] for i in range(16)] + [[Fr(1)] * 17]
        Mi = inv_frac(M); assert Mi is not None, ('degenerate simplex', k)
        bary.append(Mi)
    nsimp += len(simps)
    fac = {}
    for si, s in enumerate(simps):
        for i in range(17):
            key = frozenset(s[:i] + s[i + 1:])
            fac.setdefault(key, []).append((si, s[i]))
    for si, s in enumerate(simps):
        Mi = bary[si]
        for i in range(17):
            row = Mi[i]
            lam = lambda p: sum(row[j] * p[j] for j in range(16)) + row[16]
            key = frozenset(s[:i] + s[i + 1:])
            partner = any(lam(opp) < 0 for (sj, opp) in fac[key] if sj != si)
            if partner:
                nint += 1; continue
            vals = [lam(p) for p in V]
            assert all(x >= 0 for x in vals), ('facet with no partner and not on boundary', k, si, i)
            boundary.append((k, sorted(key), row))
print('(B) simplex closure OK: %d simplices, %d internal facet-sides, %d boundary simplex facets, t=%.1fs' % (nsimp, nint, len(boundary), time.time() - t0))

# ---- 4. witness isometries: verify exactly
def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def T(A): return [list(r) for r in zip(*A)]
Gint = Gn
iso_cache = {}
def is_iso(U):
    key = tuple(map(tuple, U))
    if key in iso_cache: return iso_cache[key]
    ok = matmul(matmul(T(U), Gint), U) == Gint and abs(det_frac([[Fr(x) for x in r] for r in U])) == 1
    iso_cache[key] = ok
    return ok
def intinv(U):
    Ui = inv_frac([[Fr(x) for x in r] for r in U])
    assert all(x.denominator == 1 for r in Ui for x in r)
    return [[int(x) for x in r] for r in Ui]

# ---- 5. (C) partner polytope for every boundary simplex facet
cert_facets = {}
for k, P in enumerate(orbits):
    V = [tuple(v) for v in P['vertices_z']]
    for f in P['facets']:
        cert_facets.setdefault(k, []).append((frozenset(V[i] for i in f['facet_vertex_indices']), f))
Vs = [[tuple(v) for v in P['vertices_z']] for P in orbits]
done_cache = {}
nchk = 0
for (k, Fv, row) in boundary:
    lam = lambda p: sum(row[j] * p[j] for j in range(16)) + row[16]
    Fset = frozenset(Fv)
    cands = [f for (fs, f) in cert_facets.get(k, []) if Fset <= fs]
    ok = False
    for f in cands:
        U = f['witness_U']; kk = f['neighbor_orbit']
        if not is_iso(U): continue
        for A in (U, intinv(U)):
            W = [tuple(sum(A[i][j] * w[j] for j in range(16)) for i in range(16)) for w in Vs[kk]]
            f0 = Fv[0]
            for w in W:
                t = tuple(f0[i] - w[i] for i in range(16))
                Wt = set(tuple(x[i] + t[i] for i in range(16)) for x in W)
                if not Fset <= Wt: continue
                if all(lam(p) <= 0 for p in Wt):
                    ok = True; break
            if ok: break
        if ok: break
    assert ok, ('no partner polytope for boundary facet', k)
    nchk += 1
print('(C) every boundary simplex facet has a partner polytope on the far side: %d checked, t=%.1fs' % (nchk, time.time() - t0))
print('UPPER BOUND: R_cov^2 <=', rmax)

# ---- 6. lower bound / Delaunay emptiness, enumeration in standard coordinates
from math import floor, ceil, isqrt
def to_std(a):
    return [Fr(a[i]) + Fr(a[15], 7) if i < 15 else Fr(a[15], 7) for i in range(16)]

def lattice_points_within(cs, r2):
    """All (z, j) with Q(cs - z - (j/7)1) <= r2, returned with exact value. cs std coords."""
    out = []
    den = 1
    for x in cs: den = den * x.denominator // __import__('math').gcd(den, x.denominator)
    den = den * 7 // __import__('math').gcd(den, 7)
    Rn = r2 * den * den  # compare integer quantities scaled by den^2
    for j in range(7):
        d = [ (x - Fr(j, 7)) * den for x in cs ]
        d = [int(x) for x in d]  # integers
        # minimal cost per coordinate
        mins = []
        for di in d:
            q = di // den
            mins.append(min((di - q * den) ** 2, (di - (q + 1) * den) ** 2))
        suf = [0] * 17
        for i in range(15, -1, -1): suf[i] = suf[i + 1] + mins[i]
        z = [0] * 16
        def dfs(i, part):
            if i == 16:
                s = sum(d) - den * sum(z)
                val = Fr(sum((d[t] - den * z[t]) ** 2 for t in range(16)), den * den) + c * Fr(s * s, den * den)
                if val <= r2: out.append((tuple(z), j, val))
                return
            budget = Rn - part - suf[i + 1]
            if budget < 0: return
            lo = (d[i] - isqrt(int(budget))) // den - 1
            hi = (d[i] + isqrt(int(budget))) // den + 1
            for zi in range(lo, hi + 1):
                e = (d[i] - den * zi) ** 2
                if part + e + suf[i + 1] <= Rn:
                    z[i] = zi; dfs(i + 1, part + e)
        dfs(0, 0)
    return out

bad = 0
for k in range(K):
    cs = to_std(centers[k])
    pts = lattice_points_within(cs, radii[k])
    inside = [p for p in pts if p[2] < radii[k]]
    on = [p for p in pts if p[2] == radii[k]]
    if inside or len(on) != len(Vs[k]):
        bad += 1
        print('orbit', k, 'NOT empty-sphere Delaunay: inside', len(inside), 'on', len(on), 'verts', len(Vs[k]))
    if k == 0 or k % 30 == 0:
        print('  emptiness orbit', k, 'ok t=%.1fs' % (time.time() - t0)); sys.stdout.flush()
print('Delaunay emptiness: %d orbits failed' % bad)
kmax = [k for k in range(K) if radii[k] == rmax]
lower_ok = all(not [p for p in lattice_points_within(to_std(centers[k]), rmax) if p[2] < rmax] for k in kmax[:1])
print('LOWER BOUND (deep hole sphere empty):', lower_ok)

# ---- 7. minimum and kissing number (enumerate Q(v) <= 3/2 around 0)
mn = lattice_points_within([Fr(0)] * 16, Fr(3, 2))
nz = [p for p in mn if p[2] > 0]
m = min(p[2] for p in nz)
print('lambda1^2 =', m, ' kissing =', sum(1 for p in nz if p[2] == m))

# ---- 8. density
from decimal import Decimal, getcontext
getcontext().prec = 60
PI = Decimal('3.14159265358979323846264338327950288419716939937510582097494')
R2 = Decimal(rmax.numerator) / Decimal(rmax.denominator)
kappa16 = PI ** 8 / Decimal(40320)
theta = kappa16 * R2 ** 8 / (Decimal(detG.numerator) / Decimal(detG.denominator)).sqrt()
print('R_cov^2 =', rmax, ' Theta_16 =', theta)
