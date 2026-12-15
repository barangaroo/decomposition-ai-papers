#!/usr/bin/env python3
"""Second, independently written exact verifier for chi(R^d, [1, l]) <= k lattice colourings.

Standard library only; exact rationals.  Colouring: Voronoi cells of the lattice
Lambda = B Z^d, coloured by cosets of S = H Z^d (k = |det H| colours).  If p, q lie in cells
of the same colour but different cells, q - p is in s + 2V for some s in S \ {0}, so
|q - p| >= dist(s, 2V).  After scaling the diameter D = 2R below 1, the colouring avoids
every distance in [1, l] as soon as dist(s, 2V) > l * D for all s in S \ {0}.

Steps (all exact):
 1. Delaunay triangulation: the one in the certificate if present, otherwise the Kuhn
    triangulation in the given basis (valid for lattices of Voronoi's first kind).  Either
    way it is PROVED to be a Delaunay triangulation by indep_delaunay_verify.verify_simplices
    (empty spheres, facet pairing mod Z^d, volume sum = d!).  This gives R^2 and the full
    vertex set W of the Voronoi cell V (W = {c_T - v : T a Delaunay simplex, v in T}).
 2. Every s = H z != 0 with |s|^2 <= (1 + l)^2 D^2 is enumerated exactly (larger s satisfy
    dist(s, 2V) >= |s| - D > l D automatically).
 3. For each such s (up to sign) a separating vector u is checked:
       gap = <u, s> - 2 max_{w in W} <u, w>  > 0   and   gap^2 > l^2 D^2 <u, u>,
    which proves dist(s, 2V) >= gap / |u| > l D.  The u's are search hints (any u works);
    they are produced by gen_interval_hints.py and only their exact check matters.
Usage: python3 indep_interval_verify.py CERT.json HINTS.json
"""
import json, math, sys, time, itertools
from fractions import Fraction as Fr
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from indep_delaunay_verify import ldl, det, qf, points_within, verify_simplices, circum


def kuhn(d):
    out = []
    for perm in itertools.permutations(range(d)):
        v = [0] * d; S = [tuple(v)]
        for i in perm: v[i] += 1; S.append(tuple(v))
        out.append(S)
    return out

def bil(G, a, b):
    n = len(a); return sum(a[i] * G[i][j] * b[j] for i in range(n) for j in range(n))

def voronoi_vertices(G, simps):
    W = set()
    for S in simps:
        c, _ = circum(G, [tuple(v) for v in S])
        for v in S: W.add(tuple(c[i] - v[i] for i in range(len(c))))
    return sorted(W)

def check(cert_path, hints_path=None, out_hints=None):
    t0 = time.time()
    d = json.load(open(cert_path)); n = len(d['G_num']); den = d['G_den']
    G = [[int(x) for x in r] for r in d['G_num']]           # Gram up to the factor 1/den
    H = [[int(x) for x in r] for r in d['H_int']]
    ell = Fr(d['interval_ell'])
    k = abs(det(H))
    D_, Mu = ldl(G)
    hint = d.get('certificate_hints', {}).get('delaunay_simplices_z')
    simps = hint if hint else kuhn(n)
    R2, info = verify_simplices(G, D_, Mu, simps)         # proves the triangulation is Delaunay
    W = voronoi_vertices(G, simps)
    D2 = 4 * R2                                            # in units of G (factor 1/den cancels in ratios)
    # sublattice Gram and short vectors
    GS = [[bil(G, [H[r][i] for r in range(n)], [H[r][j] for r in range(n)]) for j in range(n)] for i in range(n)]
    DS, MuS = ldl(GS)
    bound = (1 + ell) ** 2 * D2
    zs = [z for z in points_within(DS, MuS, [Fr(0)] * n, bound) if any(z)]
    crit = {}
    for z in zs:
        s = tuple(sum(H[i][j] * z[j] for j in range(n)) for i in range(n))
        neg = tuple(-x for x in s)
        if neg not in crit: crit[s] = True
    crit = list(crit)
    if out_hints is not None:
        json.dump({'W': [[str(x) for x in w] for w in W], 'crit': [list(s) for s in crit], 'D2': str(D2), 'ell': str(ell), 'G': G}, open(out_hints, 'w'))
        print(f"wrote search data for {len(crit)} critical vectors to {out_hints}"); return
    U = {tuple(s): [Fr(x) for x in u] for s, u in json.load(open(hints_path))['u']}
    worst = None
    for s in crit:
        u = U.get(tuple(s))
        if u is None: raise ValueError(f"no separating vector for s = {s}")
        h = 2 * max(bil(G, u, w) for w in W)
        gap = bil(G, u, s) - h
        uu = bil(G, u, u)
        if not (gap > 0 and gap * gap > ell * ell * D2 * uu): raise ValueError(f"separation fails for s = {s}")
        r = gap * gap / (D2 * uu)                           # (dist bound / D)^2
        worst = r if worst is None or r < worst else worst
    print(f"VERIFIED {d.get('name')}: chi(R^{n}, [1, {ell}]) <= {k}")
    print(f"  Delaunay: {info};  {len(W)} Voronoi vertices;  R^2 = {R2 / den}")
    print(f"  {len(crit)} critical sublattice vectors (up to sign), all separated;  certified dist/D >= {math.sqrt(float(worst)):.9f} > {float(ell)}   [{time.time() - t0:.1f}s]")
    sys.stdout.flush()

if __name__ == '__main__':
    if sys.argv[1] == '--dump':
        check(sys.argv[2], out_hints=sys.argv[3])
    else:
        check(sys.argv[1], sys.argv[2])
