#!/usr/bin/env python3
"""Gate clean-room check of the 6-facet claim (D-056 Theorem 4b).

Written by the gate referee without reading verify_x58_py.py, verify_x58_cpp.cpp
or generate_and_search.cpp. Standard library only; exact arithmetic (int, Fraction).

Claim under test: a minimal covering polytope P in R^3 (for a full-rank lattice)
with exactly 6 facets is a parallelepiped (hence a lattice tile).

Proof skeleton (re-derived by hand by the gate referee; this script checks the finite
and algebraic steps):
  S1 (from CFK arXiv:2606.14442 proof of Thm 2.7, re-derived): at every vertex v,
      |I(v)| = 3 and with J(v) = complement of I(v),
      cone{x : <a_j,x> >= 0, j in J} is contained in fcone(P,v) = {x : <a_i,x> <= 0, i in I}.
      By Farkas: pos{a_i : i in I} is contained in pos{-a_j : j in J}.     (STAR)
  S2 P is simple; its dual is a simplicial 2-sphere on 6 vertices.
  S3 enumerate all simplicial 2-spheres on 6 labelled vertices (part A).
  S4 complementary vertex pairs force antiparallel facet matchings; facets
      that share a vertex of P cannot be antiparallel (part B).
  S5 survivors are combinatorial cubes with three antiparallel facet pairs,
      i.e. parallelepipeds (part B); part C is an exact geometric cross-check of
      (STAR) on random rational hexahedra; part D checks the parallelotope step.
"""
import itertools
import random
import sys
from fractions import Fraction as Fr

FAILS = []


def check(cond, msg):
    if not cond:
        FAILS.append(msg)
        print("  FAIL:", msg)
    return cond


# ---------------------------------------------------------------- part A
def is_simplicial_2sphere(tris, n=6):
    """tris: list of 3-subsets of range(n). Checks a closed connected
    combinatorial surface (every edge in exactly 0 or 2 triangles, each vertex
    link a single cycle) with Euler characteristic 2, using all n vertices."""
    edges = {}
    for t in tris:
        for e in itertools.combinations(sorted(t), 2):
            edges[e] = edges.get(e, 0) + 1
    if any(c != 2 for c in edges.values()):
        return False
    verts = set(x for t in tris for x in t)
    if len(verts) != n:
        return False
    # vertex links must be single cycles
    for v in range(n):
        link = [tuple(sorted(set(t) - {v})) for t in tris if v in t]
        if not link:
            return False
        adj = {}
        for a, b in link:
            adj.setdefault(a, []).append(b)
            adj.setdefault(b, []).append(a)
        if any(len(x) != 2 for x in adj.values()):
            return False
        start = link[0][0]
        seen = {start}
        stack = [start]
        while stack:
            u = stack.pop()
            for w in adj[u]:
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        if len(seen) != len(adj):
            return False
    # connectivity of the surface
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for t in tris:
            if u in t:
                for w in t:
                    if w not in seen:
                        seen.add(w)
                        stack.append(w)
    if len(seen) != n:
        return False
    V, E, F = n, len(edges), len(tris)
    return V - E + F == 2


def canon(tris, n=6):
    best = None
    for p in itertools.permutations(range(n)):
        key = tuple(sorted(tuple(sorted(p[x] for x in t)) for t in tris))
        if best is None or key < best:
            best = key
    return best


def part_A():
    print("[A] Enumerating simplicial 2-spheres on 6 labelled vertices")
    all_tris = [frozenset(t) for t in itertools.combinations(range(6), 3)]
    # a simplicial 2-sphere with V=6 has E=3V-6=12, F=2V-4=8; but we do not
    # assume this: we scan every triangle count F from 4 to 20.
    spheres = []
    for F in range(4, 21):
        cnt = 0
        for sub in itertools.combinations(all_tris, F):
            if is_simplicial_2sphere(sub):
                spheres.append(sub)
                cnt += 1
        if cnt:
            print(f"    F={F}: {cnt} labelled spheres")
    classes = {}
    for s in spheres:
        classes.setdefault(canon(s), []).append(s)
    print(f"    labelled spheres: {len(spheres)}; isomorphism classes: {len(classes)}")
    for k in classes:
        deg = sorted(sum(1 for t in k if v in t) for v in range(6))
        print(f"      class with vertex-degree (=facet-size) multiset {deg}, {len(classes[k])} labellings")
    check(len(classes) == 2, "expected exactly 2 combinatorial types of simple 3-polytopes with 6 facets")
    return spheres, classes


# ---------------------------------------------------------------- part B
def matchings(T, Tc, share):
    """Bijections s: T -> Tc with i and s(i) not sharing a polytope vertex."""
    T = sorted(T)
    out = []
    for perm in itertools.permutations(sorted(Tc)):
        if all(not share[(i, j)] for i, j in zip(T, perm)):
            out.append(dict(zip(T, perm)))
    return out


def analyse_labelled(tris):
    """tris = vertices of P (as facet triples). Returns status string."""
    facets = range(6)
    share = {}
    for i in facets:
        for j in facets:
            share[(i, j)] = any(i in t and j in t for t in tris)
    trisets = set(frozenset(t) for t in tris)
    comp_pairs = [(t, frozenset(facets) - t) for t in trisets if frozenset(facets) - t in trisets]
    if not comp_pairs:
        return "no-complementary-pair", None
    forced = {}  # antiparallel partner relation, must be a consistent involution
    for T, Tc in comp_pairs:
        ms = matchings(T, Tc, share)
        if not ms:
            return "eliminated", (sorted(T), sorted(Tc))
        if len(ms) > 1:
            return "ambiguous", (sorted(T), sorted(Tc), ms)
        for i, j in ms[0].items():
            for a, b in ((i, j), (j, i)):
                if forced.get(a, b) != b:
                    return "inconsistent", (a, b, forced.get(a))
                forced[a] = b
    if len(forced) == 6:
        pairs = sorted(set(tuple(sorted(p)) for p in forced.items()))
        # each vertex must contain exactly one facet from each pair
        ok = all(all(len(set(t) & set(p)) == 1 for p in pairs) for t in tris)
        return ("parallelepiped" if ok else "bad-pairs"), pairs
    return "partial", forced


def part_B(spheres):
    print("[B] Complementary-vertex / antiparallel-facet elimination on every labelling")
    stats = {}
    for s in spheres:
        deg = tuple(sorted(sum(1 for t in s if v in t) for v in range(6)))
        status, info = analyse_labelled([tuple(t) for t in s])
        stats.setdefault((deg, status), 0)
        stats[(deg, status)] += 1
    for (deg, status), c in sorted(stats.items()):
        print(f"    facet sizes {list(deg)}: {status} x{c}")
    cube = (4, 4, 4, 4, 4, 4)
    wedge = (3, 3, 4, 4, 5, 5)
    check(all(st == "parallelepiped" for (d, st) in stats if d == cube),
          "every combinatorial-cube labelling must be forced to three antiparallel pairs")
    check(all(st == "eliminated" for (d, st) in stats if d == wedge),
          "every pentagonal-wedge labelling must be eliminated")
    check(set(d for (d, _) in stats) == {cube, wedge}, "unexpected combinatorial type")


# ---------------------------------------------------------------- part C
def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


def solve3(cols, b):
    """Solve sum_k x_k cols[k] = b exactly (Cramer)."""
    M = [[cols[k][r] for k in range(3)] for r in range(3)]
    D = det3(M)
    if D == 0:
        return None
    xs = []
    for k in range(3):
        Mk = [row[:] for row in M]
        for r in range(3):
            Mk[r][k] = b[r]
        xs.append(Fr(det3(Mk), D))
    return xs


def vertices_of(A, b):
    """Exact vertex enumeration of {x : A x <= b}; returns {vertex: active set}."""
    m = len(A)
    verts = {}
    for tri in itertools.combinations(range(m), 3):
        M = [A[i] for i in tri]  # rows: A_tri x = b_tri (Cramer)
        D = det3(M)
        if D == 0:
            continue
        x = []
        for k in range(3):
            Mk = [row[:] for row in M]
            for r in range(3):
                Mk[r][k] = b[tri[r]]
            x.append(Fr(det3(Mk), D))
        if all(sum(A[i][c] * x[c] for c in range(3)) <= b[i] for i in range(m)):
            act = frozenset(i for i in range(m) if sum(A[i][c] * x[c] for c in range(3)) == b[i])
            verts[tuple(x)] = act
    return verts


def in_pos(vec, gens):
    """Is vec in pos(gens) (exactly 3 gens, linearly independent)?"""
    x = solve3(gens, vec)
    if x is None:
        return None
    return all(c >= 0 for c in x)


def star_holds(A, verts):
    m = len(A)
    for v, act in verts.items():
        if len(act) != 3:
            return False  # non-simple: S1 already forbids (|I(v)|=3 forced)
        comp = [j for j in range(m) if j not in act]
        if len(comp) != 3:
            return False
        gens = [[-A[j][c] for c in range(3)] for j in comp]
        for i in act:
            r = in_pos(A[i], gens)
            if not r:
                return False
    return True


def is_parallelepiped(A):
    # three pairs of antiparallel normals (normals given as integer vectors; compare directions)
    m = len(A)
    used = set()
    for i in range(m):
        if i in used:
            continue
        found = False
        for j in range(m):
            if j != i and j not in used:
                # antiparallel: A[j] = -t A[i], t>0
                cr = [A[i][1] * A[j][2] - A[i][2] * A[j][1],
                      A[i][2] * A[j][0] - A[i][0] * A[j][2],
                      A[i][0] * A[j][1] - A[i][1] * A[j][0]]
                dot = sum(A[i][c] * A[j][c] for c in range(3))
                if cr == [0, 0, 0] and dot < 0:
                    used |= {i, j}
                    found = True
                    break
        if not found:
            return False
    return True


def part_C(trials=4000, seed=20261202):
    print("[C] Exact cross-check of (STAR) on random rational 6-facet polytopes")
    rng = random.Random(seed)
    counts = {"pp_star": 0, "pp_nostar": 0, "npp_star": 0, "npp_nostar": 0, "skipped": 0}
    types = {}
    for t in range(trials):
        mode = t % 4
        if mode == 3:
            # truncated triangular prism (pentagonal-wedge type when the cut is small):
            # x>=0, y>=0, x+y<=6, 0<=z<=6, plus a random cut near the vertex (6,0,6)
            A = [[-1, 0, 0], [0, -1, 0], [1, 1, 0], [0, 0, -1], [0, 0, 1],
                 [rng.randint(1, 4), rng.randint(-2, 1), rng.randint(1, 4)]]
            vx = [6, 0, 6]
            b = [0, 0, 6, 0, 6, sum(A[5][c] * vx[c] for c in range(3)) - rng.randint(1, 3)]
        elif mode == 0:
            # parallelepiped: random independent normals n1,n2,n3, opposite pairs
            N = [[rng.randint(-4, 4) for _ in range(3)] for _ in range(3)]
            if det3(N) == 0:
                counts["skipped"] += 1
                continue
            A = N + [[-x for x in r] for r in N]
            b = [rng.randint(1, 5) for _ in range(3)] + [rng.randint(1, 5) for _ in range(3)]
        else:
            # perturbed cube normals / random 6 normals around the cube ones
            base = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [-1, 0, 0], [0, -1, 0], [0, 0, -1]]
            s = 3 if mode == 1 else 6
            A = [[c * s + rng.randint(-s + 1, s - 1) for c in r] for r in base]
            b = [rng.randint(s, 3 * s) for _ in range(6)]
        verts = vertices_of(A, b)
        # need a bounded full-dimensional polytope whose 6 inequalities are all facets
        facet_ok = True
        for i in range(6):
            on = [v for v, act in verts.items() if i in act]
            if len(on) < 3:
                facet_ok = False
                break
            # affinely independent points on facet i (3 non-collinear)
            pts = on
            good = False
            for p, q, r in itertools.combinations(pts, 3):
                u = [q[c] - p[c] for c in range(3)]
                w = [r[c] - p[c] for c in range(3)]
                cr = [u[1] * w[2] - u[2] * w[1], u[2] * w[0] - u[0] * w[2], u[0] * w[1] - u[1] * w[0]]
                if cr != [0, 0, 0]:
                    good = True
                    break
            if not good:
                facet_ok = False
                break
        # boundedness: positive hull of normals must be R^3; with 6 facets and
        # >= 4 vertices spanning 3D plus facet check, test via each coordinate direction
        if not facet_ok or len(verts) < 4:
            counts["skipped"] += 1
            continue
        bounded = True
        for d in ([1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]):
            # d must be a nonnegative combination of some 3 normals
            if not any(in_pos(d, [A[i], A[j], A[k]]) for i, j, k in itertools.combinations(range(6), 3)):
                bounded = False
                break
        if not bounded:
            counts["skipped"] += 1
            continue
        simple = all(len(a) == 3 for a in verts.values())
        fsz = tuple(sorted(sum(1 for a in verts.values() if i in a) for i in range(6)))
        key = (len(verts), simple, fsz)
        types[key] = types.get(key, 0) + 1
        pp = is_parallelepiped(A)
        st = star_holds(A, verts)
        counts[("pp_" if pp else "npp_") + ("star" if st else "nostar")] += 1
    print("    realised (|V|, simple) types:", dict(sorted(types.items())))
    print("    counts:", counts)
    check(counts["npp_star"] == 0, "(STAR) at every vertex must force a parallelepiped")
    check(counts["pp_nostar"] == 0, "parallelepipeds must satisfy (STAR) at every vertex")
    check(counts["pp_star"] > 100 and counts["npp_nostar"] > 100, "too few usable samples")


# ---------------------------------------------------------------- part D
def part_D(trials=3000, seed=7):
    """Step: [0,1]^n with lattice L; any nonzero z in L with |z_i|<1 gives a vertex
    v with v - z in [0,1]^n and Act(v - z) subset of Act(v), i.e.
    fcone(P,v) subset of fcone(P,v-z) (violating CFK Cor 2.5 (fcone_condition))."""
    print("[D] Parallelotope step: short lattice vector => cone containment at a vertex")
    rng = random.Random(seed)
    n_ok = 0
    for _ in range(trials):
        n = rng.randint(1, 5)
        z = [Fr(rng.randint(-9, 9), 10) for _ in range(n)]
        if all(c == 0 for c in z):
            continue
        v = [Fr(1) if c >= 0 else Fr(0) for c in z]
        w = [v[i] - z[i] for i in range(n)]
        if not check(all(0 <= c <= 1 for c in w), f"v - z not in cube: {z}"):
            continue
        # active constraints: ('lo',i): x_i>=0 tight ; ('hi',i): x_i<=1 tight
        act = lambda p: {(('lo', i) if p[i] == 0 else ('hi', i)) for i in range(n) if p[i] in (0, 1)}
        A_v, A_w = act(v), act(w)
        check(A_w <= A_v, f"Act(v-z) not subset of Act(v): z={z}")
        # fcone(P,p) = {x : constraints in Act(p) hold with rhs 0}; fewer constraints => bigger cone
        n_ok += 1
    print(f"    {n_ok} random (n, z) instances checked")


def main():
    spheres, classes = part_A()
    part_B(spheres)
    part_C()
    part_D()
    print()
    if FAILS:
        print(f"GATE 6-FACET CHECK: FAIL ({len(FAILS)} failures)")
        sys.exit(1)
    print("GATE 6-FACET CHECK: PASS")


if __name__ == "__main__":
    main()
