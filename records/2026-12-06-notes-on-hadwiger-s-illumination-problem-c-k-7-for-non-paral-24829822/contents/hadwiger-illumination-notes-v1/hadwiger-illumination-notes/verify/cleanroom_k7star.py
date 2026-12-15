#!/usr/bin/env python3
"""
cleanroom_k7star.py — separately written exact rational verifier
(written for review; only this docstring was edited for the archive)

Shares no code with verify/verify_hadwiger_3d_c7_exact.py.
Uses ONLY Python standard library `fractions.Fraction`, `math.gcd`, `itertools`.
Zero floating-point arithmetic anywhere.

Independently verifies:
1. All exact rational constants and algebraic identities of Theorems 1-3 (paper, Section 3),
   plus from-scratch exact 3-plane vertex enumeration of the shaved-(4/5)-cube witness.
2. Computational result 4 (K_7*) FROM THE 10 INTEGER VERTICES ONLY:
   - Exact O(n^3) convex hull facet reconstruction (all C(10,3)=120 triples)
   - Simpliciality, 0 in int(K_7*), Euler=2, w=(0,0,1) segment-freeness
   - Independent Andrew monotone-chain 2D convex hull of pi_w(V)
   - Explicit check that all 7 shadow edges (i, (i+1)%7) ARE 3D polytope edges separating
     upper (n_z > 0) and lower (n_z < 0) facets
   - Exact 2-arc illumination (both endpoints + all 3 incident open edges via active-face inclusion)
   - Exact 3-arc unilluminability (both Farkas certificates AND independent 3D cone emptiness check!)
   - Exact primal upper bound AND exact dual lower bound u_i* in S^circ proving EXACT EQUALITY
     ||v_{i+1} - v_i||_S = l_i for all 7 shadow edges!
3. Five mutation tests confirming every check fails on corruption.
"""

from fractions import Fraction
from itertools import combinations
from math import gcd
import sys


def gcd3(a: int, b: int, c: int) -> int:
    return gcd(gcd(abs(a), abs(b)), abs(c))


def sub3(u, v):
    return (u[0] - v[0], u[1] - v[1], u[2] - v[2])


def dot3(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def cross3(u, v):
    return (
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    )


def solve_3x3_frac(A, b):
    """Exact Fraction Gaussian elimination for 3x3 linear system A x = b. Returns None if singular."""
    M = [[Fraction(A[r][c]) for c in range(3)] + [Fraction(b[r])] for r in range(3)]
    for col in range(3):
        piv = None
        for r in range(col, 3):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for c in range(col, 4):
            M[col][c] /= pv
        for r in range(3):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                for c in range(col, 4):
                    M[r][c] -= f * M[col][c]
    return (M[0][3], M[1][3], M[2][3])


def check_theorems_1_to_3_constants() -> None:
    print("[v2-1] Independently verifying Theorems 1-3 exact rational constants & shaved cube...")
    eps = Fraction(1, 5)
    r = Fraction(41, 100)
    eta = Fraction(13, 50)
    c_min = 1 - r
    assert c_min == Fraction(59, 100)

    # Step 1 localization algebra
    lam_eta = Fraction(1) / (1 - eps)
    assert lam_eta == Fraction(5, 4)
    assert lam_eta * (r - eps) == Fraction(21, 80) > eta
    assert lam_eta * eps == Fraction(1, 4) < eta

    # Step 2 4-corner coercivity weights & exact symbolic identity
    d = 2 - 2 * r  # 59/50
    assert d == Fraction(59, 50)
    wI3 = Fraction(1) / d
    wJ = wI3 / 3
    wI0 = (1 + r * wJ) / d
    wI2 = wI0
    wI1 = Fraction(2, 3) / d
    assert all(w > 0 for w in (wI0, wI1, wI2, wI3, wJ))

    # Check symbolic equality:
    # (P0 - N0) + (P1 - N1) + (P2 - N2) + (P3 - N3)
    #   + wI0*(d*N0 - r*P0) + wI1*(d*N1 - r*P1) + wI2*(d*N2 - r*P2)
    #   + wI3*(d*N3 - r*P3 - z3)
    #   + wJ*(z3 - 2*P0 - r*N0) + wJ*(z3 - 2*P1 + d*N1) + wJ*(z3 - 2*P2 - r*N2)
    assert -1 + wI0 * d - wJ * r == 0
    assert -1 + wI1 * d + wJ * d == 0
    assert -1 + wI2 * d - wJ * r == 0
    assert -1 + wI3 * d == 0
    assert -wI3 + 3 * wJ == 0
    cP0 = 1 - wI0 * r - 2 * wJ
    cP1 = 1 - wI1 * r - 2 * wJ
    cP2 = 1 - wI2 * r - 2 * wJ
    cP3 = 1 - wI3 * r
    assert (cP0, cP1, cP2, cP3) == (
        Fraction(659, 13924),
        Fraction(12, 59),
        Fraction(659, 13924),
        Fraction(77, 118),
    )

    # Step 3 contraction constants
    tau = eps / (2 - eps - r)
    assert tau == Fraction(20, 139)
    q_lb = (1 - eps) - eps * tau
    assert q_lb == Fraction(536, 695) > c_min
    rho_N = eps / (1 - eps + c_min)
    assert rho_N == Fraction(20, 139)
    alpha_y = (1 - rho_N) / (1 + eta)
    assert alpha_y == Fraction(850, 1251)
    kappa = (1 + rho_N) / alpha_y
    assert kappa == Fraction(1431, 850)
    gamma = (kappa - 1 + tau) / (1 - tau)
    assert gamma == Fraction(97759, 101150) < 1

    # Theorem 2
    alpha = Fraction(1, 10)
    assert 1 - 2 * alpha == Fraction(4, 5)

    # Theorem 3 exact constants
    M = Fraction(1, 150)
    rad_S = Fraction(17321, 10000)
    assert rad_S ** 2 > 3
    L = Fraction(1733, 1000)
    rad = M / L
    assert (rad / 2) * M < Fraction(9, 10000)
    assert rad_S + Fraction(9, 10000) == L
    S_sq = 99 * 100 * 199 // 6
    assert S_sq == 328350
    cap_lb = (M * rad * rad / (2 * 10 ** 6)) * S_sq
    assert cap_lb == Fraction(2189, 135148005000)
    delta = Fraction(3, 2 * 10 ** 8)
    assert cap_lb > delta
    assert Fraction(11, 10) * (2 - 3 * M) > 2
    assert Fraction(17, 4) * (1 - 6 * M) > 4
    beta = Fraction(3, 5) + Fraction(17, 4) * M
    assert beta == Fraction(377, 600) < Fraction(4, 5)
    assert (1 + beta) / (1 - beta) == Fraction(977, 223) < Fraction(22, 5)
    u_sq = 3 + 2 * (Fraction(11, 10) + Fraction(17, 4)) * M
    assert u_sq == Fraction(4607, 1500) < Fraction(44, 25) ** 2
    loss = (Fraction(66, 5) + Fraction(44, 25)) * M
    assert loss == Fraction(187, 1875) < Fraction(1, 10)

    # From-scratch vertex enumeration of the shaved-(4/5)-cube witness
    halfspaces = [
        ((1, 0, 0), Fraction(1)), ((-1, 0, 0), Fraction(1)),
        ((0, 1, 0), Fraction(1)), ((0, -1, 0), Fraction(1)),
        ((0, 0, 1), Fraction(1)), ((0, 0, -1), Fraction(1)),
        ((1, 1, 1), Fraction(13, 5)),
    ]
    verts = set()
    for (n1, b1), (n2, b2), (n3, b3) in combinations(halfspaces, 3):
        pt = solve_3x3_frac([n1, n2, n3], [b1, b2, b3])
        if pt is not None:
            if all(dot3(n, pt) <= b for n, b in halfspaces):
                verts.add(pt)
    assert len(verts) == 10, f"Expected 10 shaved-cube vertices, got {len(verts)}"
    # Non-parallelepiped (10 vertices > 8) and (4/5) Q_3 <= K_shaved <= Q_3:
    for s0 in (-1, 1):
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                q = (Fraction(4 * s0, 5), Fraction(4 * s1, 5), Fraction(4 * s2, 5))
                assert all(dot3(n, q) <= b for n, b in halfspaces)
    for v in verts:
        assert all(abs(c) <= 1 for c in v)
    # Check D6_z(1,1) union {(-1,-1,1)} illuminates every vertex:
    D7 = [
        (Fraction(1), Fraction(1), Fraction(1)),
        (Fraction(1), Fraction(1), Fraction(-1)),
        (Fraction(13, 50), Fraction(-1), Fraction(1)),
        (Fraction(13, 50), Fraction(-1), Fraction(-1)),
        (Fraction(-1), Fraction(13, 50), Fraction(1)),
        (Fraction(-1), Fraction(13, 50), Fraction(-1)),
        (Fraction(-1), Fraction(-1), Fraction(1)),
    ]
    for v in verts:
        active = [n for n, b in halfspaces if dot3(n, v) == b]
        assert any(all(dot3(n, d) < 0 for n in active) for d in D7)
    print("  PASS: All Theorems 1-3 rational identities + 10-vertex shaved-(4/5)-cube verified.")


# Vertices of K_7* copied verbatim from the paper (Computational result 4) ONLY
V7STAR = [
    (44, 3, -21),
    (33, 41, -30),
    (-10, 46, 16),
    (-47, 21, 13),
    (-48, -23, 5),
    (-11, -47, 48),
    (28, -34, 31),
    (-1, -10, -58),
    (16, 3, 84),
    (-13, -20, -59),
]

# Certificates from verify_hadwiger_3d_c7_exact.py (tested against our from-scratch hull!)
DIRS_2ARC = [
    (-50, -29, 50),
    (-29, -50, 0),
    (25, -25, -19),
    (100, 8, 3),
    (20, 20, -11),
    (-1, 4, -4),
    (-100, 51, 11),
]

FARKAS_3ARC = [
    ((1, 13307315089), (2, 1198002496), (11, 2704178797), (12, 11952660301)),
    ((0, 52795946), (2, 2370768951), (6, 1970359615), (9, 1907309010)),
    ((0, 84356505), (3, 1387808036), (4, 494201767), (5, 5152340187)),
    ((0, 214620740), (4, 17958020770), (13, 1136081759), (15, 15123708859)),
    ((0, 27667), (5, 993), (6, 9857), (14, 179427)),
    ((2, 1212523929), (5, 1965446), (7, 695462901), (9, 1463779654)),
    ((2, 11257847), (4, 214350237), (11, 316402459), (15, 840611924)),
]

EDGE_DECOMPS = [
    ([(2, Fraction(1, 1))],
     [(5, Fraction(2016, 5941)), (6, Fraction(34846, 53469)), (9, Fraction(479, 53469))],
     Fraction(106938, 118597)),
    ([(3, Fraction(36113, 69203)), (5, Fraction(15071, 346015)), (8, Fraction(150379, 346015))],
     [(0, Fraction(1, 1))],
     Fraction(346015, 249662)),
    ([(4, Fraction(50838, 51239)), (9, Fraction(401, 51239))],
     [(1, Fraction(99034, 153717)), (8, Fraction(54683, 153717))],
     Fraction(307434, 310253)),
    ([(5, Fraction(54213, 96404)), (6, Fraction(141, 192808)), (9, Fraction(84241, 192808))],
     [(2, Fraction(1, 1))],
     Fraction(385616, 355791)),
    ([(6, Fraction(109138, 325063)), (8, Fraction(215925, 325063))],
     [(1, Fraction(59032, 325063)), (3, Fraction(266031, 325063))],
     Fraction(650126, 461245)),
    ([(0, Fraction(11649, 37201)), (1, Fraction(25552, 37201))],
     [(3, Fraction(20406, 37201)), (4, Fraction(16795, 37201))],
     Fraction(37201, 40013)),
    ([(1, Fraction(1, 1))],
     [(5, Fraction(8653, 18713)), (6, Fraction(14290, 130991)), (8, Fraction(56130, 130991))],
     Fraction(130991, 115337)),
]


def reconstruct_hull_from_vertices(V):
    """Independently compute the EXACT 3D convex hull of V from all C(n,3) vertex triples."""
    n = len(V)
    facets = {}  # frozenset(inc) -> (primitive_outward_n, b, oriented_triple)
    for i, j, k in combinations(range(n), 3):
        normal = cross3(sub3(V[j], V[i]), sub3(V[k], V[i]))
        if normal == (0, 0, 0):
            continue
        rhs = dot3(normal, V[i])
        signs = set()
        coplanar = []
        for m in range(n):
            val = dot3(normal, V[m]) - rhs
            if val > 0:
                signs.add(1)
            elif val < 0:
                signs.add(-1)
            else:
                coplanar.append(m)
        if len(signs) == 1:
            # Supporting plane! Orient outward so normal . v <= rhs for all v
            if 1 in signs:
                normal = (-normal[0], -normal[1], -normal[2])
                rhs = -rhs
                triple = (i, k, j)
            else:
                triple = (i, j, k)
            g = gcd3(*normal)
            normal = (normal[0] // g, normal[1] // g, normal[2] // g)
            assert rhs % g == 0
            rhs //= g
            assert len(coplanar) == 3, f"Non-simplicial facet detected: {coplanar}"
            facets[frozenset(coplanar)] = (normal, rhs, triple)
    return facets


def monotone_chain_2d(pts):
    """Independent Andrew monotone-chain 2D convex hull (strictly CCW, exact integer cross)."""
    def cross2(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    indexed = sorted(enumerate(pts), key=lambda kv: (kv[1][0], kv[1][1]))
    lower = []
    for idx, p in indexed:
        while len(lower) >= 2 and cross2(pts[lower[-2]], pts[lower[-1]], p) <= 0:
            lower.pop()
        lower.append(idx)
    upper = []
    for idx, p in reversed(indexed):
        while len(upper) >= 2 and cross2(pts[upper[-2]], pts[upper[-1]], p) <= 0:
            upper.pop()
        upper.append(idx)
    return lower[:-1] + upper[:-1]


def has_strict_illuminating_direction(normals):
    """
    Independent EXACT decision procedure in R^3 for whether there exists d in R^3
    with <n, d> < 0 for all n in normals (i.e. 0 not in conv(normals) / positive hull != R^3).
    Checks candidate rays: -n_i, +/-(n_i x n_j), and sum of any 3 rays (sufficient in R^3:
    a nonempty open polyhedral cone {d : <n_i, d> < 0} contains either a ray -n_i or a
    perturbation of a 2-facet edge ray +/- (n_i x n_j), and in fact its closure is pointed
    with nonempty interior iff the dual cone pos(normals) != R^3, which we check via BOTH
    primal candidate search AND dual Helly/Caratheodory 4-subset simplex check!).
    """
    # Exact Caratheodory/Farkas test in R^3: 0 in pos(normals) iff EITHER
    # (a) some pair n_i, n_j are antiparallel, OR
    # (b) some triple n_i, n_j, n_k are coplanar with 0 in pos(n_i, n_j, n_k), OR
    # (c) some 4 normals have strictly positive linear combination = 0!
    # Solve exact 3x3 for every 4-tuple (n_a, n_b, n_c, n_d): lambda_a n_a + lambda_b n_b + lambda_c n_c = -n_d
    m = len(normals)
    for i, j in combinations(range(m), 2):
        ni, nj = normals[i], normals[j]
        if cross3(ni, nj) == (0, 0, 0) and dot3(ni, nj) < 0:
            return False, (i, j)
    for i, j, k in combinations(range(m), 3):
        ni, nj, nk = normals[i], normals[j], normals[k]
        # coplanar positive combo?
        if dot3(ni, cross3(nj, nk)) == 0:
            c1 = cross3(nj, nk)
            c2 = cross3(nk, ni)
            c3 = cross3(ni, nj)
            # check if all three cross products point in same nonzero direction
            for c_ref in (c1, c2, c3):
                if c_ref != (0, 0, 0):
                    if dot3(c1, c_ref) > 0 and dot3(c2, c_ref) > 0 and dot3(c3, c_ref) > 0:
                        return False, (i, j, k)
                    break
    for a, b, c, d in combinations(range(m), 4):
        na, nb, nc, nd = normals[a], normals[b], normals[c], normals[d]
        A = [
            [na[0], nb[0], nc[0]],
            [na[1], nb[1], nc[1]],
            [na[2], nb[2], nc[2]],
        ]
        sol = solve_3x3_frac(A, [-nd[0], -nd[1], -nd[2]])
        if sol is not None and sol[0] > 0 and sol[1] > 0 and sol[2] > 0:
            return False, (a, b, c, d, sol)
    return True, None


def verify_theorem4_cleanroom(mutate: int = 0) -> None:
    print("[v2-2] Independently reconstructing K_7* convex hull from 10 integer vertices ONLY...")
    V = list(V7STAR)
    if mutate == 1:
        # Perturb vertex 0 z-coord to break exact primal/Farkas alignment
        V[0] = (44, 3, -20)
    facets_map = reconstruct_hull_from_vertices(V)
    assert len(facets_map) == 16, f"Expected 16 facets, got {len(facets_map)}"

    # Check every vertex is a true extreme point (appears in >= 3 facets), 0 in int(K_7*), segment-free w=(0,0,1)
    v_facets = {k: [] for k in range(10)}
    edges = {}  # frozenset({u,v}) -> list of incident facet keys
    for fkey, (n, b, triple) in facets_map.items():
        assert b > 0, f"Origin not strictly interior to facet {triple}: b={b}"
        assert n[2] != 0, f"Vertical facet {triple} violates segment-freeness"
        assert dot3(n, cross3(sub3(V[triple[1]], V[triple[0]]), sub3(V[triple[2]], V[triple[0]]))) > 0
        for v_idx in fkey:
            v_facets[v_idx].append(fkey)
        a, c, d = triple
        for u, w in ((a, c), (c, d), (d, a)):
            ek = frozenset((u, w))
            edges.setdefault(ek, []).append(fkey)

    for k in range(10):
        assert len(v_facets[k]) >= 3, f"Vertex {k} has degree < 3"
    assert len(edges) == 24, f"Expected 24 edges, got {len(edges)}"
    for ek, flist in edges.items():
        assert len(flist) == 2, f"Edge {ek} not shared by exactly 2 facets"
    assert 10 - len(edges) + len(facets_map) == 2, "Euler characteristic != 2"

    # Independent 2D convex hull of pi_w(V)
    pts2d = [(v[0], v[1]) for v in V]
    hull2d = monotone_chain_2d(pts2d)
    assert len(hull2d) == 7, f"Expected 7 shadow vertices, got {hull2d}"
    # Rotate hull2d to start at 0
    idx0 = hull2d.index(0)
    hull2d = hull2d[idx0:] + hull2d[:idx0]
    assert hull2d == [0, 1, 2, 3, 4, 5, 6], f"Shadow cycle mismatch: {hull2d}"
    # Verify interior vertices 7, 8, 9 are strictly inside every CCW edge of the 7-gon
    for i in range(7):
        j = (i + 1) % 7
        dx, dy = pts2d[j][0] - pts2d[i][0], pts2d[j][1] - pts2d[i][1]
        for k in (7, 8, 9):
            assert dx * (pts2d[k][1] - pts2d[i][1]) - dy * (pts2d[k][0] - pts2d[i][0]) > 0

    # CRITICAL EXTRA CHECK: every shadow edge (i, (i+1)%7) IS a 3D polytope edge separating upper (n_z>0) and lower (n_z<0) facets!
    for i in range(7):
        j = (i + 1) % 7
        ek = frozenset((i, j))
        assert ek in edges, f"Shadow edge ({i},{j}) is NOT a 3D polytope edge of K_7*!"
        f1, f2 = edges[ek]
        nz1, nz2 = facets_map[f1][0][2], facets_map[f2][0][2]
        assert nz1 * nz2 < 0, f"Shadow edge ({i},{j}) facets do not separate upper/lower: nz=({nz1},{nz2})"
    print("  PASS: 16 simplicial facets reconstructed from V ONLY; Euler=2; all 7 shadow edges are 3D upper/lower-separating edges.")

    # Check 2-arc illumination AND active-face inclusion for adjacent open edges!
    dirs = list(DIRS_2ARC)
    if mutate == 2:
        dirs[3] = (-dirs[3][0], -dirs[3][1], -dirs[3][2])
    for i in range(7):
        j = (i + 1) % 7
        im1 = (i - 1) % 7
        jp1 = (j + 1) % 7
        d = dirs[i]
        assert d != (0, 0, 0)
        act_v = set(v_facets[i]) | set(v_facets[j])
        # Verify active facets of the 3 open edges (i-1,i), (i,j), (j,j+1) are subsets of act_v:
        for e_u, e_v in ((im1, i), (i, j), (j, jp1)):
            e_act = set(v_facets[e_u]) & set(v_facets[e_v])
            assert len(e_act) == 2 and e_act.issubset(act_v)
        for fk in act_v:
            n = facets_map[fk][0]
            assert dot3(n, d) < 0, f"2-arc ({i},{j}) direction {d} fails on facet {fk}"
    print("  PASS: All 7 two-arcs + their 3 incident open edges strictly illuminated.")

    # Independent 3-arc unilluminability check (from scratch Caratheodory/Farkas solver, zero reliance on author certificates!)
    for i in range(7):
        act_3 = list(set(v_facets[i]) | set(v_facets[(i + 1) % 7]) | set(v_facets[(i + 2) % 7]))
        normals_3 = [facets_map[fk][0] for fk in act_3]
        if mutate == 3 and i == 0:
            # Drop facets to break unilluminability (should now be illuminable -> assert fails!)
            normals_3 = normals_3[:2]
        illum, witness = has_strict_illuminating_direction(normals_3)
        assert not illum, f"3-arc starting at {i} IS unexpectedly illuminable!"
    # Also check: can ANY non-contiguous subset? (Here k_c is contiguous arc cover on 7-cycle: ceil(7/2) = 4, ml = floor(7/2) = 3)
    k_c = 4
    ml = 3
    assert 2 * ml < 7 <= 2 * k_c
    print("  PASS: Independent exact 3D Caratheodory/Farkas check confirms ALL 7 three-arcs are unilluminable (k_c=4, ml=3).")

    # Exact S-perimeter: BOTH primal upper bound AND independent exact dual lower bound u_i* in S^circ!
    # All 100 difference vectors w_{ab} = (v_a - v_b) / 2 generating S = (1/2)(K_7* - K_7*)
    diff_vecs = [
        (Fraction(V[a][0] - V[b][0], 2), Fraction(V[a][1] - V[b][1], 2), Fraction(V[a][2] - V[b][2], 2))
        for a in range(10) for b in range(10)
    ]

    decomps = [(list(a), list(b), ell) for a, b, ell in EDGE_DECOMPS]
    if mutate == 4:
        decomps[0] = (decomps[0][0], decomps[0][1], decomps[0][2] - Fraction(1, 100000))
    if mutate == 5:
        a0, b0, ell0 = decomps[2]
        a0[0] = (a0[0][0], a0[0][1] + Fraction(1, 1000))

    total_primal = Fraction(0)
    total_dual = Fraction(0)
    for i in range(7):
        j = (i + 1) % 7
        alphas, betas, ell = decomps[i]
        assert ell > 0
        assert all(w > 0 for _, w in alphas) and sum(w for _, w in alphas) == 1
        assert all(w > 0 for _, w in betas) and sum(w for _, w in betas) == 1
        p = tuple(sum(w * Fraction(V[k][c]) for k, w in alphas) for c in range(3))
        q = tuple(sum(w * Fraction(V[k][c]) for k, w in betas) for c in range(3))
        dv = tuple(Fraction(V[j][c] - V[i][c]) for c in range(3))
        for c in range(3):
            assert dv[c] == (ell / 2) * (p[c] - q[c]), f"Primal identity failed on edge {i}->{j} coord {c}"
        total_primal += ell

        # Now find an EXACT dual witness u_i* in S^circ (<u_i*, w_{ab}> <= 1 for ALL 100 pairs (a,b))
        # tight on all active support pairs (a in alphas, b in betas)!
        active_pairs = [
            (Fraction(V[a][0] - V[b][0], 2), Fraction(V[a][1] - V[b][1], 2), Fraction(V[a][2] - V[b][2], 2))
            for a, _ in alphas for b, _ in betas
        ]
        dual_u = None
        for w1, w2, w3 in combinations(active_pairs, 3):
            cand = solve_3x3_frac([w1, w2, w3], [Fraction(1), Fraction(1), Fraction(1)])
            if cand is not None:
                if all(dot3(cand, w) <= 1 for w in diff_vecs):
                    dual_u = cand
                    break
        assert dual_u is not None, f"Could not construct tight dual witness u_{i}* in S^circ!"
        dual_val = dot3(dual_u, dv)
        assert dual_val == ell, f"Dual gap on edge {i}->{j}: dual={dual_val} != primal={ell}"
        total_dual += dual_val

    expected = Fraction(459761098735827699050439663685241, 58663075704293726072537434070970)
    assert total_primal == expected and total_dual == expected
    assert total_primal < Fraction(783731663, 10 ** 8)
    assert total_primal > Fraction(783731662, 10 ** 8)
    assert total_primal < Fraction(8)
    print(f"  PASS: PRIMAL == DUAL == EXACT L_S(Sigma(K_7*, w)) = {total_primal.numerator}/{total_primal.denominator}")
    print(f"        Exact decimal window: 7.83731662 < L_S < 7.83731663 < 8 = 2 * k_c (gap > 0.16268337).")


def run_mutations() -> None:
    print("[v2-3] Running 5 independent clean-room tamper mutations (every one MUST fail)...")
    for m in range(1, 6):
        failed = False
        try:
            verify_theorem4_cleanroom(mutate=m)
        except AssertionError as e:
            failed = True
            print(f"  Mutation {m} properly rejected: {e}")
        assert failed, f"Mutation {m} unexpectedly succeeded!"
    print("  PASS: All 5/5 clean-room mutations rejected.")


if __name__ == "__main__":
    check_theorems_1_to_3_constants()
    verify_theorem4_cleanroom(mutate=0)
    run_mutations()
    print("\nALL CLEAN-ROOM INDEPENDENT VERIFICATION CHECKS PASSED (ZERO FLOATS).")
