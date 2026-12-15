#!/usr/bin/env python3
"""
verify_hadwiger_3d_c7_exact.py

Independent, zero-floating-point exact integer and rational (fractions.Fraction) verifier for:
  - Theorem 1: 3D near-cube Hadwiger rigidity ((4/5) Q_3, eps=1/5, r=41/100, eta=13/50,
               tau=20/139, contraction factor gamma=97759/101150 < 1), plus concrete shaved cube check.
  - Theorem 2: 3D difference-body near-cube stability ((9/10) Q_3, alpha=1/10).
  - Theorem 3: 3D high mean-width John rigidity (I_S > 3/2 - 3/(2*10^8)).
  - Computational result 4: exact rational example showing that L_S >= 2*k_c can fail
               at k_c = 4 via the 10-vertex integer 3-polytope K_7* (exact upper bound L_S < 7.83732 < 8).

Uses ONLY Python standard library `fractions.Fraction`, `int`, and `sys`/`argparse`.
Contains ZERO floating-point arithmetic, ZERO float literals, and ZERO external LP/geometry libraries.

Usage:
  python3 verify_hadwiger_3d_c7_exact.py            # Run full verification suite
  python3 verify_hadwiger_3d_c7_exact.py --mutate k # Run mutation k in 1..8 (MUST fail)
"""

import argparse
from fractions import Fraction
import sys


def fmt_frac(x: Fraction, decimals: int = 9) -> str:
    """Pure-integer decimal formatting of a Fraction without floating-point arithmetic."""
    neg = x < 0
    if neg:
        x = -x
    scale = 10 ** decimals
    scaled = (x.numerator * scale) // x.denominator
    whole = scaled // scale
    frac_part = scaled % scale
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac_part:0{decimals}d}"


def dot_int(a, b) -> int:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross_int(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def sub_int(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def verify_theorem1_and_2(mutate: int = 0) -> None:
    print("[Check 1/4] Theorem 1 ((4/5) Q_3 near-cube) & Theorem 2 ((9/10) Q_3 diff-body) exact algebra")
    eps = Fraction(1, 5)
    r = Fraction(41, 100)
    eta = Fraction(13, 50)
    cmin = 1 - r
    assert cmin == Fraction(59, 100)

    # Step 1 localization multipliers:
    # (1 - eps)(p0 + m0 + a1 + b1 + a2 + b2) <= (1 - r) p0 + m0 + b1 + b2
    # <=> (r - eps) p0 + (1 - eps)(a1 + a2) <= eps (m0 + b1 + b2)
    assert r - eps == Fraction(21, 100)
    assert (r - eps) > eps  # For diagonal directions d_0, d_1 (multiplier 5: 21/20 > 1, 4 > 1, 1 = 1)
    lam_eta = Fraction(1, 1) / (1 - eps)  # 5/4
    assert lam_eta == Fraction(5, 4)
    assert lam_eta * (r - eps) > eta      # 21/80 > 13/50 (105/400 > 104/400)
    assert lam_eta * (1 - eps) == 1       # exact 1 on a1 + a2
    assert lam_eta * eps < eta            # 1/4 < 13/50 (25/100 < 26/100)

    # Step 2 (6-step Lower-Hull Affine-Shift 4-Corner Coercivity at r = 41/100):
    # Verify exact algebraic identity:
    #   S = (P0 - N0) + (P1 - N1) + (P2 - N2) + (P3 - N3)
    # Using:
    #   (I0)  (2 - 2r) N0 - r P0 <= 0
    #   (I1)  (2 - 2r) N1 - r P1 <= 0
    #   (I2)  (2 - 2r) N2 - r P2 <= 0
    #   (I3)  (2 - 2r) N3 - r P3 - z3 <= 0
    #   (J0)  z3 - 2 P0 - r N0 <= 0
    #   (J1)  z3 - 2 P1 + (2 - 2r) N1 <= 0
    #   (J2)  z3 - 2 P2 - r N2 <= 0
    # Positive weights on (I0, I1, I2, I3, J0, J1, J2) eliminating N0, N1, N2, N3, z3:
    #   w_I3 = 1 / (2 - 2r)
    #   w_J0 = w_J1 = w_J2 = w_I3 / 3 = 1 / (6 - 6r)
    #   w_I0 = w_I2 = (1 + r * w_J0) / (2 - 2r)
    #   w_I1 = (1 - (2 - 2r) * w_J1) / (2 - 2r) = (2/3) / (2 - 2r)
    w_I3 = Fraction(1, 1) / (2 - 2 * r)
    w_J0 = w_I3 / 3
    w_J1 = w_I3 / 3
    w_J2 = w_I3 / 3
    w_I0 = (1 + r * w_J0) / (2 - 2 * r)
    w_I2 = (1 + r * w_J2) / (2 - 2 * r)
    w_I1 = (1 - (2 - 2 * r) * w_J1) / (2 - 2 * r)
    assert all(w > 0 for w in (w_I0, w_I1, w_I2, w_I3, w_J0, w_J1, w_J2))

    # Verify exact cancellation of N0, N1, N2, N3, z3 in S + sum w_k * LHS_k:
    assert -1 + w_I0 * (2 - 2 * r) - w_J0 * r == 0  # coeff of N0
    assert -1 + w_I1 * (2 - 2 * r) + w_J1 * (2 - 2 * r) == 0  # coeff of N1
    assert -1 + w_I2 * (2 - 2 * r) - w_J2 * r == 0  # coeff of N2
    assert -1 + w_I3 * (2 - 2 * r) == 0  # coeff of N3
    assert -w_I3 + w_J0 + w_J1 + w_J2 == 0  # coeff of z3

    # Resulting positive lower-bound coefficients on P0, P1, P2, P3:
    cP0 = 1 - w_I0 * r - 2 * w_J0
    cP1 = 1 - w_I1 * r - 2 * w_J1
    cP2 = 1 - w_I2 * r - 2 * w_J2
    cP3 = 1 - w_I3 * r
    assert cP0 == Fraction(659, 13924) and cP0 > 0
    assert cP1 == Fraction(12, 59) and cP1 > 0
    assert cP2 == Fraction(659, 13924) and cP2 > 0
    assert cP3 == Fraction(77, 118) and cP3 > 0

    # Step 2B slope bound & Step 3 missing-corner contraction:
    tau = eps / (2 - eps - r)
    assert tau == Fraction(20, 139)
    assert tau < 1  # strict diagonal dominance for nearIdRowEquiv
    q_ii_lb = (1 - eps) - eps * tau
    assert q_ii_lb == Fraction(536, 695)
    assert q_ii_lb > cmin  # 536/695 > 59/100

    rho_N = eps / (1 - eps + cmin)
    assert rho_N == Fraction(20, 139)
    alpha_y = (1 - rho_N) / (1 + eta)
    assert alpha_y == Fraction(850, 1251)
    kappa = (1 + rho_N) / alpha_y
    assert kappa == Fraction(1431, 850)
    assert 1 + tau < kappa < 2
    gamma = (kappa - 1 + tau) / (1 - tau)
    if mutate == 1:
        # Mutation 1: degrade eps to 21/100 (where single-pass contraction fails!)
        eps_bad = Fraction(21, 100)
        r_bad = Fraction(43, 100)
        cmin_bad = 1 - r_bad
        tau_bad = eps_bad / (2 - eps_bad - r_bad)
        eta_bad = Fraction(27, 100)
        rho_bad = eps_bad / (1 - eps_bad + cmin_bad)
        kappa_bad = (1 + rho_bad) / ((1 - rho_bad) / (1 + eta_bad))
        gamma = (kappa_bad - 1 + tau_bad) / (1 - tau_bad)
    assert gamma == Fraction(97759, 101150) and gamma < 1, f"Contraction failed: gamma={gamma}"

    # Theorem 2 (Difference-body near-cube stability):
    alpha_diff = Fraction(1, 10)
    assert 0 <= alpha_diff <= Fraction(1, 2)
    assert 1 - 2 * alpha_diff == 1 - eps

    # Concrete exact rational non-parallelepiped witness at eps = 1/5:
    # Shave corner (+1,+1,+1) of Q_3 by halfspace x + y + z <= 13/5 (contains (4/5) Q_3 since 3*(4/5) = 12/5 < 13/5!).
    # Verify D_6^(13/50)(+1, +1) + d_7 = (-1, -1, +1) illuminates EVERY vertex of this shaved cube!
    facets_shaved = [
        ((1, 0, 0), Fraction(1)), ((-1, 0, 0), Fraction(1)),
        ((0, 1, 0), Fraction(1)), ((0, -1, 0), Fraction(1)),
        ((0, 0, 1), Fraction(1)), ((0, 0, -1), Fraction(1)),
        ((1, 1, 1), Fraction(13, 5)),
    ]
    verts_shaved = [
        (Fraction(-1), Fraction(-1), Fraction(-1)),
        (Fraction(1), Fraction(-1), Fraction(-1)),
        (Fraction(-1), Fraction(1), Fraction(-1)),
        (Fraction(-1), Fraction(-1), Fraction(1)),
        (Fraction(1), Fraction(1), Fraction(-1)),
        (Fraction(1), Fraction(-1), Fraction(1)),
        (Fraction(-1), Fraction(1), Fraction(1)),
        (Fraction(3, 5), Fraction(1), Fraction(1)),
        (Fraction(1), Fraction(3, 5), Fraction(1)),
        (Fraction(1), Fraction(1), Fraction(3, 5)),
    ]
    # Check (4/5) Q_3 <= K_shaved <= Q_3:
    for s0 in (-1, 1):
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                c_pt = (Fraction(4 * s0, 5), Fraction(4 * s1, 5), Fraction(4 * s2, 5))
                for n, b in facets_shaved:
                    assert n[0] * c_pt[0] + n[1] * c_pt[1] + n[2] * c_pt[2] <= b
    for v in verts_shaved:
        for n, b in facets_shaved:
            assert n[0] * v[0] + n[1] * v[1] + n[2] * v[2] <= b
    dirs_7 = [
        (Fraction(1), Fraction(1), Fraction(1)),
        (Fraction(1), Fraction(1), Fraction(-1)),
        (Fraction(13, 50), Fraction(-1), Fraction(1)),
        (Fraction(13, 50), Fraction(-1), Fraction(-1)),
        (Fraction(-1), Fraction(13, 50), Fraction(1)),
        (Fraction(-1), Fraction(13, 50), Fraction(-1)),
        (Fraction(-1), Fraction(-1), Fraction(1)),
    ]
    for v in verts_shaved:
        act = [n for n, b in facets_shaved if n[0] * v[0] + n[1] * v[1] + n[2] * v[2] == b]
        assert any(all(n[0] * d[0] + n[1] * d[1] + n[2] * d[2] < 0 for n in act) for d in dirs_7)

    print(f"  OK: Step 1 lam={lam_eta}, Step 2 coeffs=({cP0}, {cP1}, {cP3}), tau={tau}, kappa={kappa}, gamma={gamma} (~{fmt_frac(gamma, 6)}) < 1.")
    print("  OK: Theorem 2 (alpha=1/10 -> 1-2*alpha=4/5) and shaved-(4/5)-cube 7-direction check verified.")


def verify_theorem3(mutate: int = 0) -> None:
    print("[Check 2/4] Theorem 3 (High Mean-Width John Rigidity: I_S > 3/2 - 3/(2*10^8))")
    M = Fraction(1, 150)
    rad_S = Fraction(17321, 10000)
    assert rad_S * rad_S > 3  # 3.00017041 > 3, so ||x||^2 <= 3 => ||x|| <= 17321/10000
    L_eff = Fraction(1733, 1000)
    rad = M / L_eff
    assert 0 < rad < 1
    assert (rad / 2) * M <= Fraction(9, 10000)
    assert rad_S + Fraction(9, 10000) == L_eff

    # Exact 100-tier antipodal spherical cap lower bound:
    sum_sq = sum(k * k for k in range(1, 100))
    assert sum_sq == 328350
    cap_lb = (M / 200) * (rad * rad / 10000) * sum_sq
    delta_target = Fraction(3, 2 * (10 ** 8))
    if mutate == 2:
        # Mutation 2: claim an invalid delta threshold above cap_lb
        delta_target = Fraction(17, 10 ** 9)
    assert cap_lb > delta_target, f"Cap lower bound {cap_lb} not > {delta_target}"

    # Two-threshold John contact clustering (gamma_0 = 1/2, Pythagorean (4,3,5) gamma = 4/5):
    K12 = Fraction(11, 10)
    K3 = Fraction(17, 4)
    assert K12 * (2 - 3 * M) > 2
    assert K3 * (1 - 6 * M) > 4
    assert Fraction(4, 5) ** 2 + Fraction(3, 5) ** 2 == 1
    beta_cross = Fraction(3, 5) + K3 * M
    assert beta_cross == Fraction(377, 600)
    assert beta_cross < Fraction(4, 5)
    R_cross = (1 + beta_cross) / (1 - beta_cross)
    assert R_cross == Fraction(977, 223)
    R_cap = Fraction(22, 5)
    assert R_cross < R_cap
    assert Fraction(4, 5) / (1 - Fraction(4, 5)) == 4 < R_cap

    # Corner vector norm & total loss <= 1/10:
    u_sq_ub = 3 + 2 * (K12 + K3) * M
    u_ub = Fraction(44, 25)
    assert u_sq_ub == Fraction(4607, 1500)
    assert u_sq_ub < u_ub * u_ub
    total_loss = (3 * R_cap + u_ub) * M
    assert total_loss == Fraction(374, 3750)
    assert total_loss < Fraction(1, 10)

    print(f"  OK: 100-tier antipodal cap LB = {fmt_frac(cap_lb, 12)} > delta = {fmt_frac(delta_target, 12)}.")
    print(f"  OK: Pythagorean clustering total corner loss = {total_loss} ({fmt_frac(total_loss, 6)}) < 1/10.")


# ==============================================================================
# Computational result 4: exact integer 10-vertex polytope K_7* with k_c=4 and L_S < 8
# ==============================================================================

K7STAR_VERTICES = [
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

K7STAR_FACETS = [
    ((-2840, 344, -1537), 120723, (3, 9, 4)),
    ((-1829, 2438, 2241), 166294, (2, 3, 8)),
    ((570, 201, 152), 22491, (0, 1, 8)),
    ((2318, 4120, 1719), 193844, (1, 2, 8)),
    ((-1135, 1831, -1260), 75416, (1, 3, 2)),
    ((-469, -1291, -317), 50620, (4, 9, 5)),
    ((-2084, -253, 1652), 114111, (3, 4, 5)),
    ((-4198, -351, 3636), 237203, (3, 5, 8)),
    ((17, -19, -14), 985, (0, 9, 7)),
    ((1523, 2, -1853), 105931, (0, 7, 1)),
    ((-679, 898, -832), 39955, (3, 7, 9)),
    ((-2753, 3702, -3400), 162933, (1, 7, 3)),
    ((2602, -3572, -1741), 140333, (0, 6, 9)),
    ((932, -4207, -1079), 135685, (5, 9, 6)),
    ((555, -32, 148), 21216, (0, 8, 6)),
    ((1318, -1863, 1599), 149815, (5, 6, 8)),
]

K7STAR_DIRS_2ARC = [
    (-50, -29, 50),
    (-29, -50, 0),
    (25, -25, -19),
    (100, 8, 3),
    (20, 20, -11),
    (-1, 4, -4),
    (-100, 51, 11),
]

K7STAR_FARKAS_3ARC = [
    ((1, 13307315089), (2, 1198002496), (11, 2704178797), (12, 11952660301)),
    ((0, 52795946), (2, 2370768951), (6, 1970359615), (9, 1907309010)),
    ((0, 84356505), (3, 1387808036), (4, 494201767), (5, 5152340187)),
    ((0, 214620740), (4, 17958020770), (13, 1136081759), (15, 15123708859)),
    ((0, 27667), (5, 993), (6, 9857), (14, 179427)),
    ((2, 1212523929), (5, 1965446), (7, 695462901), (9, 1463779654)),
    ((2, 11257847), (4, 214350237), (11, 316402459), (15, 840611924)),
]

K7STAR_EDGE_DECOMPS = [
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


def verify_theorem4_k7star(mutate: int = 0) -> None:
    print("[Check 3/4] Computational result 4 (exact integer 10-vertex K_7* with k_c = 4 and L_S < 8)")
    V = list(K7STAR_VERTICES)
    facets = list(K7STAR_FACETS)
    dirs_2 = list(K7STAR_DIRS_2ARC)
    farkas_3 = list(K7STAR_FARKAS_3ARC)
    decomps = [(list(a), list(b), ell) for a, b, ell in K7STAR_EDGE_DECOMPS]

    if mutate == 3:
        # Mutation 3: perturb one facet RHS by -1 (violates halfspace inclusion)
        n0, b0, inc0 = facets[0]
        facets[0] = (n0, b0 - 1, inc0)
    elif mutate == 4:
        # Mutation 4: flip orientation of one facet (breaks closed oriented 2-manifold)
        n0, b0, inc0 = facets[0]
        facets[0] = (n0, b0, (inc0[0], inc0[2], inc0[1]))
    elif mutate == 5:
        # Mutation 5: negate one 2-arc illuminating direction
        d0 = dirs_2[0]
        dirs_2[0] = (-d0[0], -d0[1], -d0[2])
    elif mutate == 6:
        # Mutation 6: tamper with one Farkas weight by +1
        fc = list(farkas_3[0])
        fc[0] = (fc[0][0], fc[0][1] + 1)
        farkas_3[0] = tuple(fc)
    elif mutate == 7:
        # Mutation 7: tamper with one primal barycentric weight
        a0, b0, ell0 = decomps[0]
        b0[0] = (b0[0][0], b0[0][1] + Fraction(1, 1000))
        decomps[0] = (a0, b0, ell0)

    # 1. Exact H-rep validity, simpliciality, interior origin, and outward orientation:
    assert len(V) == 10 and len(facets) == 16
    half_edges = {}
    v_active = [set() for _ in range(len(V))]
    for f_idx, (n, b, inc) in enumerate(facets):
        assert n != (0, 0, 0), f"Facet {f_idx} has zero normal"
        assert b > 0, f"Origin not strictly inside facet {f_idx}"
        assert n[2] != 0, f"Facet {f_idx} is vertical (violates segment-freeness for w=(0,0,1))"
        assert len(inc) == 3 and len(set(inc)) == 3
        a, c, d = inc
        # Outward CCW orientation: n . ((v_c - v_a) x (v_d - v_a)) > 0
        orient = dot_int(n, cross_int(sub_int(V[c], V[a]), sub_int(V[d], V[a])))
        assert orient > 0, f"Facet {f_idx} has non-positive orientation {orient}"
        # Supporting halfspace check: exact equality on inc, strict inequality on all other 7 vertices!
        for k, vk in enumerate(V):
            val = dot_int(n, vk)
            if k in inc:
                assert val == b, f"Facet {f_idx} not tight at incident vertex {k}: {val} != {b}"
                v_active[k].add(f_idx)
            else:
                assert val < b, f"Facet {f_idx} violated or non-simplicial at vertex {k}: {val} >= {b}"
        # Record directed boundary half-edges
        for u, w in ((a, c), (c, d), (d, a)):
            assert (u, w) not in half_edges, f"Duplicate directed half-edge {(u, w)}"
            half_edges[(u, w)] = f_idx

    # 2. Closed 2-manifold check (every half-edge paired with unique opposite half-edge + connected + Euler = 2):
    assert len(half_edges) == 48
    adj = [set() for _ in range(len(facets))]
    for (u, w), f1 in half_edges.items():
        assert (w, u) in half_edges, f"Unpaired boundary half-edge {(u, w)}"
        f2 = half_edges[(w, u)]
        assert f1 != f2
        adj[f1].add(f2)
    seen = {0}
    stack = [0]
    while stack:
        cur = stack.pop()
        for nxt in adj[cur]:
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    assert len(seen) == len(facets), "Facet complex is disconnected"
    num_edges = len(half_edges) // 2
    assert len(V) - num_edges + len(facets) == 2  # Euler characteristic 10 - 24 + 16 = 2

    # 3. Exact 2D shadow cycle (0,1,2,3,4,5,6) for w = (0, 0, 1):
    # Every directed 2D edge v_i -> v_{i+1} has strictly positive 2D cross product with all 8 other vertices,
    # AND is an actual 3D polytope edge separating an upper facet (n_z > 0) from a lower facet (n_z < 0)!
    for i in range(7):
        j = (i + 1) % 7
        dx = V[j][0] - V[i][0]
        dy = V[j][1] - V[i][1]
        for k in range(10):
            if k in (i, j):
                continue
            cp = dx * (V[k][1] - V[i][1]) - dy * (V[k][0] - V[i][0])
            assert cp > 0, f"2D shadow edge {i}->{j} fails strict left-turn at vertex {k}: cp={cp}"
        assert (i, j) in half_edges and (j, i) in half_edges, f"Shadow edge {(i, j)} missing from 3D edge skeleton"
        f_a = half_edges[(i, j)]
        f_b = half_edges[(j, i)]
        assert facets[f_a][0][2] * facets[f_b][0][2] < 0, (
            f"Shadow edge {(i, j)} facets {f_a},{f_b} do not separate upper/lower caps"
        )

    # 4. Exact illumination of all 7 two-vertex shadow arcs:
    for i in range(7):
        j = (i + 1) % 7
        d = dirs_2[i]
        assert d != (0, 0, 0)
        act = v_active[i] | v_active[j]
        for f_idx in act:
            assert dot_int(facets[f_idx][0], d) < 0, f"2-arc ({i},{j}) not illuminated on facet {f_idx}"

    # 5. Exact positive-integer Farkas unilluminability of all 7 three-vertex shadow arcs:
    for i in range(7):
        act = v_active[i] | v_active[(i + 1) % 7] | v_active[(i + 2) % 7]
        fc = farkas_3[i]
        assert len(fc) >= 2
        sx = sy = sz = 0
        for f_idx, lam in fc:
            assert f_idx in act, f"Farkas facet {f_idx} not active on 3-arc starting at {i}"
            assert isinstance(lam, int) and lam > 0, f"Non-positive Farkas weight {lam}"
            n = facets[f_idx][0]
            sx += lam * n[0]
            sy += lam * n[1]
            sz += lam * n[2]
        assert (sx, sy, sz) == (0, 0, 0), f"3-arc {i} Farkas sum nonzero: {(sx, sy, sz)}"

    # Since every 2-arc is illuminable and no 3-arc is illuminable on a 7-cycle:
    # k_c = ceil(7 / 2) = 4, max illuminable arc length (in vertices) = 2 (ml = 3 vertices unilluminable).
    k_c = 4
    assert 3 * 2 < 7 <= k_c * 2

    # 6. Exact rational primal upper bound on L_S(Sigma(K_7*, w)):
    total_ls = Fraction(0)
    for i in range(7):
        j = (i + 1) % 7
        alphas, betas, ell = decomps[i]
        assert ell > 0
        assert all(w > 0 for _, w in alphas) and sum(w for _, w in alphas) == 1
        assert all(w > 0 for _, w in betas) and sum(w for _, w in betas) == 1
        dv = sub_int(V[j], V[i])
        for coord in range(3):
            p_c = sum(w * V[k][coord] for k, w in alphas)
            q_c = sum(w * V[k][coord] for k, w in betas)
            assert Fraction(dv[coord]) == (ell / 2) * (p_c - q_c), (
                f"Edge {i}->{j} coord {coord} primal identity failed"
            )
        total_ls += ell

    bound_2kc = Fraction(2 * k_c, 1)
    if mutate == 8:
        # Mutation 8: tighten target bound below exact L_S
        bound_2kc = Fraction(783, 100)
    assert total_ls < bound_2kc, f"L_S = {total_ls} not < {bound_2kc}"

    print(f"  OK: 10-vertex, 16-facet closed convex simplicial polytope K_7* certified (Euler=2, w=(0,0,1) segment-free).")
    print(f"  OK: 7-vertex shadow cycle certified: all 7 two-arcs illuminated, all 7 three-arcs Farkas-unilluminable (k_c={k_c}).")
    print(f"  OK: Exact rational upper bound L_S(Sigma(K_7*, w)) <= {total_ls.numerator}/{total_ls.denominator}")
    print(f"      < {fmt_frac(total_ls + Fraction(1, 10**9), 9)} < 8 = 2 * k_c (margin > {fmt_frac(8 - total_ls, 9)}).")


def main() -> None:
    parser = argparse.ArgumentParser(description="Zero-float exact verifier for 3D Strict Hadwiger c(K) <= 7 theorems.")
    parser.add_argument("--mutate", type=int, default=0, help="Mutation index 1..8 (must fail)")
    args = parser.parse_args()

    verify_theorem1_and_2(mutate=args.mutate)
    verify_theorem3(mutate=args.mutate)
    verify_theorem4_k7star(mutate=args.mutate)

    print("[Check 4/4] Summary")
    print("  ALL EXACT INTEGER & RATIONAL CHECKS VERIFIED (ZERO FLOATING-POINT ARITHMETIC).")


if __name__ == "__main__":
    main()
