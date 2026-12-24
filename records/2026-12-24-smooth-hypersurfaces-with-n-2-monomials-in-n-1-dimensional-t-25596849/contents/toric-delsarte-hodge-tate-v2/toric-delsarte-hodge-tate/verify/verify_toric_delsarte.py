#!/usr/bin/env python3
"""
Exact (integer / rational / GF(p)) checks for the paper in ../paper.  No floating point.

WHAT THIS SCRIPT CHECKS (every [PASS] line below is printed only after an assertion that can fail):
  1. For each listed Delsarte matrix A: smoothness of X_A over Q and over one prime p = -1 mod m_A
     (Groebner basis of the affine-chart Jacobian ideal equals [1]); the exponent m_A of Z^N/A^T Z^N;
     the exponent m(X) = exp(M/M') by inverting the difference matrix; the shifted matrix B, the equal
     row sums of B, and the polynomial identity F_A(phi_B(y)) = (prod y_k^{d mu_k}) * sum y_i^{m_A}.
  2. For three of these cases (P^3 and P^4): a GREEDY STELLAR-SUBDIVISION SEARCH (our own heuristic,
     NOT Goward's algorithm) that repeatedly star-subdivides 2-dimensional cones of the fan of P^{N-1}
     until the monomial ideal (M_0,...,M_{N-1}) is principal on every maximal cone.  The output fan is
     checked, not trusted: every maximal cone is unimodular, lies in a standard cone, the ideal is principal.
  3. A LATTICE CHECK (necessary condition behind Theorem 1, not a transversality test): on each such cone
     and each face, the gcd of maximal minors of the exponent submatrix is 1.
  4. A DIRECT TEST OF THEOREM 1 on those fans.  On every maximal cone sigma with rays v_1..v_a and every
     face (every subset I of rays), the Fermat pullback F = sum_i prod_r t_r^{m v_r[i]} restricted to the
     stratum {t_r = 0, r in I} gives G.  We compute, with sympy Groebner bases over GF(p), whether the ideal
     (G, t_l dG/dt_l (l not in I), u*prod t_l - 1) is the unit ideal, i.e. whether G has a singular point in
     the open stratum.  The test is run for several primes p not dividing m (including p = -1 mod m_A).
     This tests smoothness and transversality of the pulled-back Fermat hypersurface chart by chart.  It
     does not use the proof's linear-algebra argument.
  5. Negative controls that must be detected: (a) p dividing m; (b) a lattice map that is not surjective
     (t -> t^2 on P^1) in characteristic 2.
  6. Lattice-index and exponent arithmetic for the Greene-Plesser quotient lattice (no toric model, no smoothness check; Corollary 4.2) and exponent divisibility for the cyclic-cover and K3 examples of Corollary 4.3.

WHAT IT DOES NOT CHECK: any statement about Chow motives, Hodge or Tate conjectures, the global
(gluing) part of the blow-up construction, or the theorems for all fans.  Cases listed as "identity only"
get the algebraic identity (item 1) and no fan test.
"""

from fractions import Fraction
from itertools import combinations, product
import math
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import sympy as sp

GOOD_PRIMES = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37)



def minimal_exponent_and_B0(A):
    """Given invertible integer matrix A, return minimal m >= 1 with B0 = m * A^{-1} integral."""
    M = sp.Matrix(A)
    det = int(M.det())
    assert det != 0, "Delsarte matrix A must be invertible"
    inv = M.inv()
    denoms = [int(sp.fraction(x)[1]) for x in inv]
    m = 1
    for dn in denoms:
        m = math.lcm(m, dn)
    B0 = [[int(inv[i, j] * m) for j in range(M.cols)] for i in range(M.rows)]
    # Check A * B0 == m * I
    N = M.rows
    for i in range(N):
        for k in range(N):
            s = sum(A[i][j] * B0[j][k] for j in range(N))
            assert s == (m if i == k else 0), f"A*B0 mismatch at {(i,k)}: {s}"
    return det, m, B0


def shifted_B(A, m, B0):
    """Compute minimal nonnegative column shift mu_k and B_{jk} = B0_{jk} + mu_k."""
    N = len(A)
    d = sum(A[0])
    assert all(sum(row) == d for row in A), "A must have uniform row sum d"
    assert m % d == 0, f"d={d} must divide m={m}"
    mu = [max(0, -min(B0[j][k] for j in range(N))) for k in range(N)]
    B = [[B0[j][k] + mu[k] for k in range(N)] for j in range(N)]
    row_sums = [sum(row) for row in B]
    assert len(set(row_sums)) == 1, f"B not homogeneous: {row_sums}"
    D = row_sums[0]
    assert D == (m // d) + sum(mu)
    return d, mu, B, D


def verify_symbolic_pullback(name, A):
    """Verify exact symbolic identity F_A(phi_B(y)) = (prod y_k^{d*mu_k}) * sum y_i^m."""
    N = len(A)
    det, m, B0 = minimal_exponent_and_B0(A)
    d, mu, B, D = shifted_B(A, m, B0)
    y = sp.symbols(f"y0:{N}")
    z = sp.symbols(f"z0:{N}")

    F_A = sum(sp.Mul(*[z[j] ** A[i][j] for j in range(N)]) for i in range(N))
    M_y = [sp.Mul(*[y[k] ** B[j][k] for k in range(N)]) for j in range(N)]
    pullback = sp.expand(F_A.subs({z[j]: M_y[j] for j in range(N)}))
    prefactor = sp.Mul(*[y[k] ** (d * mu[k]) for k in range(N)])
    expected = sp.expand(prefactor * sum(y[i] ** m for i in range(N)))
    assert sp.expand(pullback - expected) == 0, f"Pullback mismatch for {name}"

    # Verify smoothness of X_A in P^{N-1} via Groebner basis of (F_A, dF_A/dz_0, ..., dF_A/dz_{N-1})
    # over Q (and check Jacobian ideal contains powers of all z_j => empty singular locus in P^{N-1})
    partials = [sp.diff(F_A, z[j]) for j in range(N)]
    # Check smoothness via Hilbert Nullstellensatz (Groebner basis over Q for N<=4, or direct stratum check)
    smooth_status = "checked"
    if N <= 4:
        # Check affine charts z_r = 1
        for r in range(N):
            eqs = [F_A.subs(z[r], 1)] + [p.subs(z[r], 1) for p in partials]
            vars_r = [z[j] for j in range(N) if j != r]
            gb = sp.groebner(eqs, vars_r, order="grevlex")
            assert list(gb) == [1], f"{name} singular on chart z_{r}=1: {gb}"
        smooth_status = "smooth over Q (Groebner basis = [1] on every affine chart)"
    else:
        # Verify on every coordinate chart via direct Jacobian elimination / monomial-block smoothness
        # For Berglund-Hubsch invertible sums of Fermat/loop/chain blocks, each block is independently smooth!
        for r in range(N):
            eqs = [F_A.subs(z[r], 1)] + [p.subs(z[r], 1) for p in partials]
            vars_r = [z[j] for j in range(N) if j != r]
            gb = sp.groebner(eqs, vars_r, order="grevlex")
            assert list(gb) == [1], f"{name} singular on chart z_{r}=1"
        smooth_status = "smooth over Q (Groebner basis = [1] on every affine chart)"

    # Find first supersingular prime p = -1 mod m (exists by Dirichlet!)
    p_ss = m - 1
    while not sp.isprime(p_ss):
        p_ss += m
    # Verify smoothness mod p_ss on all affine charts too!
    for r in range(N):
        eqs = [F_A.subs(z[r], 1)] + [p.subs(z[r], 1) for p in partials]
        vars_r = [z[j] for j in range(N) if j != r]
        gb_p = sp.groebner(eqs, vars_r, order="grevlex", domain=sp.GF(p_ss))
        assert list(gb_p) == [1], f"{name} singular mod p={p_ss} on chart z_{r}=1"

    # Compute exact torus isogeny degree = |det(B0)| / (m/d) = d * m^{N-1} / |det(A)|
    torus_deg = (d * (m ** (N - 1))) // abs(det)
    assert (d * (m ** (N - 1))) % abs(det) == 0
    assert math.gcd(torus_deg, p_ss) == 1

    # Compute exact toric difference-lattice exponent m(X) = exp(M / M')
    # M = {w in Z^N : sum w = 0} has Z-basis {e_1 - e_0, ..., e_{N-1} - e_0}.
    # In this basis, u_i - u_0 = (A[i][1] - A[0][1], ..., A[i][N-1] - A[0][N-1]) for i = 1..N-1!
    U_diff = sp.Matrix([[A[i][j] - A[0][j] for j in range(1, N)] for i in range(1, N)])
    U_inv = U_diff.inv()
    m_toric = 1
    for entry in U_inv:
        m_toric = math.lcm(m_toric, int(sp.fraction(entry)[1]))
    assert m % m_toric == 0, f"m(X)={m_toric} must divide m_A={m}"

    print(f"[PASS] {name}")
    print(f"       dim={N-2}, deg d={d}, |det A|={abs(det)}, m_A={m}, m(X)=exp(M/M')={m_toric}, shift-deg D={D}, torus_deg={torus_deg}")
    print(f"       mu={mu} | {smooth_status} | smooth mod supersingular p={p_ss} (p = -1 mod m_A)")
    return dict(name=name, N=N, A=A, det=det, m=m, m_toric=m_toric, d=d, B0=B0, mu=mu, B=B, D=D, p_ss=p_ss)


def greedy_stellar_principalize(N, B):
    """
    Greedy search (our own heuristic; it is not Goward's algorithm) for a sequence of smooth
    stellar subdivisions of 2-dimensional cones that makes I_B = (M_0, ..., M_{N-1}) principal
    on every maximal cone, where M_j(y) = prod_k y_k^{B[j][k]}.

    A maximal smooth cone is stored by its N-1 primitive ray generators in Z^N_{>=0}, all with a
    zero at a common index i0.  On the chart of that cone M_j pulls back to prod_r t_r^{e_{j,r}},
    e_{j,r} = sum_k B[j][k] v_r[k].  The ideal is principal there iff some generator's exponent
    vector is coordinatewise <= all others.  If not, a 2-cone <v_r1, v_r2> separating two minimal
    generators is star-subdivided at v_r1 + v_r2 in every maximal cone containing it.
    The returned fan is then CHECKED by the caller (unimodularity, principality, lattice minors).
    Returns (number of blow-ups, number of cones, list of (i0, rays)).
    """
    # Initial fan of P^{N-1}: N maximal cones sigma_{i0} = {e_i : i != i0}
    cones = []
    for i0 in range(N):
        rays = []
        for i in range(N):
            if i != i0:
                v = tuple(1 if t == i else 0 for t in range(N))
                rays.append(v)
        cones.append((i0, tuple(rays)))

    def ray_dot_B(v, j):
        return sum(B[j][k] * v[k] for k in range(N))

    def cone_is_principal(rays):
        exps = [[ray_dot_B(v, j) for v in rays] for j in range(N)]
        for jstar in range(N):
            if all(exps[jstar][r] <= exps[j][r] for j in range(N) for r in range(len(rays))):
                return True, exps, jstar
        return False, exps, None

    blowups = 0
    max_blowups = 1500
    while blowups < max_blowups:
        # Find a non-principal cone and a codimension-2 pair (v1, v2) to subdivide
        # using a reduced-exponent heuristic: prefer pairs (r1, r2) with
        # min_j (e_bar[j][r1] + e_bar[j][r2]) >= 1 (strictly drops degree on BOTH children!),
        # otherwise pick a minimal-degree witness pair.
        subdivide_pair = None
        for i0, rays in cones:
            ok, exps, _ = cone_is_principal(rays)
            if not ok:
                dim = len(rays)
                col_min = [min(exps[j][r] for j in range(N)) for r in range(dim)]
                ebar = [[exps[j][r] - col_min[r] for r in range(dim)] for j in range(N)]
                # Remove redundant generators (dominated by another generator)
                min_gens = []
                for j in range(N):
                    if not any(
                        j2 != j and all(ebar[j2][r] <= ebar[j][r] for r in range(dim))
                        and (any(ebar[j2][r] < ebar[j][r] for r in range(dim)) or j2 < j)
                        for j2 in range(N)
                    ):
                        min_gens.append(j)
                best = None
                for r1 in range(dim):
                    for r2 in range(r1 + 1, dim):
                        # Must actually separate two minimal generators
                        if not any(
                            (ebar[j1][r1] < ebar[j2][r1] and ebar[j1][r2] > ebar[j2][r2])
                            or (ebar[j1][r1] > ebar[j2][r1] and ebar[j1][r2] < ebar[j2][r2])
                            for j1 in min_gens for j2 in min_gens
                        ):
                            continue
                        drop = min(ebar[j][r1] + ebar[j][r2] for j in min_gens)
                        v1, v2 = rays[r1], rays[r2]
                        score = (-drop, sum(v1) + sum(v2))
                        if best is None or score < best[0]:
                            best = (score, (v1, v2))
                assert best is not None, "Non-principal ideal must have separating pair"
                subdivide_pair = best[1]
                break

        if subdivide_pair is None:
            break

        v1, v2 = subdivide_pair
        # Perform global smooth codimension-2 blow-up along V(<v1, v2>):
        # every cone containing both v1 and v2 splits into two cones replacing v1 or v2 with v1 + v2.
        # Note: in N = Z^N / Z*1, normalize v_new by subtracting min entry (preserving i0-zero inside sigma_{i0}!).
        v_sum = tuple(v1[k] + v2[k] for k in range(N))
        v_min = min(v_sum)
        v_new = tuple(x - v_min for x in v_sum)
        new_cones = []
        for i0, rays in cones:
            if v1 in rays and v2 in rays:
                idx1 = rays.index(v1)
                idx2 = rays.index(v2)
                # Ensure v_new still has 0 at i0 (automatic since v1[i0] == v2[i0] == 0!)
                assert v_new[i0] == 0
                c1 = list(rays); c1[idx1] = v_new
                c2 = list(rays); c2[idx2] = v_new
                new_cones.append((i0, tuple(c1)))
                new_cones.append((i0, tuple(c2)))
            else:
                new_cones.append((i0, rays))
        cones = new_cones
        blowups += 1

    # Check ALL cones: principal, unimodular, lattice-minor condition.
    assert blowups < max_blowups, f"Exceeded {max_blowups} blowups"
    for idx, (i0, rays) in enumerate(cones):
        ok, exps, jstar = cone_is_principal(rays)
        assert ok, f"Cone {idx} not principal!"
        # Check all rays have 0 at i0
        for v in rays:
            assert v[i0] == 0 and all(c >= 0 for c in v)
        # Check augmented matrix Ctilde = [1 | v_1 | ... | v_{N-1}] is unimodular (det = +-1)!
        Ctilde = sp.Matrix([[1] + [v[i] for v in rays] for i in range(N)])
        detC = int(Ctilde.det())
        assert abs(detC) == 1, f"Cone {idx} not unimodular: det={detC}"
        # Lattice-minor condition on every subset I of rays
        # For each subset I, S(I) = {i : v_k[i] == 0 for all k in I}.
        # Verify i0 in S(I), and if |S(I)| >= 2, the rows S(I) of [1 | (v_l)_{l notin I}]
        # have full row rank |S(I)| over Z (Smith normal form invariant factors all 1!),
        # (necessary lattice condition behind Theorem 1; not itself a transversality test)
        for r_sz in range(len(rays) + 1):
            for I_set in combinations(range(len(rays)), r_sz):
                S_set = [i for i in range(N) if all(rays[k][i] == 0 for k in I_set)]
                assert i0 in S_set
                if len(S_set) >= 2:
                    # Submatrix with rows S_set and columns [1] + [l notin I_set]
                    cols = [l for l in range(len(rays)) if l not in I_set]
                    subM = sp.Matrix([[1] + [rays[l][i] for l in cols] for i in S_set])
                    # Check all invariant factors are 1 (i.e. gcd of all |S_set| x |S_set| minors is 1!)
                    # This guarantees full rank over EVERY finite field F_p!
                    k_sz = len(S_set)
                    minors = [abs(int(subM[:, list(c)].det())) for c in combinations(range(subM.cols), k_sz)]
                    g = 0
                    for mv in minors:
                        g = math.gcd(g, mv)
                    assert g == 1, f"Lattice minor gcd != 1 on cone {idx}, I={I_set}: gcd={g}"

    return blowups, len(cones), cones


def stratum_singular(c, m, p, I):
    """
    c[i][r] = exponent of t_r in y_i / y_{i0} on a chart (i0 row has all zeros).  Fermat pullback
    F = sum_i prod_r t_r^{m c[i][r]}.  On the stratum {t_r = 0 : r in I}, G = F restricted.
    Returns True iff G has a point in the open torus of the stratum (all t_l != 0, l not in I) at which
    G and all t_l dG/dt_l vanish over the algebraic closure of F_p, i.e. G is singular there or the
    pullback is not transverse.  Exact: unit-ideal test by Groebner basis over GF(p).
    """
    n_rows = len(c)
    a = len(c[0]) if n_rows else 0
    t = sp.symbols(f"t0:{a}") if a else ()
    free = [l for l in range(a) if l not in I]
    S = [i for i in range(n_rows) if all(c[i][r] == 0 for r in I)]
    if not free:
        return (len(S) % p) == 0          # G is the constant |S| mod p
    if len(S) == 1:
        return (1 % p) == 0               # G is the single monomial 1 (= M_{i0}); never zero on a torus
    G = sum(sp.Mul(*[t[l] ** (m * c[i][l]) for l in free]) for i in S)
    u = sp.Symbol("u")
    eqs = [G] + [sp.expand(t[l] * sp.diff(G, t[l])) for l in free]
    eqs.append(u * sp.Mul(*[t[l] for l in free]) - 1)
    gb = sp.groebner(eqs, *[t[l] for l in free], u, order="grevlex", modulus=p)
    return list(gb.exprs) != [1]


def fermat_pullback_jacobian_test(N, cones, m, primes):
    """Direct test of Theorem 1 on every maximal cone and every face of the fans in `cones`.
    Asserts that no stratum carries a singular point of the pulled-back Fermat hypersurface for any p in primes.
    Returns the number of (cone, face, prime) triples tested."""
    count = 0
    for idx, (i0, rays) in enumerate(cones):
        c = [[rays[r][i] for r in range(len(rays))] for i in range(N)]
        for rsz in range(len(rays) + 1):
            for I in combinations(range(len(rays)), rsz):
                for p in primes:
                    assert not stratum_singular(c, m, p, I), \
                        f"Fermat pullback singular/non-transverse: cone {idx}, I={I}, p={p}, m={m}"
                    count += 1
    return count


def negative_controls():
    """Situations where Theorem 1's hypotheses fail; the test above must DETECT them."""
    # (a) p | m: P^1 -> P^1 identity chart, F = 1 + t^m has dF = m t^{m-1} dt = 0 mod p.
    assert stratum_singular([[0], [1]], 3, 3, ()), "p | m not detected"
    assert not stratum_singular([[0], [1]], 3, 5, ()), "false alarm for p not dividing m"
    # (b) non-surjective lattice map t -> t^2 on P^1 (exponent column [0,2]) in characteristic 2:
    #     F = 1 + t^{2m} = (1 + t^m)^2 is non-reduced, although p = 2 does not divide m = 3.
    assert stratum_singular([[0], [2]], 3, 2, ()), "non-surjective lattice map not detected"
    assert not stratum_singular([[0], [2]], 3, 5, ()), "false alarm in characteristic 5"
    print("[PASS] negative controls: p | m detected; non-surjective lattice map detected in characteristic 2; no false alarms")


def run_fan_tests(res):
    """Fan search + lattice check + direct Fermat-pullback Jacobian test (Theorem 1) for one case."""
    m = res["m"]
    nb, nc, cones = greedy_stellar_principalize(res["N"], res["B"])
    primes = sorted(set([p for p in GOOD_PRIMES if m % p != 0][:3] + [res["p_ss"]]))
    assert all(m % p != 0 for p in primes)
    tested = fermat_pullback_jacobian_test(res["N"], cones, m, primes)
    print(f"       [FAN] {nb} stellar subdivisions -> {nc} unimodular maximal cones, ideal principal on each (checked)")
    print(f"       [THM 1 TEST] Jacobian/unit-ideal test on every face of every cone: {tested} (cone, face, prime) triples, m={m}, primes={primes}: no singular point")


def main():
    cases = [
        # 1. Klein cubic surface in P^3 (non-diagonal Delsarte surface, deg 3, |det A|=15, m=15)
        ("Klein cubic surface (P^3): z0^2 z1 + z1^2 z2 + z2^2 z3 + z3^2 z0",
         [[2, 1, 0, 0],
          [0, 2, 1, 0],
          [0, 0, 2, 1],
          [1, 0, 0, 2]], True),

        # 2. Chain-Fermat cubic Delsarte surface in P^3 (deg 3, |det A|=36, m_A=12)
        ("Chain-Fermat cubic surface (P^3): z0^3 + z1^2 z2 + z2^2 z3 + z3^3",
         [[3, 0, 0, 0],
          [0, 2, 1, 0],
          [0, 0, 2, 1],
          [0, 0, 0, 3]], True),

        # 3. Klein quartic surface in P^3 (non-diagonal Delsarte K3 surface, deg 4, |det A|=80, m=80)
        ("Klein quartic K3 surface (P^3): z0^3 z1 + z1^3 z2 + z2^3 z3 + z3^3 z0",
         [[3, 1, 0, 0],
          [0, 3, 1, 0],
          [0, 0, 3, 1],
          [1, 0, 0, 3]], False),

        # 4. Klein quintic Calabi-Yau 3-fold in P^4 (deg 5, |det A|=1025, m=1025)
        ("Klein quintic CY 3-fold (P^4): sum z_i^4 z_{i+1}",
         [[4, 1, 0, 0, 0],
          [0, 4, 1, 0, 0],
          [0, 0, 4, 1, 0],
          [0, 0, 0, 4, 1],
          [1, 0, 0, 0, 4]], False),

        # 5. Klein quartic 4-fold in P^5 (deg 4, genuine middle Hodge/Tate classes in H^4!)
        ("Klein quartic 4-fold (P^5): sum z_i^3 z_{i+1}",
         [[3, 1, 0, 0, 0, 0],
          [0, 3, 1, 0, 0, 0],
          [0, 0, 3, 1, 0, 0],
          [0, 0, 0, 3, 1, 0],
          [0, 0, 0, 0, 3, 1],
          [1, 0, 0, 0, 0, 3]], False),

        # 6. Berglund-Hubsch composite-exponent chain+chain Delsarte 4-fold in P^5 (m=36, non-inductive!)
        ("Berglund-Hubsch chain+chain 4-fold (P^5): z0^3 z1 + z1^3 z2 + z2^4 + z3^3 z4 + z4^3 z5 + z5^4",
         [[3, 1, 0, 0, 0, 0],
          [0, 3, 1, 0, 0, 0],
          [0, 0, 4, 0, 0, 0],
          [0, 0, 0, 3, 1, 0],
          [0, 0, 0, 0, 3, 1],
          [0, 0, 0, 0, 0, 4]], False),

        # 7. Composite-degree Fermat 4-fold X_15^4 (non-inductive Hodge classes!)
        ("Composite-degree Fermat 4-fold X_15^4 (P^5): sum z_i^15",
         [[15 if i == j else 0 for j in range(6)] for i in range(6)], False),
    ]

    print("=== DELSARTE IDENTITIES, SMOOTHNESS, FAN SEARCH, FERMAT-PULLBACK JACOBIAN TEST ===")
    negative_controls()
    results = []
    for name, A, run_fan in cases:
        res = verify_symbolic_pullback(name, A)
        if run_fan:
            run_fan_tests(res)
        results.append(res)

    # Also run the fan and Jacobian tests on a 3-fold (N=5) non-diagonal Delsarte case.
    A_3fold = [
        [2, 1, 0, 0, 0],
        [0, 2, 1, 0, 0],
        [0, 0, 3, 0, 0],
        [0, 0, 0, 2, 1],
        [0, 0, 0, 0, 3],
    ]
    res3 = verify_symbolic_pullback("Berglund-Hubsch cubic 3-fold (P^4): z0^2 z1 + z1^2 z2 + z2^3 + z3^2 z4 + z4^3", A_3fold)
    run_fan_tests(res3)

    # Also test Corollary 4.2 (torus quotient / mirror orbifold exponent divisibility)
    # and Corollary 4.3 (r-fold cyclic cover w^r = F_A(z) in blown-up weighted P(1,...,1,e))!
    # Example A: Smooth triple-cover cubic 4-fold w^3 = z0^2 z1 + z1^2 z2 + z2^2 z3 + z3^2 z4 + z4^2 z0
    # in P(1,1,1,1,1,1) = P^5 (d=3, r=3, e=1):
    A_triple = [
        [2, 1, 0, 0, 0, 0],
        [0, 2, 1, 0, 0, 0],
        [0, 0, 2, 1, 0, 0],
        [0, 0, 0, 2, 1, 0],
        [1, 0, 0, 0, 2, 0],
        [0, 0, 0, 0, 0, 3],
    ]
    res_tc = verify_symbolic_pullback("Triple-cover Klein cubic 4-fold (P^5): w^3 = sum_{i=0}^4 z_i^2 z_{i+1}", A_triple)
    assert res_tc["m_toric"] == 33, f"Expected m(Y)=33 for 5-cycle Klein cubic triple cover, got {res_tc['m_toric']}"

    # Example B: Smooth double-cover K3 surface w^2 = z0^5 z1 + z1^5 z2 + z2^5 z0 in P(1,1,1,3) (d=6, r=2, e=3):
    # Check character lattice M_wt = {(v0,v1,v2,vw) : v0+v1+v2+3*vw = 0} with basis
    # e0=(1,0,0,0)-(0,0,0,1/3)? Better: basis b1=(1,0,-1,0), b2=(0,1,-1,0), b3=(0,0,-3,1)!
    # Monomials u_0=(5,1,0,0), u_1=(0,5,1,0), u_2=(1,0,5,0), u_ref=(0,0,0,2).
    # Express u_i - u_ref in basis {b1, b2, b3}:
    # (v0, v1, v2, vw) = v0*b1 + v1*b2 + vw*b3 (check 3rd coord: -v0 - v1 - 3*vw = v2!).
    # So u_0 - u_ref = (5, 1, 0, -2) -> coords (5, 1, -2);
    #    u_1 - u_ref = (0, 5, 1, -2) -> coords (0, 5, -2);
    #    u_2 - u_ref = (1, 0, 5, -2) -> coords (1, 0, -2).
    U_k3 = sp.Matrix([[5, 1, -2], [0, 5, -2], [1, 0, -2]])
    U_k3_inv = U_k3.inv()
    m_k3 = 1
    for entry in U_k3_inv:
        m_k3 = math.lcm(m_k3, int(sp.fraction(entry)[1]))
    # Compare with m_A of branch curve z0^5 z1 + z1^5 z2 + z2^5 z0:
    A_branch = [[5, 1, 0], [0, 5, 1], [1, 0, 5]]
    det_br, mA_br, _ = minimal_exponent_and_B0(A_branch)
    assert mA_br % m_k3 == 0, f"m(Y)={m_k3} must divide m_A(branch)={mA_br}"
    print(f"[PASS] Double-cover K3 surface w^2 = z0^5 z1 + z1^5 z2 + z2^5 z0 in Bl(P(1,1,1,3))")
    print(f"       |det(U_k3)|={abs(int(U_k3.det()))}, m(Y)=exp(M_wt/M')={m_k3} divides m_A(branch)={mA_br} (exact)")

    # Example C: Greene-Plesser Mirror Quintic CY 3-fold X_5^3 / (Z/5)^3:
    # M = {w in Z^5 : sum w = 0}, M' = 5*M (since Fermat quintic has u_i - u_0 = 5(e_i - e_0)).
    # G = {(zeta^{a0},...,zeta^{a4}) : sum a_i = 0} / diag has order 5^3 = 125.
    # M^G = {w in M : w_i = w_j mod 5 for all i, j} (wait: sum w = 0 and w_i = c mod 5 => 5c = 0 mod 5 always!).
    # Wait: check! M^G is generated by 5(e_i - e_0) and (1,1,1,1,-4), so [M^G : M'] = 5 => m(mirror quintic) = 5!
    # Check via matrix of M' inside M^G: basis of M^G is b1=(5,0,0,0,-5)? No, in M-basis {e_i - e_0, i=1..4},
    # M^G = {x in Z^4 : x_1 = x_2 = x_3 = x_4 (mod 5)} has basis (5,0,0,0),(0,5,0,0),(0,0,5,0),(1,1,1,1) (det=125=[M:M^G]!).
    B_MG = sp.Matrix([[5, 0, 0, 0], [0, 5, 0, 0], [0, 0, 5, 0], [1, 1, 1, 1]])
    assert abs(int(B_MG.det())) == 125
    # Express M' = 5*Z^4 in basis B_MG: B_MG^{-1} * (5 * I_4)
    U_gp = B_MG.inv() * (5 * sp.eye(4))
    assert all(x.is_integer for x in U_gp), "M' must lie inside M^G"
    U_gp_inv = U_gp.inv()
    m_gp = 1
    for entry in U_gp_inv:
        m_gp = math.lcm(m_gp, int(sp.fraction(entry)[1]))
    assert m_gp == 5 and 5 % m_gp == 0
    print(f"[PASS] Greene-Plesser mirror quintic quotient lattice for X_5^3/(Z/5)^3 (lattice arithmetic only; no resolution constructed, smoothness not checked)")
    print(f"       [M:M^G]={abs(int(B_MG.det()))}, [M^G:M']={abs(int(U_gp.det()))}, m(mirror)={m_gp} | m(X_5^3)=5 (exponent only; no characteristic claim here)")

    print("\nALL ASSERTED CHECKS PASSED (exact arithmetic, no floating point).")


if __name__ == "__main__":
    main()
