#!/usr/bin/env python3
"""Adversarial stress-test and mutation suite (WRITING_STANDARD.md §13)
for `verify.py`.

Covers:
1. Independent recomputation:
   - Zech/primitive-element discrete-log field representation vs polynomial-basis GF.
   - Adjacency-matrix squaring (component-clique check) vs exhaustive 3-orientation triple check.
2. Boundary & excluded cases (asserting failure outside every hypothesis):
   - Cubic obstruction at p = 7 ≡ 1 (mod 3): e = 3 breaks linearity with |e ∩ f| = 7 > 1.
   - Characteristic 3, a = 1 (GF(3)): cubicShape equals affine line y = x (|k| = 3 fails e < |k|).
   - Characteristic 2, a = 2 (GF(4)): e = 3 collapses F_4* to {1}, whereas Frobenius e = 2 is bijective.
   - Exponent e = 1: powerShape(1, 1, 0) equals affine line y = x (fails 2 <= e).
   - Non-linear parallel-line merge contrast: |e ∩ f| = 2 and valid tie-breaking creates induced P3.
3. Live mutations (10 distinct corruptions, 100% killed via `must_fail`).
4. Subprocess `-O` refusal test for `verify.py`.
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import importlib.util
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location("verify", HERE / "verify.py")
assert _spec is not None and _spec.loader is not None
V = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(V)
MUTATIONS = 0


def must_fail(label: str, thunk) -> None:
    """A corrupted witness or violated hypothesis must be rejected by the real checker."""
    global MUTATIONS
    try:
        thunk()
    except (AssertionError, ValueError):
        MUTATIONS += 1
        print(f"[MUTATION {MUTATIONS} REJECTED] {label}")
        return
    raise AssertionError(f"Mutation unexpectedly accepted: {label}")


def independent_recomputation() -> None:
    """Recompute GF(2^3) and GF(3^3) multiplication via independent discrete-log tables
    and verify exact agreement with polynomial-basis GF; independently verify P3-freeness
    via adjacency-matrix equivalence (u~v & v~w => u~w) on a concrete instance."""
    for name, k in [("GF(8)", V.GF(2, [1, 1, 0, 1])), ("GF(27)", V.GF(3, [1, 2, 0, 1]))]:
        # Find a primitive element g of order q - 1
        gen = None
        for cand in k.elems:
            if cand == k.zero:
                continue
            cur = k.one
            seen = set()
            for step in range(k.q - 1):
                seen.add(cur)
                cur = k.mul(cur, cand)
            if len(seen) == k.q - 1 and cur == k.one:
                gen = cand
                break
        assert gen is not None, f"No primitive element found in {name}"
        exp_tbl = [k.one]
        for _ in range(1, k.q - 1):
            exp_tbl.append(k.mul(exp_tbl[-1], gen))
        log_tbl = {elem: idx for idx, elem in enumerate(exp_tbl)}
        assert len(log_tbl) == k.q - 1
        # Compare all nonzero products against discrete-log addition mod (q - 1)
        for a in exp_tbl:
            for b in exp_tbl:
                prod_poly = k.mul(a, b)
                prod_dlog = exp_tbl[(log_tbl[a] + log_tbl[b]) % (k.q - 1)]
                assert prod_poly == prod_dlog
        print(f"[INDEPENDENT RECOMP OK] {name}: discrete-log multiplication matches polynomial basis on all {(k.q - 1) ** 2} nonzero pairs")

    # Independent P3-free check via explicit boolean adjacency-matrix squaring on GF(5)->GF(125)
    k5 = V.GF(5, [0, 1])
    F125 = V.GF(5, [1, 1, 0, 1])
    sig5 = V.find_subfield_embedding(k5, F125)
    Y5 = [(k5.zero, k5.zero), (k5.zero, k5.one), (k5.one, k5.zero), (k5.one, k5.one)]
    groups, M_map, b_map, X, _ = V.build_separated_instance(
        k5, F125, sig5, exp=3, num_cosets=2, Y=Y5, n_X=15, seed=777
    )
    edges, _, _, _ = V.build_placed_power_hypergraph(
        k5, F125, sig5, 3, groups, M_map, b_map, Y5, X
    )
    dirs_F = [None] + list(F125.elems)
    cmat = V.assert_r_partite_linear_intersecting(edges, set(dirs_F))
    n = len(edges)
    # Transitivity via adjacency-matrix boolean square: A_c^2 <= A_c + I for EVERY color c!
    for col in dirs_F:
        adj = [set() for _ in range(n)]
        for a in range(n):
            for b in range(a + 1, n):
                if cmat[(a, b)] == col:
                    adj[a].add(b)
                    adj[b].add(a)
        for u in range(n):
            for v in adj[u]:
                for w in adj[v]:
                    if w != u:
                        assert w in adj[u], f"Boolean matrix square failed transitivity in color {col}"
    print(f"[INDEPENDENT RECOMP OK] Adjacency-matrix squaring confirmed P3-freeness on n={n} vertices across all {len(dirs_F)} colors")


def boundary_and_excluded_cases() -> None:
    """Assert exact failure at every excluded boundary of our theorems."""
    # (a) Cubic obstruction at p = 7 ≡ 1 (mod 3): e = 3 yields |e ∩ f| = 7 > 1!
    k7 = V.GF(7, [0, 1])
    F343 = V.GF(7, [2, 0, 0, 1])
    sig7 = V.find_subfield_embedding(k7, F343)
    cubes7 = {k7.pow(x, 3) for x in k7.elems}
    assert len(cubes7) == 3 < 7  # {0, 1, 6}
    # 1^3 = 2^3 = 1 mod 7, matching CubicObstruction.lean!
    assert k7.pow((2,), 3) == k7.one and (2,) != k7.one
    Y_bad = [((1,), (0,)), ((2,), (0,))]
    M7 = {("c",): V.PlaneLinearMap(F343, F343.one, F343.zero, F343.zero, F343.one)}
    b7 = {("c",): (F343.zero, F343.zero)}
    edges_bad, _, _, _ = V.build_placed_power_hypergraph(
        k7, F343, sig7, 3, [("c",)], M7, b7, Y_bad, []
    )
    assert edges_bad[0] != edges_bad[1]
    inter_sz = len(edges_bad[0] & edges_bad[1])
    assert inter_sz == 7, f"Expected |e ∩ f| = 7 (horizontal + 6 special) for p=7, e=3; got {inter_sz}"
    print(f"[BOUNDARY CONFIRMED] Cubic obstruction (p=7 ≡ 1 mod 3, e=3): distinct edges meet in {inter_sz} > 1 vertices")

    # (b) Char 3, a = 1 (GF(3)): cubicShape (1, 0) equals affine line y = x (violates e < |k|)
    k3 = V.GF(3, [0, 1])
    shape3 = {(k3.pow(x, 3), x) for x in k3.elems}
    line3 = {(x, y) for x in k3.elems for y in k3.elems if V.projection(k3, (1,), (x, y)) == (0,)}
    assert shape3 == line3
    print("[BOUNDARY CONFIRMED] Char 3, a=1 (GF(3)): powerShape(3, 1, 0) == affine line y = x")

    # (c) Char 2, a = 2 (GF(4)): e = 3 collapses F_4* to {1}, whereas Frobenius e = 2 is bijective!
    k4 = V.GF(2, [1, 1, 1])
    k4.check_field()
    assert len({k4.pow(x, 3) for x in k4.elems}) == 2 < 4
    assert len({k4.pow(x, 2) for x in k4.elems}) == 4
    print("[BOUNDARY CONFIRMED] Char 2, a=2 (GF(4)): e=3 not bijective (image size 2), Frobenius e=2 bijective (size 4)")

    # (d) Exponent e = 1: powerShape(1, 1, 0) equals affine line y = x (violates 2 <= e)
    k5 = V.GF(5, [0, 1])
    shape_e1 = {(k5.pow(x, 1), x) for x in k5.elems}
    line5 = {(x, y) for x in k5.elems for y in k5.elems if V.projection(k5, (1,), (x, y)) == (0,)}
    assert shape_e1 == line5
    print("[BOUNDARY CONFIRMED] Exponent e=1 over GF(5): powerShape(1, 1, 0) == affine line y = x")

    # (e) Non-linear parallel-line merge (contrast with balanced prime construction):
    #     |e ∩ f| = 2 and valid tie-breaking produces an induced P3!
    def merged_edge_3(pt):
        e = set()
        for d in [None] + list(k3.elems):
            off = V.projection(k3, d, pt)
            if d is None and off in ((0,), (1,)):
                e.add(("inl", (None, "merged")))
            else:
                e.add(("inl", (d, off)))
        return frozenset(e)

    e00 = merged_edge_3(((0,), (0,)))
    e10 = merged_edge_3(((1,), (0,)))
    e01 = merged_edge_3(((0,), (1,)))
    assert len(e00 & e10) == 2 and len(e00 & e01) == 1 and len(e10 & e01) == 2
    # Valid tie-breaking: c(0,1) = (0,), c(0,2) = None, c(1,2) = None -> induced P3 centered at vertex 2!
    cmat_nl = {
        (0, 1): (0,), (1, 0): (0,),
        (0, 2): None, (2, 0): None,
        (1, 2): None, (2, 1): None,
    }
    must_fail("non-linear tie-breaking creates induced P3 centered at c_idx", lambda: V.assert_cluster_coloring(3, cmat_nl))


def mutations() -> None:
    """Break every hypothesis and checker invariant; assert 100% rejection."""
    k5 = V.GF(5, [0, 1])
    F125 = V.GF(5, [1, 1, 0, 1])
    sig5 = V.find_subfield_embedding(k5, F125)
    Y5 = [(k5.zero, k5.zero), (k5.zero, k5.one), (k5.one, k5.zero), (k5.one, k5.one), ((2,), (3,))]
    groups, M5, b5, X5, _ = V.build_separated_instance(
        k5, F125, sig5, exp=3, num_cosets=2, Y=Y5, n_X=20, seed=9901
    )
    parts_F = set([None] + list(F125.elems))

    # Mutation 2: Violate havoid by inserting base(i0, w0) into X
    i0, w0 = groups[0], Y5[0]
    bad_x = (
        F125.add(b5[i0][0], M5[i0].apply((sig5[w0[0]], sig5[w0[1]]))[0]),
        F125.add(b5[i0][1], M5[i0].apply((sig5[w0[0]], sig5[w0[1]]))[1]),
    )
    edges_m2, _, _, _ = V.build_placed_power_hypergraph(
        k5, F125, sig5, 3, groups, M5, b5, Y5, X5 + [bad_x]
    )
    must_fail("violate havoid (insert placed point into X)", lambda: V.assert_r_partite_linear_intersecting(edges_m2, parts_F))

    # Mutation 3: Violate hseparate by making extra and coset 0 share a base point
    b_bad = dict(b5)
    pt_extra = (
        F125.add(b5[("extra",)][0], M5[("extra",)].apply((sig5[w0[0]], sig5[w0[1]]))[0]),
        F125.add(b5[("extra",)][1], M5[("extra",)].apply((sig5[w0[0]], sig5[w0[1]]))[1]),
    )
    m_c0_w0 = M5[("coset", 0)].apply((sig5[w0[0]], sig5[w0[1]]))
    b_bad[("coset", 0)] = (F125.sub(pt_extra[0], m_c0_w0[0]), F125.sub(pt_extra[1], m_c0_w0[1]))
    edges_m3, _, _, _ = V.build_placed_power_hypergraph(
        k5, F125, sig5, 3, groups[:2], M5, b_bad, Y5, []
    )
    must_fail("violate hseparate (collide two groups)", lambda: V.assert_r_partite_linear_intersecting(edges_m3, parts_F))

    # Mutation 4: Drop group tag on specialVertex (collides extra and coset 0 on overlapping directions)
    edges_m4, _, _, _ = V.build_placed_power_hypergraph(
        k5, F125, sig5, 3, groups[:2], M5, b5, Y5, [], drop_group_tag=True
    )
    must_fail("drop group tag on specialVertex", lambda: V.assert_r_partite_linear_intersecting(edges_m4, parts_F))

    # Mutation 5: Violate hcop (p = 7 ≡ 1 mod 3 with e = 3)
    k7 = V.GF(7, [0, 1])
    F343 = V.GF(7, [2, 0, 0, 1])
    sig7 = V.find_subfield_embedding(k7, F343)
    M7 = {("c",): V.PlaneLinearMap(F343, F343.one, F343.zero, F343.zero, F343.one)}
    b7 = {("c",): (F343.zero, F343.zero)}
    edges_m5, _, _, _ = V.build_placed_power_hypergraph(
        k7, F343, sig7, 3, [("c",)], M7, b7, [((1,), (0,)), ((2,), (0,))], []
    )
    must_fail("violate hcop (p=7, e=3)", lambda: V.assert_r_partite_linear_intersecting(edges_m5, set([None] + list(F343.elems))))

    # Mutations 6, 7, 8: Induced P3 in ALL THREE orientations on a 3-vertex triangle!
    # Orientation 1: centered at 0 (c(0,1)=c(0,2)=0, c(1,2)=1)
    p3_o1 = {(0, 1): 0, (1, 0): 0, (0, 2): 0, (2, 0): 0, (1, 2): 1, (2, 1): 1}
    must_fail("induced P3 orientation 1 (centered at a=0)", lambda: V.assert_cluster_coloring(3, p3_o1))

    # Orientation 2: centered at 1 (c(0,1)=c(1,2)=0, c(0,2)=1)
    p3_o2 = {(0, 1): 0, (1, 0): 0, (1, 2): 0, (2, 1): 0, (0, 2): 1, (2, 0): 1}
    must_fail("induced P3 orientation 2 (centered at b=1)", lambda: V.assert_cluster_coloring(3, p3_o2))

    # Orientation 3: centered at 2 (c(0,2)=c(1,2)=1, c(0,1)=0)
    p3_o3 = {(0, 1): 0, (1, 0): 0, (0, 2): 1, (2, 0): 1, (1, 2): 1, (2, 1): 1}
    must_fail("induced P3 orientation 3 (centered at c=2)", lambda: V.assert_cluster_coloring(3, p3_o3))

    # Mutation 9: Asymmetric edge coloring
    asym = {(0, 1): 0, (1, 0): 1, (0, 2): 0, (2, 0): 0, (1, 2): 0, (2, 1): 0}
    must_fail("asymmetric edge coloring c(0,1) != c(1,0)", lambda: V.assert_cluster_coloring(3, asym))

    # Mutation 10: Drop one vertex from an edge (breaks r-uniformity / r-partiteness)
    edges_ok, _, _, _ = V.build_placed_power_hypergraph(
        k5, F125, sig5, 3, groups[:1], M5, b5, Y5[:2], X5[:2]
    )
    corrupted = list(edges_ok)
    corrupted[0] = frozenset(list(corrupted[0])[:-1])
    must_fail("drop one vertex from hyperedge (breaks r-uniformity)", lambda: V.assert_r_partite_linear_intersecting(corrupted, parts_F))


def optimized_python_refused() -> None:
    """Verify both verify.py and stress.py refuse python -O."""
    for script in ("verify.py", "stress.py"):
        r = subprocess.run(
            [sys.executable, "-B", "-I", "-O", str(HERE / script)],
            capture_output=True,
            text=True,
        )
        assert r.returncode != 0 and "Verification requires assertions" in r.stderr, (
            f"{script} did not refuse -O! rc={r.returncode}, stderr={r.stderr}"
        )
    print("[VERIFIED] Both verify.py and stress.py refuse python -O")


def main() -> None:
    independent_recomputation()
    boundary_and_excluded_cases()
    mutations()
    optimized_python_refused()
    assert MUTATIONS == 10, f"Expected 10 mutations rejected, got {MUTATIONS}"
    print(f"ALL STRESS CHECKS COMPLETE: {MUTATIONS}/10 MUTATIONS REJECTED")


if __name__ == "__main__":
    main()
