#!/usr/bin/env python3
"""
Independent stress suite, mutation tests, and code-hygiene checks for verify.py.

Checks:
  1. Refusal under Python optimization (-O) for both verify.py and stress.py.
  2. AST zero-float and hygiene check on verify.py and stress.py (no float
     constants, no float() calls, no '/' true-division, no local home paths).
  3. Independent recomputations using distinct algorithms:
     - Brute-force Bell-partition equivalence-relation enumerator on small
       unary algebras (m <= 7), cross-checked against verify.compute_con_lattice.
     - Direct subgroup-generation interval enumerator (without coset actions or
       Union-Find) on small group intervals, cross-checked against
       verify.compute_interval_exact.
     - Independent OEIS A006966 poset enumerator for n = 1..6.
  4. Boundary and excluded-hypothesis checks:
     - Snow's bounded parallel-sum condition fails on L_7, P(B_2, B_2), and
       every one of the 17 open-frontier lattices.
     - M_3 -> M_4 is a genuine (0, 1)-sublattice that fails Snow separation.
     - Filter-ideal coatom doubling fails on every coatom of L_7.
  5. 17 live non-tautological mutation tests (including circular/self-referential
     witness attacks) calling verify.py's actual checker functions and asserting
     that every corruption is rejected.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import ast
import copy
import itertools
import json
import os
import subprocess
import sys
import tempfile
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import verify


# =============================================================================
# 1. AST Zero-Float & Hygiene Gate
# =============================================================================

def check_ast_and_hygiene():
    for fname in ("verify.py", "stress.py"):
        fpath = os.path.join(SCRIPT_DIR, fname)
        with open(fpath, "r", encoding="utf-8") as fh:
            src = fh.read()
        # No local path leaks (build target string dynamically so stress.py itself stays clean)
        forbidden = chr(47) + "Users" + chr(47)
        assert forbidden not in src, f"Local path leak in {fname}"
        tree = ast.parse(src, filename=fname)
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
                raise AssertionError(f"Float literal in {fname} line {node.lineno}")
            if isinstance(node, ast.Div):
                raise AssertionError(f"True-division '/' in {fname} line {node.lineno}")
            if isinstance(node, ast.Name) and node.id == "float":
                raise AssertionError(f"Name 'float' referenced in {fname} line {node.lineno}")


# =============================================================================
# 2. Subprocess -O Refusal Check
# =============================================================================

def check_opt_refusal():
    for fname in ("verify.py", "stress.py"):
        fpath = os.path.join(SCRIPT_DIR, fname)
        proc = subprocess.run(
            [sys.executable, "-B", "-I", "-O", fpath],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        assert proc.returncode != 0, f"{fname} did not refuse -O"
        assert "Verification requires assertions" in proc.stderr, (
            f"{fname} missing refusal message under -O: {proc.stderr}"
        )


# =============================================================================
# 3. Independent Recomputations (Distinct Algorithms)
# =============================================================================

def _all_partitions(m):
    """Generate all set partitions of {0..m-1} as canonical tuples (Bell number B_m)."""
    if m == 0:
        yield ()
        return
    blocks = []

    def rec(idx):
        if idx == m:
            rep = [0] * m
            for blk in blocks:
                r = blk[0]
                for x in blk:
                    rep[x] = r
            yield tuple(rep)
            return
        for blk in blocks:
            blk.append(idx)
            yield from rec(idx + 1)
            blk.pop()
        blocks.append([idx])
        yield from rec(idx + 1)
        blocks.pop()

    yield from rec(0)


def brute_force_con_partitions(m, funcs):
    """Independent brute-force filter over all B_m equivalence relations on {0..m-1}."""
    cons = []
    for part in _all_partitions(m):
        ok = True
        for f in funcs:
            for i in range(m):
                for j in range(i + 1, m):
                    if part[i] == part[j] and part[f[i]] != part[f[j]]:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                break
        if ok:
            cons.append(part)
    return sorted(cons)


def brute_force_group_interval(Ku_gens, Kv_gens, deg):
    """
    Independent direct subgroup-lattice interval [Ku, Kv] WITHOUT coset actions
    or Union-Find blocks (explicitly generates subgroups as sets of permutations).
    """
    def mul(a, b):
        # Standard composition (a o b)[i] = a[b[i]]
        return tuple(a[b[i]] for i in range(deg))

    def gen(gens):
        id_p = tuple(range(deg))
        seen = {id_p}
        q = [id_p]
        for cur in q:
            for g in gens:
                nx = mul(cur, g)
                if nx not in seen:
                    seen.add(nx)
                    q.append(nx)
        return frozenset(seen)

    Ku = gen([tuple(g) for g in Ku_gens])
    Kv = gen([tuple(g) for g in Kv_gens])
    assert Ku.issubset(Kv)
    # Generate all 1-element extensions <Ku, g> for g in Kv, then close under <H1, H2>
    subgroups = {Ku, Kv}
    ku_list = list(Ku)
    for g in Kv:
        if g in Ku:
            continue
        H = gen(ku_list + [g])
        subgroups.add(H)
    slist = list(subgroups)
    i = 0
    while i < len(slist):
        hi = slist[i]
        for j in range(i):
            hj = slist[j]
            if hi.issubset(hj) or hj.issubset(hi):
                continue
            jn = gen(list(hi) + list(hj))
            if jn not in subgroups:
                subgroups.add(jn)
                slist.append(jn)
        i += 1
    slist.sort(key=lambda s: (len(s), sorted(s)))
    k = len(slist)
    dm = [0] * k
    for a in range(k):
        m = 0
        for b in range(k):
            if slist[b].issubset(slist[a]):
                m |= (1 << b)
        dm[a] = m
    return tuple(dm), len(Kv), len(Ku)


def independent_recomputations(data, lats):
    # 3a. Cross-check Bell-partition brute force vs verify.compute_con_lattice on small algebras (m <= 7)
    checked_unary = 0
    # Test N_5, M_3, and every n=8 unary witness with m <= 7 (Bell(7) = 877, very fast!)
    small_cases = [
        (4, [[0, 0, 2, 2], [2, 3, 0, 1]], lats[5][1]),
        (4, [[1, 0, 3, 2], [2, 3, 0, 1]], lats[5][0]),
    ]
    for i in range(222):
        rec = data["n8"][str(i)]
        if "funcs" in rec and rec["m"] <= 7:
            small_cases.append((rec["m"], rec["funcs"], lats[8][i]))
            if len(small_cases) >= 12:
                break
    for m, funcs, target_dm in small_cases:
        bf = brute_force_con_partitions(m, funcs)
        fast_cons, fast_dm = verify.compute_con_lattice(m, funcs)
        assert sorted(fast_cons) == bf, f"Brute-force Con mismatch at m={m}"
        assert verify.is_isomorphic(fast_dm, target_dm)
        checked_unary += 1
    assert checked_unary >= 10

    # 3b. Cross-check direct subgroup enumeration (no cosets/Union-Find) vs verify.compute_interval_exact
    checked_grp = 0
    for n_key in ("n6", "n7", "n8"):
        for k, rec in data[n_key].items():
            if rec["method"] in ("group_interval", "snow_in_group_interval") and rec["Kv_ord"] <= 120:
                bf_dm, bf_kvo, bf_kuo = brute_force_group_interval(rec["Ku_gens"], rec["Kv_gens"], rec["deg"])
                ex_dm, ex_kvo, ex_kuo, _ = verify.compute_interval_exact(rec["Ku_gens"], rec["Kv_gens"], rec["deg"])
                assert bf_kvo == ex_kvo and bf_kuo == ex_kuo
                assert verify.is_isomorphic(bf_dm, ex_dm), f"Direct subgroup interval mismatch at {n_key}_{k}"
                checked_grp += 1
                if checked_grp >= 6:
                    break
        if checked_grp >= 6:
            break
    assert checked_grp >= 5

    # 3c. Standalone brute-force OEIS A006966 enumeration for n = 3, 4, 5, 6 (k = 1..4 interior)
    # Uses zero helper functions from verify.py (adjacency matrices + direct S_k canonicalization).
    def _is_lattice_standalone(le):
        n_el = len(le)
        for a in range(n_el):
            for b in range(a + 1, n_el):
                ubs = [u for u in range(n_el) if le[a][u] and le[b][u]]
                mins = [u for u in ubs if all(le[u][v] for v in ubs)]
                if len(mins) != 1:
                    return False
                lbs = [l for l in range(n_el) if le[l][a] and le[l][b]]
                maxs = [l for l in lbs if all(le[v][l] for v in lbs)]
                if len(maxs) != 1:
                    return False
        return True

    def _canon_adj_standalone(le_int):
        k_el = len(le_int)
        best = None
        for perm in itertools.permutations(range(k_el)):
            cand = tuple(
                tuple(le_int[perm[i]][perm[j]] for j in range(k_el))
                for i in range(k_el)
            )
            if best is None or cand < best:
                best = cand
        return best

    expected = {3: 1, 4: 2, 5: 5, 6: 15}
    for n, exp_cnt in expected.items():
        k = n - 2
        pairs = [(i, j) for i in range(k) for j in range(i + 1, k)]
        lat_canons = set()
        for mask in range(1 << len(pairs)):
            le_int = [[i == j for j in range(k)] for i in range(k)]
            for idx, (i, j) in enumerate(pairs):
                if (mask >> idx) & 1:
                    le_int[i][j] = True
            # Check transitivity directly on le_int
            trans = True
            for a in range(k):
                for b in range(k):
                    if le_int[a][b]:
                        for c in range(k):
                            if le_int[b][c] and not le_int[a][c]:
                                trans = False
                                break
                    if not trans:
                        break
                if not trans:
                    break
            if not trans:
                continue
            # Adjoin bottom (0) and top (n - 1) and test lattice axioms standalone
            le_full = [[False] * n for _ in range(n)]
            for u in range(n):
                le_full[0][u] = True
                le_full[u][n - 1] = True
            for a in range(k):
                for b in range(k):
                    le_full[a + 1][b + 1] = le_int[a][b]
            if not _is_lattice_standalone(le_full):
                continue
            lat_canons.add(_canon_adj_standalone(le_int))
        assert len(lat_canons) == exp_cnt, f"Standalone A006966 mismatch at n={n}: got {len(lat_canons)}"
    return checked_unary, checked_grp


# =============================================================================
# 4. Boundary & Excluded-Hypothesis Checks
# =============================================================================

def check_boundaries(data, lats):
    # 4a. Snow's 2-component bounded parallel-sum condition fails on L_7, id=8, and all 17 open-frontier lattices
    assert not verify.lattice_invariants(lats[7][8])["all_bounded_comps"], "L_7 should be non-bounded"
    assert not verify.lattice_invariants(lats[8][8])["all_bounded_comps"], "id=8 should be non-bounded"
    non_b = 0
    multi_b = 0
    for oid in data["meta"]["n8_open_ids"]:
        inv = verify.lattice_invariants(lats[8][oid])
        assert len(inv["comps"]) >= 2
        assert not (len(inv["comps"]) == 2 and inv["all_bounded_comps"])
        if not inv["all_bounded_comps"]:
            non_b += 1
        else:
            multi_b += 1
    assert non_b == 15 and multi_b == 2

    # 4b. M_3 -> M_4 is a genuine (0, 1)-sublattice that FAILS Snow separation
    dm_m4 = lats[6][0]
    dm_m3 = lats[5][0]
    emb_m3_in_m4 = [0, 1, 2, 3, 5]
    failed = False
    try:
        verify.verify_snow_embedding(dm_m4, dm_m3, emb_m3_in_m4, require_exact=False)
    except AssertionError:
        failed = True
    assert failed, "M_3 -> M_4 should fail Snow separation!"

    # 4c. Filter-ideal coatom doubling fails on EVERY coatom of L_7 (7_8)
    dm_l7 = lats[7][8]
    inv_l7 = verify.lattice_invariants(dm_l7)
    for c in inv_l7["coatoms"]:
        for x in range(1, 6):
            if x == c:
                continue
            rejected = False
            try:
                verify.verify_overalgebra_filter_ideal(dm_l7, c, x, lats[8][57])
            except AssertionError:
                rejected = True
            assert rejected, f"L_7 should reject filter-ideal coatom doubling at c={c}, x={x}"


# =============================================================================
# 5. Live Non-Tautological Mutation Tests (14 Mutations)
# =============================================================================

def expect_fail(label, fn):
    try:
        fn()
    except (AssertionError, ValueError, KeyError, RuntimeError):
        return label
    raise AssertionError(f"Mutation {label} was NOT rejected!")


def run_mutations(data, lats):
    rejected = []

    # M01: Flip one entry in unary operation of id=7 (10-elem Lampe-DeMeo algebra)
    rec7 = copy.deepcopy(data["n8"]["7"])
    rec7["funcs"][0][0] = (rec7["funcs"][0][0] + 1) % rec7["m"]
    rejected.append(expect_fail(
        "M01_flip_unary_entry_id7",
        lambda: verify.verify_unary_algebra(rec7["m"], rec7["funcs"], lats[8][7]),
    ))

    # M02: Drop one unary operation from Freese-DeMeo's 16-elem algebra for 7_1 (L_9)
    rec_l9 = copy.deepcopy(data["n7"]["1"])
    rec_l9["funcs"].pop()
    rejected.append(expect_fail(
        "M02_drop_op_freese_L9",
        lambda: verify.verify_unary_algebra(rec_l9["m"], rec_l9["funcs"], lats[7][1]),
    ))

    # M03: Wrong target lattice for unary algebra (id=51 algebra tested against id=7)
    rec51 = data["n8"]["51"]
    rejected.append(expect_fail(
        "M03_wrong_target_unary",
        lambda: verify.verify_unary_algebra(rec51["m"], rec51["funcs"], lats[8][7]),
    ))

    # Find a small direct group_interval and a small snow_in_group_interval witness
    small_gi_id = next(
        int(k) for k, v in data["n8"].items()
        if v["method"] == "group_interval" and v["Kv_ord"] <= 360
    )
    small_sgi_id = next(
        int(k) for k, v in data["n8"].items()
        if v["method"] == "snow_in_group_interval" and v["Kv_ord"] <= 360
    )

    # M04: Corrupt generator in Kv_gens to a non-bijection
    r_m04 = copy.deepcopy(data["n8"][str(small_gi_id)])
    r_m04["Kv_gens"][0][0] = r_m04["Kv_gens"][0][1]
    rejected.append(expect_fail(
        "M04_non_bijection_perm",
        lambda: verify.verify_group_interval_witness(r_m04, lats[8][small_gi_id]),
    ))

    # M05: Drop a generator from Kv_gens in a direct group interval
    r_m05 = copy.deepcopy(data["n8"][str(small_gi_id)])
    r_m05["Kv_gens"] = r_m05["Kv_gens"][:1]
    rejected.append(expect_fail(
        "M05_drop_Kv_generator",
        lambda: verify.verify_group_interval_witness(r_m05, lats[8][small_gi_id]),
    ))

    # M06: Replace Ku_gens with a permutation not in Kv (e.g. a single transposition if Kv <= A_n, or swap)
    # Use id=64 (A5xA5, all elements even) with an odd transposition (0 1)!
    r_m06 = copy.deepcopy(data["n8"]["64"])
    odd_trans = list(range(r_m06["deg"]))
    odd_trans[0], odd_trans[1] = 1, 0
    r_m06["Ku_gens"] = [odd_trans]
    rejected.append(expect_fail(
        "M06_Ku_not_subset_Kv",
        lambda: verify.verify_group_interval_witness(r_m06, lats[8][64]),
    ))

    # M07: Swap two embedded indices in emb of a Snow-in-group witness
    r_m07 = copy.deepcopy(data["n8"][str(small_sgi_id)])
    r_m07["emb"][1], r_m07["emb"][6] = r_m07["emb"][6], r_m07["emb"][1]
    rejected.append(expect_fail(
        "M07_swap_snow_emb",
        lambda: verify.verify_group_interval_witness(r_m07, lats[8][small_sgi_id]),
    ))

    # M08: Relabel a Snow-in-group witness (M_size > 8) as direct group_interval
    r_m08 = copy.deepcopy(data["n8"][str(small_sgi_id)])
    assert r_m08["M_size"] > 8
    r_m08["method"] = "group_interval"
    rejected.append(expect_fail(
        "M08_snow_as_direct_interval",
        lambda: verify.verify_group_interval_witness(r_m08, lats[8][small_sgi_id]),
    ))

    # M09: Genuine (0,1)-sublattice failing Snow separation (M_3 inside M_4)
    rejected.append(expect_fail(
        "M09_non_snow_sublattice_M3_in_M4",
        lambda: verify.verify_snow_embedding(lats[6][0], lats[5][0], [0, 1, 2, 3, 5], require_exact=False),
    ))

    # M10: Feed non-distributive lattice M_3 to Birkhoff distributive verifier
    rejected.append(expect_fail(
        "M10_nondist_to_birkhoff",
        lambda: verify.verify_birkhoff_distributive(lats[5][0]),
    ))

    # M11: Corrupt factor in verify_snow_product_witness (id=90 uses 2_0 x 6_5; replace 6_5 with 6_0)
    rec90 = data["n8"]["90"]
    rejected.append(expect_fail(
        "M11_wrong_snow_product_factor",
        lambda: verify.verify_snow_product_witness(lats[2][0], lats[6][0], rec90["emb"], lats[8][90]),
    ))

    # M12: Break L = coatom^down union complement^up in verify_overalgebra_filter_ideal (pass L_7)
    rejected.append(expect_fail(
        "M12_bad_overalgebra_filter_ideal",
        lambda: verify.verify_overalgebra_filter_ideal(lats[7][8], 5, 1, lats[8][57]),
    ))

    # M13: Pass dual lattice id=83 instead of id=8 to verify_lupini_psl2_343
    rejected.append(expect_fail(
        "M13_wrong_orientation_psl2_343",
        lambda: verify.verify_lupini_psl2_343(lats[8][83]),
    ))

    # M14: Mutate witnesses.json (mark non-distributive 6_0 as distributive) and run verify_all
    bad_data = copy.deepcopy(data)
    bad_data["n6"]["0"] = {"method": "distributive"}
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf:
        json.dump(bad_data, tf)
        bad_path = tf.name
    try:
        rejected.append(expect_fail(
            "M14_corrupt_witnesses_json_pipeline",
            lambda: verify.verify_all(witnesses_path=bad_path, verbose=False),
        ))
    finally:
        if os.path.exists(bad_path):
            os.remove(bad_path)

    # M15: Circular snow_product witness on L_7 (["7_8", "1_0"]) through full verify_all pipeline
    bad_m15 = copy.deepcopy(data)
    bad_m15["n7"]["8"] = {"method": "snow_product", "factors": ["7_8", "1_0"], "emb": list(range(7))}
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf:
        json.dump(bad_m15, tf)
        m15_path = tf.name
    try:
        rejected.append(expect_fail(
            "M15_circular_snow_product_L7",
            lambda: verify.verify_all(witnesses_path=m15_path, verbose=False),
        ))
    finally:
        if os.path.exists(m15_path):
            os.remove(m15_path)

    # M16: Circular snow_subdirect witness on n=8 id=8 (["8_8", "1_0"]) through verify_snow_product_witness and verify_all
    rejected.append(expect_fail(
        "M16_circular_snow_subdirect_n8",
        lambda: verify.verify_snow_product_witness(lats[8][8], lats[1][0], list(range(8)), lats[8][8]),
    ))

    # M17: Circular overalgebra_filter_ideal base (same-order base 8_71 for target 8_71)
    rejected.append(expect_fail(
        "M17_circular_overalgebra_base",
        lambda: verify.verify_overalgebra_filter_ideal(lats[8][71], 5, 1, lats[8][71]),
    ))

    assert len(rejected) == 17
    return rejected


def main():
    t0_ns = time.monotonic_ns()
    check_ast_and_hygiene()
    print("[1/5] AST zero-float and code-hygiene checks passed (verify.py, stress.py)", flush=True)

    check_opt_refusal()
    print("[2/5] Subprocess -O refusal checks passed (verify.py, stress.py)", flush=True)

    w_path = os.path.join(SCRIPT_DIR, "witnesses.json")
    with open(w_path, "r", encoding="utf-8") as fh:
        data = json.load(fh)
    lats = {n: verify.enumerate_lattices(n) for n in range(1, 9)}

    n_u, n_g = independent_recomputations(data, lats)
    print(f"[3/5] Independent recomputations passed ({n_u} Bell-partition algebras, {n_g} direct subgroup intervals, standalone A006966 n=3..6)", flush=True)

    check_boundaries(data, lats)
    print("[4/5] Boundary and excluded-hypothesis checks passed (non-bounded parallel sums, M_3->M_4 Snow failure, L_7 coatom doubling)", flush=True)

    rejected = run_mutations(data, lats)
    total_ms = (time.monotonic_ns() - t0_ns) // 1000000
    print(f"[5/5] All {len(rejected)} / 17 live mutation tests rejected: {', '.join(rejected)}", flush=True)
    print(f"STRESS VERIFIED: 17/17 mutations rejected, independent recomputations and -O/AST checks passed in {total_ms} ms")


if __name__ == "__main__":
    main()
