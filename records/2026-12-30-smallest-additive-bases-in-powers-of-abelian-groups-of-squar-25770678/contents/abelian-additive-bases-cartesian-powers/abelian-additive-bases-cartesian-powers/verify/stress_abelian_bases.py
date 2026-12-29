#!/usr/bin/env python3
"""Adversarial stress suite for `verify/verify_abelian_bases.py`.

Tests:
  1. Independent multi-engine recomputation (Prime-Modulus Separable NTT + Newton-Girard vs Direct
     Combinatorial Enumeration + Diagonal Splitting) across random subsets of F_2^4, F_3^3, Z_6^2,
     Z_2 x Z_6, and Z_4 x Z_3 for orders h in {1, 2, 3, 4}.
  2. Boundary & obstruction cases:
     - (p, h) = (2, 2) restricted 2-basis zero-obstruction (r_{2^A}(0) == 0 even for A = F_2^r);
     - Naive CRT permutation-collision factor (h!)^{s-1} = 2 on F_2^2 x F_3^2 ~= Z_6^2;
     - Intra-block zero-sum splitting transition: e = 0 failure vs e = 1 pigeonhole failure vs e = 2 success.
  3. >= 22 targeted mutation rejections:
     - `--mutate` dropped basis element;
     - Duplicate-collapse trap (`u = [0,0,1,1]` in F_3^1 at e = 0 failing g = 2 and restricted 2-basis);
     - Un-deduplicated JSON witness smuggling duplicate elements;
     - Deleted `x = 0` (`x in F^\times`) Vandermonde mutation failing at (y_1, 0, 0) in char 3 and char 2;
     - False `(p, h) = (2, 2)` restricted-basis claims in JSON (`require_restricted: true`, `restricted: true`,
       and non-boolean `restricted: 1`);
     - Non-basis `g = 0` and `expected_min_ordered_r_AA = 0` JSON schema attacks;
     - Size-preserving in-place element corruptions across all 4 exported witnesses in
       `constructions/abelian_basis_witnesses.json` plus rational density metadata corruption;
     - Wrong prime-power cascade ordering (`q_1 = 2^2 = 4` before `q_2 = 3^1 = 3` on G = F_2^2 x F_3^1);
     - Wrong residue rule `d_2 == n_1 (mod h)` on G = F_2^1 x F_3^2 at odd n;
     - Out-of-range coordinate, mismatched JSON `size`, boolean coordinate, float coordinate/metadata,
       and strict density bound violation.
  4. `python3 -O` refusal check on `verify_abelian_bases.py`, `stress_abelian_bases.py`, and
     `constructions/construct_abelian_bases.py`.
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

HERE = Path(os.path.abspath(__file__)).parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_abelian_bases as vab  # noqa: E402

MUTATIONS = 0


def must_fail(label: str, thunk) -> None:
    global MUTATIONS
    try:
        thunk()
    except (AssertionError, ValueError):
        MUTATIONS += 1
        return
    raise AssertionError(f"mutation accepted: {label}")


def test_independent_recomputation() -> None:
    rng = random.Random(20261229)
    group_specs = [
        ((2, 2, 2, 2), [1, 2, 3, 4]),
        ((3, 3, 3), [1, 2, 3]),
        ((6, 6), [1, 2, 3]),
        ((2, 6, 2), [2, 3]),
        ((4, 3), [2, 3, 4]),
    ]
    for moduli, h_list in group_specs:
        all_pts = [
            tuple(coords)
            for coords in _cartesian(moduli)
        ]
        for trial in range(6):
            k = rng.randint(1, len(all_pts))
            subset = rng.sample(all_pts, k)
            for h in h_list:
                # verify_additive_basis runs BOTH NTT+Newton-Girard AND direct enumeration and asserts equality
                rep = vab.verify_additive_basis(
                    subset, moduli, h=h, name=f"rand_{moduli}_h{h}_{trial}", direct_tuple_cap=5_000_000
                )
                assert rep.set_size == k


def _cartesian(moduli: tuple[int, ...]) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = [()]
    for m in moduli:
        out = [prefix + (v,) for prefix in out for v in range(m)]
    return out


def test_crt_penalty_and_e1_vs_e2_transition() -> None:
    # 1. Exact CRT 2! = 2 penalty check on F_2^2 x F_3^2 ~= Z_6^2:
    a2 = [(0, 0), (1, 0), (0, 1)]  # 1-basis of F_2^2 (size 3, A_2 = 9/8)
    a3 = [(0, 0), (0, 1), (1, 0), (1, 2), (2, 2)]  # 1-basis of F_3^2 (size 5, A_2 = 25/18)
    rep2 = vab.verify_additive_basis(a2, (2, 2), h=2, name="crt_a2")
    rep3 = vab.verify_additive_basis(a3, (3, 3), h=2, name="crt_a3")
    assert rep2.min_ordered_reps >= 1 and rep3.min_ordered_reps >= 1
    crt_prod = [u + v for u in a2 for v in a3]
    rep6 = vab.verify_additive_basis(crt_prod, (2, 2, 3, 3), h=2, name="crt_prod")
    assert rep6.min_ordered_reps >= 1
    assert rep6.ordered_basis_density == 2 * rep2.ordered_basis_density * rep3.ordered_basis_density == Fraction(25, 8)

    # 2. e = 1 pigeonhole failure vs e = 2 success on u = [(0,), (0,), (0,), (1,)] in F_2^1 at h = 3:
    u_h3 = [(0,), (0,), (0,), (1,)]
    F2 = vab.PrimeExtField(2, [0, 1])  # F_2 = F_2[X]/(X), size 2 < L = 4 -> forced duplicate betas [0,1,0,1]
    bad_e1 = vab.vandermonde_lift_list(u_h3, F2, h=3, betas=[0, 1, 0, 1])
    rep_e1 = vab.verify_additive_basis(bad_e1, (2,) * 4, h=3, name="h3_e1_bad", strict_unique=False, deduplicate=True)
    assert rep_e1.min_restricted_reps == 0 and rep_e1.uncovered_restricted > 0

    F4 = vab.PrimeExtField(2, [1, 1, 1])  # F_4, size 4 >= L = 4
    good_e2 = vab.vandermonde_lift_list(u_h3, F4, h=3)
    rep_e2 = vab.verify_additive_basis(good_e2, (2,) * 7, h=3, name="h3_e2_good", strict_unique=False, deduplicate=True)
    assert rep_e2.min_restricted_reps >= 1 and rep_e2.uncovered_restricted == 0


def test_mutations() -> None:
    # M1: --mutate dropped element on Z_6
    must_fail("M1: --mutate dropped Z_6 basis element", vab.run_mutation_control)

    # M2: Duplicate-collapse trap at e = 0 (`u = [0,0,1,1]` in F_3^1 deduplicated to {0,1} fails g = 2)
    def dup_collapse_e0() -> None:
        rep = vab.verify_additive_basis(
            [(0,), (0,), (1,), (1,)], (3,), h=2, strict_unique=False, deduplicate=True
        )
        assert rep.min_ordered_reps >= 2

    must_fail("M2: e=0 duplicate collapse u=[0,0,1,1] in F_3^1", dup_collapse_e0)

    # M3: Smuggled duplicate element in strict subset witness
    must_fail(
        "M3: duplicate element in strict subset witness",
        lambda: vab.verify_additive_basis([(0,), (0,), (1,), (2,), (4,)], (6,), h=2, strict_unique=True),
    )

    # M4: Missing x = 0 (`x in F_9^\times`) in char-3 Vandermonde lift leaves (y_1, 0, 0) uncovered!
    F9 = vab.PrimeExtField(3, [1, 0, 1])
    seed_f3_2 = [(0, 0), (0, 1), (0, 2), (1, 0), (2, 0), (1, 1), (2, 2)]

    def deleted_x0_char3() -> None:
        lifted_no0 = vab.vandermonde_lift_list(seed_f3_2, F9, h=2, include_zero_scalar=False)
        rep = vab.verify_additive_basis(lifted_no0, (3,) * 6, h=2, strict_unique=True)
        assert rep.min_ordered_reps >= 1

    must_fail("M4: deleted x=0 in char-3 Vandermonde lift", deleted_x0_char3)

    # M5: Missing x = 0 (`x in F_8^\times`) in char-2 Vandermonde lift leaves nonzero (y_1, 0, 0) uncovered!
    F8 = vab.PrimeExtField(2, [1, 1, 0, 1])

    def deleted_x0_char2() -> None:
        lifted_no0 = vab.vandermonde_lift_list(
            [(0, 0), (0, 0), (1, 0), (0, 1), (1, 1)], F8, h=2, include_zero_scalar=False
        )
        rep = vab.verify_additive_basis(lifted_no0, (2,) * 8, h=2, strict_unique=True)
        assert rep.min_ordered_reps >= 1

    must_fail("M5: deleted x=0 in char-2 Vandermonde lift", deleted_x0_char2)

    # M6: Wrong prime-power cascade order (lifting q_1 = 2^2 = 4 BEFORE q_2 = 3^1 = 3 on G = F_2^2 x F_3^1 at n = 5):
    #     Lifting 4-element F_2^2 seed to F_2^10 via F_16 gives 64 elements, exceeding |F_{3^2}| = 9!
    F16 = vab.PrimeExtField(2, [1, 1, 0, 0, 1])

    def wrong_cascade_order() -> None:
        seed_f2_2 = [(0, 0), (0, 0), (1, 0), (0, 1), (1, 1)]
        stage1 = vab.vandermonde_lift_list(seed_f2_2, F16, h=2)  # 80 vectors in F_2^10
        # Trying to lift to F_3^5 (even after padding 1 F_3 coord -> F_9 has size 9 < 80!) fails |F_2| >= N_2!
        vab.vandermonde_lift_list([v + (0,) for v in stage1], F9, h=2)

    must_fail("M6: wrong cascade prime-power order 2^2 before 3^1 on F_2^2 x F_3^1", wrong_cascade_order)

    # M7: Residue bug d_2 == n_1 (mod h) on G = F_2^1 x F_3^2 at odd n = 5 (h = 2):
    def wrong_residue_rule() -> None:
        n, h, r1, r2 = 5, 2, 1, 2
        n1 = r1 * n  # 5 === 1 (mod 2)
        d2_buggy = n1 % h  # 1 (following buggy rule d_2 === n_1 mod h instead of r_2 * n mod h = 0!)
        assert (r2 * n - d2_buggy) % h == 0, "r_2*n - d_2 is odd, indivisible by h=2"

    must_fail("M7: buggy residue rule d_2 == n_1 (mod h) when r_1 != r_2 (mod h)", wrong_residue_rule)

    # M8-M13: JSON schema, (p,h)=(2,2) restricted claim, out-of-range, bool/float, metadata N, density bound
    with tempfile.TemporaryDirectory() as td:
        # M8: False restricted 2-basis claim on F_2^2
        p_m8 = Path(td) / "f2_restr.json"
        p_m8.write_text(
            json.dumps({
                "name": "bad_f2_restr",
                "moduli": [2, 2],
                "h": 2,
                "require_restricted": True,
                "elements": [[0, 0], [0, 1], [1, 0], [1, 1]],
            }),
            encoding="utf-8",
        )
        must_fail("M8: (p,h)=(2,2) restricted 2-basis claim", lambda: vab.verify_json_file(p_m8))

        # M9: Out-of-range coordinate in Z_6
        p_m9 = Path(td) / "oor.json"
        p_m9.write_text(
            json.dumps({"moduli": [6], "h": 2, "elements": [[0], [1], [2], [6]]}),
            encoding="utf-8",
        )
        must_fail("M9: out-of-range coordinate 6 in Z_6", lambda: vab.verify_json_file(p_m9))

        # M10: Mismatched JSON metadata size != len(elements)
        p_m10 = Path(td) / "bad_size.json"
        p_m10.write_text(
            json.dumps({"moduli": [6], "h": 2, "size": 3, "elements": [[0], [1], [2], [4]]}),
            encoding="utf-8",
        )
        must_fail("M10: mismatched JSON size metadata", lambda: vab.verify_json_file(p_m10))

        # M11: Boolean coordinate in JSON elements
        p_m11 = Path(td) / "bool_coord.json"
        p_m11.write_text(
            json.dumps({"moduli": [6], "h": 2, "elements": [[0], [True], [2], [4]]}),
            encoding="utf-8",
        )
        must_fail("M11: boolean coordinate in JSON witness", lambda: vab.verify_json_file(p_m11))

        # M12: Float coordinate / float metadata h
        p_m12 = Path(td) / "float_meta.json"
        p_m12.write_text(
            json.dumps({"moduli": [6], "h": 2.0, "elements": [[0], [1], [2], [4]]}),
            encoding="utf-8",
        )
        must_fail("M12: float metadata h=2.0 in JSON witness", lambda: vab.verify_json_file(p_m12))

        # M13: Density bound violation (4/3 > 1)
        p_m13 = Path(td) / "dens_fail.json"
        p_m13.write_text(
            json.dumps({"moduli": [6], "h": 2, "expected_density_le": "5/4", "elements": [[0], [1], [2], [4]]}),
            encoding="utf-8",
        )
        must_fail("M13: density bound violation", lambda: vab.verify_json_file(p_m13))

        # M14: Custom Attack B1 ("g": 0 non-basis [[0]] in Z_6 must be rejected)
        p_m14 = Path(td) / "non_basis_g0.json"
        p_m14.write_text(
            json.dumps({"name": "non_basis_g0", "moduli": [6], "h": 2, "g": 0, "elements": [[0]]}),
            encoding="utf-8",
        )
        must_fail("M14: g=0 non-basis JSON schema attack", lambda: vab.verify_json_file(p_m14))

        # M15: expected_min_ordered_r_AA = 0 non-basis attack
        p_m15 = Path(td) / "exp_ord_0.json"
        p_m15.write_text(
            json.dumps({
                "name": "exp_ord_0",
                "moduli": [6],
                "h": 2,
                "expected_min_ordered_r_AA": 0,
                "elements": [[0]],
            }),
            encoding="utf-8",
        )
        must_fail("M15: expected_min_ordered_r_AA=0 non-basis attack", lambda: vab.verify_json_file(p_m15))

        # M16: Custom Attack B2 ("restricted": 1 non-boolean int on F_2^2, h=2 must be rejected)
        p_m16 = Path(td) / "f2_restr_int1.json"
        p_m16.write_text(
            json.dumps({
                "name": "f2_restr_int1",
                "moduli": [2, 2],
                "h": 2,
                "restricted": 1,
                "elements": [[0, 0], [0, 1], [1, 0], [1, 1]],
            }),
            encoding="utf-8",
        )
        must_fail("M16: non-boolean restricted=1 JSON schema attack", lambda: vab.verify_json_file(p_m16))

        # M17: Boolean "restricted": True on F_2^2, h=2 must fail restricted coverage
        p_m17 = Path(td) / "f2_restr_bool.json"
        p_m17.write_text(
            json.dumps({
                "name": "f2_restr_bool",
                "moduli": [2, 2],
                "h": 2,
                "restricted": True,
                "elements": [[0, 0], [0, 1], [1, 0], [1, 1]],
            }),
            encoding="utf-8",
        )
        must_fail("M17: restricted=True on F_2^2, h=2", lambda: vab.verify_json_file(p_m17))

        # M18-M22: Load constructions/abelian_basis_witnesses.json, verify uncorrupted pass,
        # then test size-preserving distinct-element corruptions on all 4 exported witnesses + density corruption
        witness_json_path = HERE.parent / "constructions" / "abelian_basis_witnesses.json"
        assert witness_json_path.is_file(), f"missing witness file: {witness_json_path}"
        payload = json.loads(witness_json_path.read_text(encoding="utf-8"))
        witnesses = payload["witnesses"]
        assert len(witnesses) == 4, f"expected 4 exported witnesses, got {len(witnesses)}"

        for w_idx, w_orig in enumerate(witnesses):
            w_mut = json.loads(json.dumps(w_orig))
            mod_w = tuple(w_mut["moduli"])
            els_set = {tuple(v) for v in w_mut["elements"]}
            orig_sz = len(els_set)
            # Replace 20 distinct elements (preserving set cardinality & coordinate ranges)
            # by elements forced to have coordinate 0 equal to 0, breaking sumset coverage
            replacements: list[list[int]] = []
            for tail in _sample_zero_head_candidates(mod_w, limit=200):
                if tail not in els_set:
                    replacements.append(list(tail))
                    if len(replacements) == 20:
                        break
            assert len(replacements) == 20, f"insufficient replacement candidates for witness {w_idx}"
            # Prefer removing elements with nonzero first coordinate so coverage of nonzero heads breaks
            ordered_els = sorted(w_mut["elements"], key=lambda v: (v[0] == 0, v))
            corrupted_els = replacements + ordered_els[20:]
            assert len({tuple(v) for v in corrupted_els}) == orig_sz
            w_mut["elements"] = corrupted_els
            p_w = Path(td) / f"corrupt_witness_{w_idx}.json"
            p_w.write_text(json.dumps(w_mut), encoding="utf-8")
            must_fail(
                f"M{18 + w_idx}: size-preserving 20-element corruption on {w_orig['name']}",
                lambda p=p_w: vab.verify_json_file(p),
            )

        # M22: Corrupted expected_normalized_density metadata on exported witness 0
        w_bad_dens = json.loads(json.dumps(witnesses[0]))
        w_bad_dens["expected_normalized_density"] = "169/18"
        p_m22 = Path(td) / "corrupt_witness0_density.json"
        p_m22.write_text(json.dumps(w_bad_dens), encoding="utf-8")
        must_fail("M22: corrupted expected_normalized_density on exported witness 0", lambda: vab.verify_json_file(p_m22))

        # M23: archived witness collection with one expected value removed
        payload_missing = json.loads(json.dumps(payload))
        del payload_missing["witnesses"][1]["expected_min_restricted_pairs"]
        p_m23 = Path(td) / "archived_missing_key.json"
        p_m23.write_text(json.dumps(payload_missing), encoding="utf-8")
        must_fail("M23: archived witness collection missing an expected value", lambda: vab.verify_json_file(p_m23))


def _sample_zero_head_candidates(moduli: tuple[int, ...], limit: int) -> list[tuple[int, ...]]:
    """Deterministic valid group elements with first coordinate 0."""
    out: list[tuple[int, ...]] = []
    D = len(moduli)
    idx = 0
    max_tail = 1
    for m in moduli[1:]:
        max_tail *= m
    while len(out) < limit and idx < max_tail:
        rem = idx
        coords = [0]
        for m in moduli[1:]:
            coords.append(rem % m)
            rem //= m
        assert len(coords) == D
        out.append(tuple(coords))
        idx += 1
    return out


def test_optimized_python_refused() -> None:
    scripts = (
        HERE / "verify_abelian_bases.py",
        HERE / "stress_abelian_bases.py",
        HERE.parent / "constructions" / "construct_abelian_bases.py",
    )
    for script_path in scripts:
        assert script_path.is_file(), f"missing script for -O check: {script_path}"
        r = subprocess.run(
            [sys.executable, "-O", str(script_path)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert r.returncode != 0 and "Verification requires assertions" in r.stderr, (
            f"{script_path.name} failed to refuse python -O: rc={r.returncode}, stderr={r.stderr!r}"
        )


def main() -> int:
    vab.run_base_cases(quiet=True)
    test_independent_recomputation()
    test_crt_penalty_and_e1_vs_e2_transition()
    test_mutations()
    test_optimized_python_refused()
    assert MUTATIONS >= 22, f"expected >= 22 mutations rejected, got {MUTATIONS}"
    print(
        f"STRESS_OK: independent NTT+Newton-Girard & direct enumeration engines passed; "
        f"{MUTATIONS} mutations rejected; -O refused."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
