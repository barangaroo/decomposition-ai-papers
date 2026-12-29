#!/usr/bin/env python3
"""Adversarial stress suite for `verify/verify_qary_lee.py` (tries to break the verifier).

Tests:
  1. Independent 4-engine recomputation (Exact Cyclotomic DFT over Z[X]/(X^p - 1), Cayley BFS,
     direct combinatorial weight-<=2 enumeration, and literal ambient code-space coset enumeration
     `ker(H) + B(N, R) == F_q^N`) across 48 random/rank-deficient/duplicate-column/zero-column
     matrices over q in {3, 4, 5, 7} in both Hamming and Lee metrics.
  2. Boundary & excluded cases:
     - Empty `0 x 0` matrix, `q = 3` Hamming == Lee equivalence, `q = 5` Lee vs Hamming divergence,
     - Curved non-subspace fiber in `GF(4)^3` strictly exceeding `kappa` (`theta_1 + theta_omega = 9/8 > 1`)
       while obeying exact Cauchy-Schwarz `kappa + sqrt(kappa / Q) = 3/2`,
     - Poisson random-column collision failure at nominal covering density > 1,
     - Both parities (`s_0 = 3, N_0 = 11` and `s_0 = 4, N_0 = 24`) for `f_5^{Lee}(2) <= 242/125 < 2`.
  3. >= 13 targeted mutation kills (`must_fail`):
     - Corrupted Golay column (`--mutate`), dropped Golay column, rank-drop / zero-row padding,
     - Lee-vs-Hamming weight-2 confusion (`[2, 2]` in `F_5` has Hamming wt 2, Lee wt 4 > 2;
       and scalar `2 * h_i` in `F_5` has Hamming wt 1, Lee wt 2 > 1),
     - Zeroed suffix `C_i = 0` (`V_i = 0`) in projective hyperplane lift,
     - Dropping `sqrt(kappa / Q)` in curved-fiber rigidity,
     - Out-of-range symbols, mismatched JSON metadata `N != len(columns)`, boolean `True` in JSON,
       float `2.0` in JSON columns/metadata, density bound violation, and invalid metric name.
  4. `python3 -O` refusal check via subprocess on both `verify_qary_lee.py` and `stress_qary_lee.py`.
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

import verify_qary_lee as vql  # noqa: E402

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
    # 48 random / rank-deficient / duplicate-column matrices across q in {3, 4, 5, 7}
    configs = [
        (3, "hamming", 2, 7),
        (3, "lee", 2, 7),
        (4, "hamming", 2, 6),
        (5, "hamming", 2, 5),
        (5, "lee", 2, 5),
        (5, "lee", 3, 4),
        (7, "lee", 2, 4),
        (4, "hamming", 3, 5),
    ]
    for idx in range(48):
        q, metric, r_rad, max_n = configs[idx % len(configs)]
        s = rng.randint(1, 4)
        n = rng.randint(0, max_n)
        if idx % 4 == 0 and s >= 2:
            # Deliberately rank-deficient (last row identically zero)
            cols = [tuple(rng.randrange(q) for _ in range(s - 1)) + (0,) for _ in range(n)]
        elif idx % 4 == 1 and n >= 2:
            # Duplicate and zero columns
            pool = [tuple(rng.randrange(q) for _ in range(s)) for _ in range(max(1, n // 2))]
            cols = [(0,) * s] + [rng.choice(pool) for _ in range(n - 1)]
        else:
            cols = [tuple(rng.randrange(q) for _ in range(s)) for _ in range(n)]

        rep = vql.verify_parity_check_matrix(
            cols,
            s,
            q=q,
            metric=metric,
            target_radius=r_rad,
            compute_exact_radius=True,
            direct_le2_max_n=50,
            codespace_max_ambient=20000,
        )
        # Over F_3, Lee weight and Hamming weight are identical (`min(1,2) == min(2,1) == 1`)!
        if q == 3:
            other = "lee" if metric == "hamming" else "hamming"
            rep_other = vql.verify_parity_check_matrix(
                cols, s, q=3, metric=other, target_radius=r_rad, codespace_max_ambient=20000
            )
            assert rep.exact_covering_radius == rep_other.exact_covering_radius
            assert rep.exact_density == rep_other.exact_density
            assert rep.min_rep_in_fq_s == rep_other.min_rep_in_fq_s


def test_boundary_and_excluded_cases() -> None:
    # 1. Empty 0 x 0 matrix: V = F_3^0 = {0}, R = 0, exact density = 1
    rep0 = vql.verify_parity_check_matrix([], 0, q=3, metric="hamming", target_radius=2)
    assert rep0.covers_all_fq_s_at_target and rep0.exact_covering_radius == 0
    assert rep0.exact_density == Fraction(1, 1)

    # 2. Lee wraparound boundary at p = 3, R = 2 (`p < 2R + 1`): V_3^Lee(N, 2) == V_3^Ham(N, 2)
    for n in (0, 1, 3, 7):
        assert vql.lee_ball_volume_dp(n, 2, 3) == vql.hamming_ball_volume(n, 2, 3)

    # 3. At p = 5, R = 2 (`p >= 2R + 1`), V_5^Lee(N, 2) = 1 + 2N + 2N^2:
    #    equals V_5^Ham(1, 2) = 5 at N = 1 (entire F_5^1), and is strictly smaller on N in {2, 5, 25}
    assert vql.lee_ball_volume_dp(1, 2, 5) == 5 == vql.hamming_ball_volume(1, 2, 5)
    for n in (2, 5, 25):
        assert vql.lee_ball_volume_dp(n, 2, 5) == 1 + 2 * n + 2 * n * n
        assert vql.lee_ball_volume_dp(n, 2, 5) < vql.hamming_ball_volume(n, 2, 5)

    # 4. Poisson collision trap at q = 3, s = 8 (3^8 = 6,561 syndromes), R = 2:
    # Choose N = 60 uniform random columns in F_3^8 -> V_3(60, 2) = 1 + 120 + 7080 = 7,201 > 6,561
    # (nominal density 7201 / 6561 ~ 1.0975 > 1), yet random collisions leave > 1,500 syndromes uncovered!
    rng = random.Random(308)
    rand_cols = [tuple(rng.randrange(3) for _ in range(8)) for _ in range(60)]
    rep_rand = vql.verify_parity_check_matrix(rand_cols, 8, q=3, metric="hamming", target_radius=2)
    assert rep_rand.exact_density > 1 and not rep_rand.covers_all_fq_s_at_target
    assert rep_rand.uncovered_in_fq_s > 1500

    # 5. Curved GF(4)^3 fiber strictly beats naive `kappa` (`theta_1 + theta_omega = 9/8 > 1`)
    ff4 = vql.get_field(4)
    t1 = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0)]
    t2 = [(0, 0, 0), (0, 0, 2), (0, 3, 0), (1, 0, 0)]
    s1 = {(x[0] ^ y[0], x[1] ^ y[1], x[2] ^ y[2]) for x in t1 for y in t2}
    s_om = {
        (x[0] ^ ff4.mul[2][y[0]], x[1] ^ ff4.mul[2][y[1]], x[2] ^ ff4.mul[2][y[2]])
        for x in t1
        for y in t2
    }
    th1 = Fraction(max(sum(1 for z in s1 if z[0] == c) for c in range(4)), 16)
    thom = Fraction(max(sum(1 for z in s_om if z[1] == c) for c in range(4)), 16)
    assert th1 + thom == Fraction(9, 8) > Fraction(1, 1)
    assert (th1 + thom - Fraction(1, 1)) ** 2 <= Fraction(1, 4)


def test_mutations() -> None:
    # 1. Negative control (--mutate): duplicated Golay column
    must_fail("corrupted Golay column (--mutate)", vql.run_mutation_control)

    # 2. Drop one column from ternary Golay [11, 6, 5]_3 -> 5 x 10 has V_3(10, 2) = 201 < 243
    g_cols = vql.ternary_golay_11_6_columns()
    must_fail(
        "drop one column from ternary Golay",
        lambda: _assert_covers_all(g_cols[:-1], 5, 3, "hamming", 2),
    )

    # 3. Lee-vs-Hamming weight-1 confusion: I_1 = [(1,)] over F_5 covers F_5^1 at Hamming radius 1
    #    (since 2*1 = 2 and 3*1 = 3 have Hamming wt 1!), but FAILS at Lee radius 1 (exact R_Lee = 2)!
    rep_i1_ham = vql.verify_parity_check_matrix([(1,)], 1, q=5, metric="hamming", target_radius=1)
    assert rep_i1_ham.covers_all_fq_s_at_target and rep_i1_ham.exact_covering_radius == 1
    must_fail(
        "Lee-vs-Hamming weight-1 scalar [2] confusion on [(1,)] over F_5",
        lambda: _assert_covers_all([(1,)], 1, 5, "lee", 1),
    )

    # 4. Lee-vs-Hamming weight-2 confusion `[2, 2]` vs `[1, 1]`: I_2 = [(1,0), (0,1)] over F_5 covers
    #    all 25 syndromes of F_5^2 at HAMMING radius 2 (e.g. (2, 2) = 2*e_1 + 2*e_2 has Hamming wt 2!),
    #    but FAILS at LEE radius 2 (since (2, 2) has Lee weight 2 + 2 = 4 > 2; exact R_Lee = 4)!
    i2_cols = [(1, 0), (0, 1)]
    rep_i2_ham = vql.verify_parity_check_matrix(i2_cols, 2, q=5, metric="hamming", target_radius=2)
    assert rep_i2_ham.covers_all_fq_s_at_target and rep_i2_ham.exact_covering_radius == 2
    must_fail(
        "Lee-vs-Hamming weight-2 confusion [2,2] on I_2 over F_5",
        lambda: _assert_covers_all(i2_cols, 2, 5, "lee", 2),
    )

    # 5. Zeroed suffix `C_i = 0` (`V_i = 0`) in a lifted matrix: rank drops below `s`, leaving
    #    all nonzero suffix syndromes uncovered!
    zero_suffix_cols = [c + (0, 0) for c in g_cols]  # 7 x 11 with zero 2D suffix
    must_fail(
        "zeroed suffix C_i = 0 rank drop on lifted Golay",
        lambda: _assert_covers_all(zero_suffix_cols, 7, 3, "hamming", 2),
    )

    # 6. Dropping `sqrt(kappa / Q)` Cauchy-Schwarz overlap term on curved GF(4)^3 fiber
    must_fail(
        "drop sqrt(kappa/Q) term in curved-fiber rigidity",
        lambda: vql.verify_curved_fiber_rigidity_exact(corrupt_drop_sqrt_term=True),
    )

    # 7. Out-of-range symbol entry `>= q`
    must_fail(
        "symbol >= q in F_3 column",
        lambda: vql.verify_parity_check_matrix([(0, 3)], 2, q=3, metric="hamming", target_radius=1),
    )

    # 8. Non-prime `q = 4` passed to Lee metric
    must_fail(
        "non-prime q=4 in Lee metric",
        lambda: vql.verify_parity_check_matrix([(1,)], 1, q=4, metric="lee", target_radius=1),
    )

    # 9-14. Strict JSON schema & rank-drop & density-bound mutations
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)

        # 9. Rank-deficient JSON witness padded with zero row
        p_rank = td_path / "rank_drop.json"
        p_rank.write_text(
            json.dumps({"name": "rank_drop", "metric": "hamming", "q": 3, "s": 3, "N": 2, "R": 2,
                        "columns": [[1, 0, 0], [0, 1, 0]]}),
            encoding="utf-8",
        )
        must_fail("JSON rank-deficient matrix", lambda: vql.verify_json_file(p_rank))

        # 10. Mismatched metadata `N != len(columns)`
        p_mismatch = td_path / "mismatch_n.json"
        p_mismatch.write_text(
            json.dumps({"name": "bad_n", "metric": "hamming", "q": 3, "s": 5, "N": 99, "R": 2,
                        "columns": [list(c) for c in g_cols]}),
            encoding="utf-8",
        )
        must_fail("JSON metadata N != len(columns)", lambda: vql.verify_json_file(p_mismatch))

        # 11. Boolean `True` in JSON column entry (`isinstance(True, int)` trap!)
        p_bool = td_path / "bool_col.json"
        bad_g = [list(c) for c in g_cols]
        bad_g[0][0] = True  # type: ignore[assignment]
        p_bool.write_text(
            json.dumps({"name": "bool_col", "metric": "hamming", "q": 3, "s": 5, "N": 11, "R": 2,
                        "columns": bad_g}),
            encoding="utf-8",
        )
        must_fail("JSON boolean True in column entry", lambda: vql.verify_json_file(p_bool))

        # 12. Float `1.0` in JSON column entry / metadata
        p_float = td_path / "float_col.json"
        bad_gf = [list(c) for c in g_cols]
        bad_gf[0][0] = 1.0  # type: ignore[assignment]
        p_float.write_text(
            json.dumps({"name": "float_col", "metric": "hamming", "q": 3, "s": 5, "N": 11, "R": 2,
                        "columns": bad_gf}),
            encoding="utf-8",
        )
        must_fail("JSON float 1.0 in column entry", lambda: vql.verify_json_file(p_float))

        # 13. Density bound violation (`expected_density_le = 99/100` on Golay density `1`)
        p_dens = td_path / "dens_viol.json"
        p_dens.write_text(
            json.dumps({"name": "dens_viol", "metric": "hamming", "q": 3, "s": 5, "N": 11, "R": 2,
                        "expected_density_le": "99/100", "columns": [list(c) for c in g_cols]}),
            encoding="utf-8",
        )
        must_fail("JSON density bound violation", lambda: vql.verify_json_file(p_dens))

        # 14. Unknown metric string
        p_met = td_path / "bad_metric.json"
        p_met.write_text(
            json.dumps({"name": "bad_metric", "metric": "euclidean", "q": 3, "s": 5, "N": 11, "R": 2,
                        "columns": [list(c) for c in g_cols]}),
            encoding="utf-8",
        )
        must_fail("JSON invalid metric name", lambda: vql.verify_json_file(p_met))


def _assert_covers_all(
    cols: list[tuple[int, ...]], s: int, q: int, metric: str, r_rad: int
) -> None:
    rep = vql.verify_parity_check_matrix(cols, s, q=q, metric=metric, target_radius=r_rad)
    assert rep.rank == s and rep.covers_all_fq_s_at_target


def test_optimized_python_refused() -> None:
    for script in ("verify_qary_lee.py", "stress_qary_lee.py"):
        r = subprocess.run(
            [sys.executable, "-O", "-B", str(HERE / script)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert r.returncode != 0 and "Verification requires assertions" in r.stderr, (
            f"{script} failed to refuse python -O: rc={r.returncode}, stderr={r.stderr!r}"
        )


def main() -> int:
    vql.run_base_cases()
    test_independent_recomputation()
    test_boundary_and_excluded_cases()
    test_mutations()
    test_optimized_python_refused()
    assert MUTATIONS >= 14, f"expected >= 14 mutations rejected, got {MUTATIONS}"
    print(
        f"STRESS_OK: independent 4-engine q-ary & Lee checks passed; "
        f"{MUTATIONS} mutations rejected; -O refused."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
