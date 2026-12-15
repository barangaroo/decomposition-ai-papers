"""Calibration and benchmarking of exact i(M), R_bool(M), R_bin(M), R_real(M) solvers
against ALL examples in realrank.tex plus derangement stress tests and SAT backend benchmarks.
"""

from __future__ import annotations

import itertools
import random
import time

from rank_solver import (
    are_equivalent,
    augmented_circulant_odd,
    canonical_form,
    check_bin_rank_le,
    check_bool_rank_le,
    circulant_C,
    derangement_D,
    enum_iso_k_exact,
    has_2sum_property,
    is_basic,
    real_rank_exact,
    solve_all_invariants,
    solve_iso_exact,
    transpose,
)

# ---------------------------------------------------------------------------
# All explicit matrices from realrank.tex
# ---------------------------------------------------------------------------

# Figure 2 (lines 662-715): 7 representatives of 3x3 real rank 3
RANK3_REPS = {
    "R3_A1": [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
    "R3_A2": [[1, 0, 0], [0, 1, 0], [0, 1, 1]],
    "R3_A3": [[1, 0, 0], [0, 1, 0], [1, 1, 1]],
    "R3_A4": [[1, 0, 0], [1, 1, 0], [0, 1, 1]],
    "R3_A5": [[1, 0, 0], [1, 1, 0], [1, 1, 1]],
    "R3_A6": [[1, 1, 0], [0, 1, 1], [1, 0, 1]],
    "R3_A7": [[1, 1, 0], [0, 1, 1], [1, 1, 1]],  # Exceptional: R_bin=3, R_bool=i=2
}

# Figure 3 (lines 1027-1060): 4 non-2-sum 6x6 real rank 4 representatives
RANK4_6X6 = {
    "R4_A1": [
        [1, 1, 0, 0, 1, 0],
        [0, 1, 1, 0, 1, 1],
        [0, 0, 1, 1, 0, 1],
        [1, 1, 0, 1, 0, 1],
        [0, 0, 1, 0, 1, 0],
        [1, 0, 1, 1, 1, 0],
    ],
    "R4_A2": [
        [1, 1, 1, 0, 0, 1],
        [0, 1, 0, 1, 0, 1],
        [0, 0, 1, 0, 0, 1],
        [0, 0, 0, 1, 1, 0],
        [1, 0, 1, 0, 1, 0],
        [1, 1, 0, 1, 1, 0],
    ],
    "R4_A3": [
        [1, 1, 1, 0, 0, 0],
        [0, 1, 1, 1, 0, 0],
        [0, 0, 1, 1, 1, 0],
        [0, 0, 0, 1, 1, 1],
        [1, 0, 0, 0, 1, 1],
        [0, 1, 0, 1, 0, 1],
    ],
    "C_6": circulant_C(6),
}

# Lemma real478 (lines 1196-1220): the two 8x7 real rank 4 representatives
RANK4_8X7 = {
    "R4_8x7_1": [
        [0, 1, 1, 1, 0, 0, 1],
        [1, 0, 1, 1, 0, 1, 0],
        [1, 1, 0, 1, 1, 0, 0],
        [1, 1, 1, 1, 0, 0, 0],
        [0, 0, 1, 1, 0, 1, 1],
        [0, 1, 0, 1, 1, 0, 1],
        [1, 0, 0, 1, 1, 1, 0],
        [0, 0, 0, 1, 1, 1, 1],
    ],
    "R4_8x7_2": [
        [0, 1, 1, 1, 0, 1, 0],
        [1, 0, 1, 1, 1, 0, 0],
        [1, 1, 0, 1, 0, 0, 1],
        [1, 1, 1, 1, 1, 0, 1],
        [0, 1, 1, 0, 1, 0, 1],
        [1, 0, 0, 1, 0, 0, 0],
        [0, 0, 1, 0, 1, 0, 0],
        [0, 1, 0, 0, 0, 0, 1],
    ],
}

# Figure 1 (lines 579-591): explicit 11x11 augmented C_10
FIG1_11X11 = [
    [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0],
    [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
    [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1],
    [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0],
    [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1],
    [1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1],
    [1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1],
    [1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0],
    [1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
]


def brute_iso_count(M, k):
    """Independent brute-force count of k-element isolation sets on small M."""
    n, m = len(M), len(M[0])
    ones = [(r, c) for r in range(n) for c in range(m) if M[r][c] == 1]
    cnt = 0
    for comb in itertools.combinations(ones, k):
        ok = True
        for a in range(k):
            r1, c1 = comb[a]
            for b in range(a + 1, k):
                r2, c2 = comb[b]
                if r1 == r2 or c1 == c2 or (M[r1][c2] == 1 and M[r2][c1] == 1):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            cnt += 1
    return cnt


def run_calibration():
    print("=== 1. Calibrating on ALL examples from realrank.tex ===")
    tests = [
        ("C_4", circulant_C(4), (3, 4, 4, 4)),
        ("C_6", circulant_C(6), (4, 6, 6, 6)),
        ("C_8", circulant_C(8), (5, 8, 8, 8)),
        ("C_10", circulant_C(10), (6, 10, 10, 10)),
        ("C_12", circulant_C(12), (7, 12, 12, 12)),
        ("AugC_6 (7x7)", augmented_circulant_odd(3), (4, 6, 6, 6)),
        ("AugC_8 (9x9)", augmented_circulant_odd(4), (5, 8, 8, 8)),
        ("AugC_10 (11x11)", augmented_circulant_odd(5), (6, 10, 10, 10)),
        ("Fig1 (11x11)", FIG1_11X11, (6, 10, 10, 10)),
        ("R3_A1", RANK3_REPS["R3_A1"], (3, 3, 3, 3)),
        ("R3_A2", RANK3_REPS["R3_A2"], (3, 3, 3, 3)),
        ("R3_A3", RANK3_REPS["R3_A3"], (3, 3, 3, 3)),
        ("R3_A4", RANK3_REPS["R3_A4"], (3, 3, 3, 3)),
        ("R3_A5", RANK3_REPS["R3_A5"], (3, 3, 3, 3)),
        ("R3_A6", RANK3_REPS["R3_A6"], (3, 3, 3, 3)),
        ("R3_A7 (exceptional)", RANK3_REPS["R3_A7"], (3, 2, 2, 3)),
        ("R4_A1 (6x6)", RANK4_6X6["R4_A1"], (4, 5, 5, 5)),
        ("R4_A2 (6x6)", RANK4_6X6["R4_A2"], (4, 5, 5, 5)),
        ("R4_A3 (6x6, gap)", RANK4_6X6["R4_A3"], (4, 5, 6, 6)),
        # Derangement stress tests: i(D_n)=3, R_bool(D_n)=Sperner(n), R_real=R_bin=n
        ("D_3", derangement_D(3), (3, 3, 3, 3)),
        ("D_4", derangement_D(4), (4, 3, 4, 4)),
        ("D_5", derangement_D(5), (5, 3, 4, 5)),
        ("D_6", derangement_D(6), (6, 3, 4, 6)),
        ("D_7", derangement_D(7), (7, 3, 5, 7)),
        ("D_8", derangement_D(8), (8, 3, 5, 8)),
    ]

    for name, M, expected in tests:
        t0 = time.perf_counter()
        res = solve_all_invariants(M)
        dt = (time.perf_counter() - t0) * 1000.0
        got = (res["r_real"], res["iso"], res["r_bool"], res["r_bin"])
        assert got == expected, f"MISMATCH on {name}: got {got}, expected {expected}"
        print(
            f"  PASS {name:20s} {res['n']:2d}x{res['m']:<2d} "
            f"R_real={got[0]} i={got[1]} R_bool={got[2]} R_bin={got[3]} "
            f"2sum={str(has_2sum_property(M)):5s} sat={res['sat_calls']} {dt:6.2f} ms"
        )

    # Check the two 8x7 real-rank-4 matrices from Lemma real478
    print("\n=== 2. Lemma real478 8x7 rank-4 representatives ===")
    for name, M in RANK4_8X7.items():
        t0 = time.perf_counter()
        res = solve_all_invariants(M)
        dt = (time.perf_counter() - t0) * 1000.0
        assert res["r_real"] == 4 and is_basic(M) and res["r_bin"] <= 6 and has_2sum_property(M)
        print(
            f"  PASS {name:20s} {res['n']}x{res['m']} "
            f"R_real={res['r_real']} i={res['iso']} R_bool={res['r_bool']} R_bin={res['r_bin']} "
            f"2sum={has_2sum_property(M)} {dt:6.2f} ms"
        )

    # Check Fig1 matches augmented_circulant_odd(5)
    assert FIG1_11X11 == augmented_circulant_odd(5), "Fig1 differs from augmented_circulant_odd(5)!"
    print("  PASS Fig1 == augmented_circulant_odd(5) exactly!")

    # Verify non-2-sum property on the 4 rank-4 6x6 reps
    for name, M in RANK4_6X6.items():
        assert not has_2sum_property(M), f"{name} unexpectedly has 2-sum!"
    print("  PASS All four 6x6 rank-4 reps confirmed non-2-sum!")

    # Verify enum_iso_k_exact against brute force on C_4, C_6, R4_A3, and test on C_8, AugC_8
    print("\n=== 3. Verifying enum_iso_k_exact ===")
    for name, M, k in [("C_4", circulant_C(4), 4), ("R4_A3", RANK4_6X6["R4_A3"], 5)]:
        sets, total = enum_iso_k_exact(M, k)
        bf = brute_iso_count(M, k)
        assert total == len(sets) == bf, f"{name}: enum={total}, bf={bf}"
        print(f"  PASS {name} k={k}: exact count {total} == brute force {bf}")
    for name, M, k in [("C_6", circulant_C(6), 6), ("C_8", circulant_C(8), 8), ("AugC_8", augmented_circulant_odd(4), 8)]:
        t0 = time.perf_counter()
        sets, total = enum_iso_k_exact(M, k)
        dt = (time.perf_counter() - t0) * 1000.0
        print(f"  PASS {name} k={k}: found {total} iso sets in {dt:.2f} ms")

    # Verify canonical_form invariance under random row/col perms & transpose
    print("\n=== 4. Verifying canonical_form ===")
    rng = random.Random(42)
    for name, M in [("C_8", circulant_C(8)), ("AugC_8", augmented_circulant_odd(4)), ("R4_A3", RANK4_6X6["R4_A3"]), ("D_8", derangement_D(8))]:
        t0 = time.perf_counter()
        c0 = canonical_form(M)
        dt = (time.perf_counter() - t0) * 1000.0
        n, m = len(M), len(M[0])
        for trial in range(5):
            rp = list(range(n))
            cp = list(range(m))
            rng.shuffle(rp)
            rng.shuffle(cp)
            Mp = [[M[r][c] for c in cp] for r in rp]
            if trial % 2 == 1:
                Mp = transpose(Mp)
            assert canonical_form(Mp) == c0, f"Canonical mismatch on {name} trial {trial}"
        print(f"  PASS {name:10s} canonical_form invariant (5 random perms+transposes) ({dt:.2f} ms)")
    assert not are_equivalent(RANK4_6X6["R4_A1"], RANK4_6X6["R4_A2"])
    assert not are_equivalent(RANK4_6X6["R4_A3"], RANK4_6X6["C_6"])

    # Benchmark SAT backends & modes on hard UNSAT/SAT queries
    print("\n=== 5. Benchmarking SAT backends & binary-rank modes ===")
    # Hardest cases: D_8 (R_bool <= 4 UNSAT, R_bool <= 5 SAT, R_bin <= 7 UNSAT),
    # C_10 (R_bin <= 9 UNSAT via iso? No, test WITHOUT iso_set to stress pure SAT!),
    # plus C_8 Kronecker-like / 12x12 random real-rank-5 matrix!
    # Construct a 12x12 {0,1} matrix of real rank 5 or dense stress test (D_7, D_8, C_8 without iso)
    bench_cases = [
        ("D_7 R_bin<=6 (UNSAT)", derangement_D(7), 6, False),
        ("D_8 R_bin<=7 (UNSAT)", derangement_D(8), 7, False),
        ("R4_A3 R_bin<=5 (UNSAT)", RANK4_6X6["R4_A3"], 5, False),
        ("C_8 R_bin<=7 (UNSAT, no-iso)", circulant_C(8), 7, False),
        ("AugC_8 R_bin<=8 (SAT, w/iso)", augmented_circulant_odd(4), 8, True),
    ]
    for solver_name in ["cadical195", "cadical300", "kissat404", "glucose42"]:
        for mode in ["dts", "pairwise", "both"]:
            tot_ms = 0.0
            details = []
            for label, M, k, expected_sat in bench_cases:
                iso = None if "no-iso" in label else solve_iso_exact(M)[1]
                t0 = time.perf_counter()
                sat, _, _ = check_bin_rank_le(M, k, iso_set=iso, solver_name=solver_name, mode=mode)
                dt = (time.perf_counter() - t0) * 1000.0
                assert sat == expected_sat, f"FAIL {solver_name}/{mode} on {label}"
                tot_ms += dt
                details.append(f"{dt:5.1f}")
            print(f"  {solver_name:11s} mode={mode:8s} total={tot_ms:7.1f} ms  [{', '.join(details)}]")

    # Also test DRAT proof extraction on R4_A3 R_bin <= 5 and R_bool <= 5
    print("\n=== 6. Verifying DRAT UNSAT proof extraction ===")
    iso_a3 = solve_iso_exact(RANK4_6X6["R4_A3"])[1]
    sat_b, _, proof_b = check_bool_rank_le(RANK4_6X6["R4_A3"], 5, iso_set=iso_a3, solver_name="cadical195", with_proof=True)
    assert not sat_b and proof_b is not None and len(proof_b) > 0
    sat_n, _, proof_n = check_bin_rank_le(RANK4_6X6["R4_A3"], 5, iso_set=iso_a3, solver_name="cadical195", with_proof=True)
    assert not sat_n and proof_n is not None and len(proof_n) > 0
    print(f"  PASS R4_A3 UNSAT DRAT proofs extracted: bool={len(proof_b)} lines, bin={len(proof_n)} lines")


if __name__ == "__main__":
    run_calibration()
