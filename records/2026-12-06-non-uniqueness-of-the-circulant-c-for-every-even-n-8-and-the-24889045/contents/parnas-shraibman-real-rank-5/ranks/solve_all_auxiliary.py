"""Complete exact analysis of all auxiliary rank-5 catalogs:
1. All basis classes (d=3: 7, d=4: 43, d=5: 661) -> exact global MIN of i(M) and R_bool(M)!
2. All 689 8x8 non-2-sum rank-5 classes -> independent cross-check of ALL 29 R_bin=8 and 3 full-iso classes!
3. All 54 9x9 non-2-sum rank-5 classes -> independent confirmation max R_bin(9x9) <= 8!
4. All 6 10x10 non-2-sum rank-5 classes -> exact invariants on all 6!
5. All 95 maximal 2-sum-free rank-5 classes (min >= 8)!
6. Verification of the newly discovered infinite non-tournament sparse bordering family N_{2m+2} (m=3..8)!
7. Negative tamper tests proving every verification assertion fails on corrupted certificates!
"""

from __future__ import annotations

import json
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Dict, List, Tuple

from rank_solver import (
    are_equivalent,
    canonical_form,
    check_bin_rank_le,
    check_bool_rank_le,
    circulant_C,
    has_2sum_property,
    is_basic,
    real_rank_exact,
    solve_all_invariants,
    solve_iso_exact,
    verify_bin_factorization,
    verify_bool_factorization,
    verify_isolation_set,
)


def parse_rows(row_strs: List[str]) -> List[List[int]]:
    return [[int(ch) for ch in s] for s in row_strs]


def _solve_entry(args: Tuple[int, int, List[str]]) -> Dict:
    mid, d, row_strs = args
    M = parse_rows(row_strs)
    assert is_basic(M)
    r_real = real_rank_exact(M)
    assert r_real == d
    res = solve_all_invariants(M, known_real_rank=d, solver_name="cadical195", bin_mode="dts")
    return {
        "id": mid,
        "s": len(M),
        "t": len(M[0]),
        "ones": sum(sum(r) for r in M),
        "iso": res["iso"],
        "r_bool": res["r_bool"],
        "r_bin": res["r_bin"],
        "rows": row_strs,
        "iso_set": res["iso_set"],
        "bool_A": res["bool_factor"][0],
        "bool_B": res["bool_factor"][1],
        "bin_A": res["bin_factor"][0],
        "bin_B": res["bin_factor"][1],
    }


def solve_batch(entries: List[Dict], d: int, workers: int = 12) -> List[Dict]:
    tasks = [(e["id"], d, e["rows"]) for e in entries]
    if workers > 1 and len(tasks) > 20:
        with ProcessPoolExecutor(max_workers=workers) as ex:
            out = list(ex.map(_solve_entry, tasks, chunksize=max(1, len(tasks) // (workers * 4))))
    else:
        out = [_solve_entry(t) for t in tasks]
    out.sort(key=lambda x: x["id"])
    return out


def build_bordering_N(m: int) -> List[List[int]]:
    """Infinite non-tournament sparse family N_{2m+2} for all m >= 3 (size (2m+2)x(2m+2)).
    Built by bordering C_{2m} with u = row_0 - row_1 + row_2, v = col_1 - col_0 + col_{m+2}
    satisfying u^T C_{2m}^+ v = -1, and bottom-right corner [[0, 1], [1, 1]].
    Properties: R_real = m + 2, R_bin = R_bool = i = 2m + 2, ones = 2m^2 + 2m + 3.
    """
    assert m >= 3
    n = 2 * m
    C = circulant_C(n)
    # u = row_0 - row_1 + row_2
    u = [C[0][j] - C[1][j] + C[2][j] for j in range(n)]
    # v = col_1 - col_0 + col_{m+2}
    v = [C[i][1] - C[i][0] + C[i][m + 2] for i in range(n)]
    assert all(x in (0, 1) for x in u), f"u not binary: {u}"
    assert all(x in (0, 1) for x in v), f"v not binary: {v}"
    assert v[0] - v[1] + v[2] == -1, f"Schur scalar != -1: {v[0] - v[1] + v[2]}"

    M = []
    for i in range(n):
        M.append(list(C[i]) + [v[i], 0])
    M.append(list(u) + [0, 1])
    M.append([0] * n + [1, 1])
    return M


def run_tamper_tests():
    print("\n=== 7. Negative Tamper Tests (every PASS must be able to FAIL) ===")
    C4 = circulant_C(4)
    inv = solve_all_invariants(C4)
    # 1. Tamper isolation set: duplicate row
    bad_iso_row = [(0, 0), (0, 1)]
    try:
        verify_isolation_set(C4, bad_iso_row)
        raise RuntimeError("FAILED TO CATCH duplicate row in isolation set!")
    except AssertionError:
        pass
    # 2. Tamper isolation set: all-1 2x2 submatrix (in C4: row 0=[1,1,0,0], row 3=[1,0,0,1] -> wait (0,0),(0,1),(1,1),(1,2))
    # Use R3_A7: (1,1) and (2,2) form all-1 2x2 with (1,2) and (2,1)
    A7 = [[1, 1, 0], [0, 1, 1], [1, 1, 1]]
    try:
        verify_isolation_set(A7, [(0, 0), (1, 1), (2, 2)])
        raise RuntimeError("FAILED TO CATCH all-1 2x2 in isolation set!")
    except AssertionError:
        pass
    # 3. Tamper isolation set: 0 entry
    try:
        verify_isolation_set(C4, [(0, 2)])
        raise RuntimeError("FAILED TO CATCH 0-entry in isolation set!")
    except AssertionError:
        pass
    # 4. Tamper binary factorization: valid Boolean cover of A7 of rank 2 MUST FAIL verify_bin_factorization!
    inv7 = solve_all_invariants(A7)
    verify_bool_factorization(A7, inv7["bool_factor"][0], inv7["bool_factor"][1])
    try:
        verify_bin_factorization(A7, inv7["bool_factor"][0], inv7["bool_factor"][1])
        raise RuntimeError("FAILED TO CATCH overlapping Boolean cover in verify_bin_factorization!")
    except AssertionError:
        pass
    # 5. Tamper Boolean factorization: flip one entry of M
    A7_bad = [list(r) for r in A7]
    A7_bad[0][2] = 1
    try:
        verify_bool_factorization(A7_bad, inv7["bool_factor"][0], inv7["bool_factor"][1])
        raise RuntimeError("FAILED TO CATCH wrong Boolean product!")
    except AssertionError:
        pass
    # 6. Tamper real rank
    assert real_rank_exact(C4) == 3 and real_rank_exact(A7) == 3
    C4_bad = [list(r) for r in C4]
    C4_bad[0][2] = 1
    assert real_rank_exact(C4_bad) == 4
    print("  ALL 6 NEGATIVE TAMPER TESTS PASSED (every corrupted certificate rejected by assertion)!")


def main():
    base = Path(".")
    r5_dir = base / "rank5" / "results"
    out_dir = base / "ranks" / "results"

    # 1. Exact global MIN of i(M) and R_bool(M) via ALL basis classes for d=3, 4, 5!
    print("=== 1. Exact Global MIN of i(M) and R_bool(M) over ALL d x d nonsingular basis classes ===")
    basis_summary = {}
    for d in [3, 4, 5]:
        with open(r5_dir / f"rank{d}_basis_classes.json") as f:
            bdata = json.load(f)
        t0 = time.perf_counter()
        solved = solve_batch(bdata["classes"], d)
        dt = time.perf_counter() - t0
        min_i = min(x["iso"] for x in solved)
        min_bo = min(x["r_bool"] for x in solved)
        dist = Counter((x["iso"], x["r_bool"], x["r_bin"]) for x in solved)
        min_i_list = [x for x in solved if x["iso"] == min_i]
        min_bo_list = [x for x in solved if x["r_bool"] == min_bo]
        print(f"  d={d} ({len(solved)} basis classes, {dt:.3f}s): min i = {min_i} ({len(min_i_list)} classes), min R_bool = {min_bo} ({len(min_bo_list)} classes)")
        for triple, cnt in sorted(dist.items()):
            print(f"    (i={triple[0]}, R_bool={triple[1]}, R_bin={triple[2]}): {cnt}")
        if d == 5:
            print(f"  All d=5 basis classes achieving min R_bool={min_bo} (count={len(min_bo_list)}):")
            for x in min_bo_list[:10]:
                print(f"    id={x['id']} i={x['iso']} R_bool={x['r_bool']} R_bin={x['r_bin']} rows={x['rows']}")
            if len(min_bo_list) > 10:
                print(f"    ... ({len(min_bo_list) - 10} more)")
            if min_i < min_bo:
                print(f"  All d=5 basis classes achieving min i={min_i} (count={len(min_i_list)}):")
                for x in min_i_list[:10]:
                    print(f"    id={x['id']} i={x['iso']} R_bool={x['r_bool']} R_bin={x['r_bin']} rows={x['rows']}")
        basis_summary[f"d={d}"] = {
            "num_basis_classes": len(solved),
            "min_iso": min_i,
            "min_r_bool": min_bo,
            "num_min_iso_classes": len(min_i_list),
            "num_min_r_bool_classes": len(min_bo_list),
            "triple_distribution": {f"({a},{b},{c})": v for (a, b, c), v in sorted(dist.items())},
            "min_r_bool_examples": [{"id": x["id"], "iso": x["iso"], "r_bool": x["r_bool"], "rows": x["rows"]} for x in min_bo_list[:20]],
            "min_iso_examples": [{"id": x["id"], "iso": x["iso"], "r_bool": x["r_bool"], "rows": x["rows"]} for x in min_i_list[:20]],
        }

    # 2. ALL 689 8x8 non-2-sum rank-5 classes!
    print("\n=== 2. ALL 689 8x8 non-2-sum rank-5 classes (direct cross-check!) ===")
    with open(r5_dir / "rank5_8x8_no2sum.json") as f:
        d8 = json.load(f)
    t0 = time.perf_counter()
    s8 = solve_batch(d8["matrices"], 5)
    dt = time.perf_counter() - t0
    dist8 = Counter((x["iso"], x["r_bool"], x["r_bin"]) for x in s8)
    print(f"  Solved all {len(s8)} classes in {dt:.3f}s:")
    for triple, cnt in sorted(dist8.items()):
        print(f"    (i={triple[0]}, R_bool={triple[1]}, R_bin={triple[2]}): {cnt}")
    rbin8 = [x for x in s8 if x["r_bin"] == 8]
    full8 = [x for x in s8 if x["iso"] == 8]
    print(f"  EXACT count with R_bin=8: {len(rbin8)} (must match 29 from maximal-parent scan!)")
    print(f"  EXACT count with R_bin=R_bool=i=8: {len(full8)} (must match 3!)")
    assert len(rbin8) == 29, f"Mismatch! Got {len(rbin8)} vs 29"
    assert len(full8) == 3, f"Mismatch! Got {len(full8)} vs 3"

    # Match the 3 full-iso 8x8 IDs against C_8, M(T*_4), and N_8!
    N8 = build_bordering_N(3)
    C8 = circulant_C(8)
    for x in full8:
        M = parse_rows(x["rows"])
        if are_equivalent(M, C8):
            tag = "C_8 = M(T_trans)"
        elif are_equivalent(M, N8):
            tag = "N_8 (sparse non-tournament bordering of C_6, 27 ones)"
        else:
            tag = "M(T*_4) (skew-Hadamard tournament, 32 ones)"
        print(f"    rank5_8x8_no2sum id={x['id']}: ones={x['ones']} -> {tag}")

    # Verify exact set-equality of canonical forms between our two independent 29-class lists!
    with open(out_dir / "rank5_all_8x8_rbin8.json") as f:
        prev29 = json.load(f)["rbin_full_classes"]
    cf_prev = {canonical_form(parse_rows(x["rows"])) for x in prev29}
    cf_direct = {canonical_form(parse_rows(x["rows"])) for x in rbin8}
    assert cf_prev == cf_direct, "29-class canonical set MISMATCH between maximal-submatrix scan and direct 689 catalog!"
    print("  100% EXACT BIJECTION CONFIRMED: all 29 R_bin=8 classes identical across BOTH independent pipelines!")

    # 3. ALL 54 9x9 non-2-sum rank-5 classes!
    print("\n=== 3. ALL 54 9x9 non-2-sum rank-5 classes ===")
    with open(r5_dir / "rank5_9x9_no2sum.json") as f:
        d9 = json.load(f)
    t0 = time.perf_counter()
    s9 = solve_batch(d9["matrices"], 5)
    dt = time.perf_counter() - t0
    dist9 = Counter((x["iso"], x["r_bool"], x["r_bin"]) for x in s9)
    print(f"  Solved all {len(s9)} classes in {dt:.3f}s:")
    for triple, cnt in sorted(dist9.items()):
        print(f"    (i={triple[0]}, R_bool={triple[1]}, R_bin={triple[2]}): {cnt}")
    assert max(x["r_bin"] for x in s9) <= 8, "Unexpected 9x9 with R_bin=9!"
    print("  CONFIRMED DIRECTLY: 0/54 9x9 non-2-sum rank-5 matrices have R_bin=9 => max R_bin(9x9, R_real=5) = 8!")

    # 4. ALL 6 10x10 non-2-sum rank-5 classes!
    print("\n=== 4. ALL 6 10x10 non-2-sum rank-5 classes ===")
    with open(r5_dir / "rank5_10x10_no2sum.json") as f:
        d10 = json.load(f)
    s10 = solve_batch(d10["matrices"], 5, workers=1)
    for x in s10:
        print(f"    id={x['id']} 10x10 ones={x['ones']} i={x['iso']} R_bool={x['r_bool']} R_bin={x['r_bin']}")
    assert sum(1 for x in s10 if x["r_bin"] == 9) == 1

    # 5. ALL 95 inclusion-maximal 2-sum-free rank-5 classes (min >= 8)!
    print("\n=== 5. ALL 95 maximal 2-sum-free rank-5 classes (min(s,t) >= 8) ===")
    with open(r5_dir / "rank5_maximal_2sum_free_min8.json") as f:
        d95 = json.load(f)
    t0 = time.perf_counter()
    s95 = solve_batch(d95["matrices"], 5)
    dt = time.perf_counter() - t0
    dist95 = Counter((x["iso"], x["r_bool"], x["r_bin"]) for x in s95)
    print(f"  Solved all {len(s95)} classes in {dt:.3f}s:")
    for triple, cnt in sorted(dist95.items()):
        print(f"    (i={triple[0]}, R_bool={triple[1]}, R_bin={triple[2]}): {cnt}")
    print("  Maximal 2-sum-free classes with R_bin = 9:")
    for x in s95:
        if x["r_bin"] == 9:
            print(f"    id={x['id']} {x['s']}x{x['t']} ones={x['ones']} i={x['iso']} R_bool={x['r_bool']} R_bin={x['r_bin']}")

    # 6. Verify the new infinite non-tournament sparse bordering family N_{2m+2} for m = 3..8!
    print("\n=== 6. Verifying NEW infinite non-tournament sparse family N_{2m+2} (m=3..8, n=8..18) ===")
    n_family = []
    for m in range(3, 9):
        M = build_bordering_N(m)
        n = 2 * m + 2
        ones = sum(sum(r) for r in M)
        r_real = real_rank_exact(M)
        iso_sz, _, _ = solve_iso_exact(M)
        # Since M is n x n and iso(M) = n, R_bin = R_bool = i = n automatically!
        assert is_basic(M)
        assert not has_2sum_property(M)
        assert r_real == m + 2, f"Expected R_real={m+2}, got {r_real}"
        assert iso_sz == n, f"Expected i={n}, got {iso_sz}"
        assert ones == 2 * m * m + 2 * m + 3
        rdegs = sorted(sum(r) for r in M)
        cdegs = sorted(sum(M[i][j] for i in range(n)) for j in range(n))
        # Not regular (degree 2 row exists!), so strictly non-isomorphic to EVERY tournament M(T) (which is (m+1)-regular)!
        assert min(rdegs) == 2 and max(rdegs) == m + 1
        print(
            f"  PASS N_{n:2d} (m={m}): {n:2d}x{n:<2d} R_real={r_real} i=R_bool=R_bin={iso_sz} "
            f"ones={ones:3d} (vs C_{n}: {2*(m+1)**2}) min_deg=2 non-regular non-2-sum!"
        )
        n_family.append({
            "m": m, "n": n, "r_real": r_real, "iso": iso_sz, "r_bool": iso_sz, "r_bin": iso_sz,
            "ones": ones, "row_degrees": rdegs, "col_degrees": cdegs,
        })

    # 7. Tamper tests
    run_tamper_tests()

    # Save comprehensive auxiliary report JSON
    aux_out = {
        "basis_minima": basis_summary,
        "no2sum_8x8": {
            "total": len(s8),
            "triple_distribution": {f"({a},{b},{c})": v for (a, b, c), v in sorted(dist8.items())},
            "rbin8_count": len(rbin8),
            "full_iso8_ids": [x["id"] for x in full8],
            "rbin8_ids": [x["id"] for x in rbin8],
        },
        "no2sum_9x9": {
            "total": len(s9),
            "triple_distribution": {f"({a},{b},{c})": v for (a, b, c), v in sorted(dist9.items())},
            "max_r_bin": max(x["r_bin"] for x in s9),
        },
        "no2sum_10x10": {
            "total": len(s10),
            "results": [{"id": x["id"], "ones": x["ones"], "iso": x["iso"], "r_bool": x["r_bool"], "r_bin": x["r_bin"]} for x in s10],
        },
        "maximal_2sum_free_min8": {
            "total": len(s95),
            "triple_distribution": {f"({a},{b},{c})": v for (a, b, c), v in sorted(dist95.items())},
        },
        "bordering_family_N_2m_plus_2": n_family,
    }
    with open(out_dir / "rank5_auxiliary_results.json", "w") as f:
        json.dump(aux_out, f, indent=2)
    print(f"\nSaved auxiliary results to {out_dir / 'rank5_auxiliary_results.json'}")


if __name__ == "__main__":
    main()
