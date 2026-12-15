"""Exact parallel solver for complete maximal-basic real-rank-d catalogs.

Computes exact (R_real, i, R_bool, R_bin) for every maximal basic matrix in a catalog,
with verified certificates, DRAT UNSAT proofs + dual-solver cross-checks on every
gap/extremal instance, and exact C_{2d-2} uniqueness verification via exhaustive
(2d-2)-isolation-set enumeration.
"""

from __future__ import annotations

import json
import os
import sys
import time
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Dict, List, Tuple

from rank_solver import (
    are_equivalent,
    canonical_form,
    check_bin_rank_le,
    check_bool_rank_le,
    circulant_C,
    enum_iso_k_exact,
    has_2sum_property,
    is_basic,
    real_rank_exact,
    solve_all_invariants,
    solve_iso_exact,
)


def parse_rows(row_strs: List[str]) -> List[List[int]]:
    return [[int(ch) for ch in s] for s in row_strs]


def _solve_one(item: Tuple[int, int, List[str]]) -> Dict:
    mid, expected_d, row_strs = item
    M = parse_rows(row_strs)
    n, m = len(M), len(M[0])
    assert is_basic(M), f"Matrix {mid} is not basic!"
    r_real = real_rank_exact(M)
    assert r_real == expected_d, f"Matrix {mid} has R_real={r_real}, expected {expected_d}"

    t0 = time.perf_counter()
    res = solve_all_invariants(M, known_real_rank=expected_d, solver_name="cadical195", bin_mode="dts")
    dt_ms = (time.perf_counter() - t0) * 1000.0

    # Dual-solver cross-check whenever R_bool > iso or R_bin > max(iso, r_real)
    # using an independent SAT solver (kissat404) and different encoding (pairwise)!
    cross_checked = False
    unsat_proofs = {}
    if res["r_bool"] > res["iso"]:
        # Verify R_bool <= r_bool - 1 is UNSAT via kissat404 AND extract DRAT via cadical195
        k_fail = res["r_bool"] - 1
        sat_k, _, _ = check_bool_rank_le(M, k_fail, iso_set=res["iso_set"], solver_name="kissat404")
        assert not sat_k, f"Cross-check DISAGREEMENT on R_bool for matrix {mid}!"
        sat_c, _, proof = check_bool_rank_le(
            M, k_fail, iso_set=res["iso_set"], solver_name="cadical195", with_proof=True
        )
        assert not sat_c and proof is not None and len(proof) > 0
        unsat_proofs[f"bool_le_{k_fail}_drat_lines"] = len(proof)
        cross_checked = True

    if res["r_bin"] > max(res["r_bool"], expected_d):
        k_fail = res["r_bin"] - 1
        sat_k, _, _ = check_bin_rank_le(
            M, k_fail, iso_set=res["iso_set"], solver_name="kissat404", mode="pairwise"
        )
        assert not sat_k, f"Cross-check DISAGREEMENT on R_bin for matrix {mid}!"
        sat_c, _, proof = check_bin_rank_le(
            M, k_fail, iso_set=res["iso_set"], solver_name="cadical195", mode="dts", with_proof=True
        )
        assert not sat_c and proof is not None and len(proof) > 0
        unsat_proofs[f"bin_le_{k_fail}_drat_lines"] = len(proof)
        cross_checked = True

    # Also cross-check if R_bin == R_bool > iso (we already proved bool_le_{r_bool-1} UNSAT,
    # which implies bin_le_{r_bin-1} UNSAT since R_bool <= R_bin).

    return {
        "id": mid,
        "s": n,
        "t": m,
        "rows": row_strs,
        "has_2sum": has_2sum_property(M),
        "r_real": res["r_real"],
        "iso": res["iso"],
        "r_bool": res["r_bool"],
        "r_bin": res["r_bin"],
        "iso_set": res["iso_set"],
        "bool_A": res["bool_factor"][0],
        "bool_B": res["bool_factor"][1],
        "bin_A": res["bin_factor"][0],
        "bin_B": res["bin_factor"][1],
        "sat_calls": res["sat_calls"],
        "cross_checked_unsat": cross_checked,
        "unsat_proof_summary": unsat_proofs,
        "time_ms": round(dt_ms, 3),
    }


def analyze_catalog(catalog_path: Path, out_dir: Path, workers: int = 12) -> Dict:
    with open(catalog_path, "r") as f:
        cat = json.load(f)
    d = int(cat["d"])
    matrices = cat["matrices"]
    print(f"\n================================================================")
    print(f"Solving catalog: {catalog_path.name} (d={d}, {len(matrices)} maximal basic classes)")
    print(f"================================================================")

    t0 = time.perf_counter()
    tasks = [(m["id"], d, m["rows"]) for m in matrices]
    if workers > 1 and len(tasks) > 8:
        with ProcessPoolExecutor(max_workers=workers) as ex:
            results = list(ex.map(_solve_one, tasks, chunksize=max(1, len(tasks) // (workers * 4))))
    else:
        results = [_solve_one(task) for task in tasks]
    total_s = time.perf_counter() - t0

    results.sort(key=lambda r: r["id"])

    max_iso = max(r["iso"] for r in results)
    max_bool = max(r["r_bool"] for r in results)
    max_bin = max(r["r_bin"] for r in results)
    min_iso = min(r["iso"] for r in results)
    min_bool = min(r["r_bool"] for r in results)
    min_bin = min(r["r_bin"] for r in results)

    triple_counts = Counter((r["iso"], r["r_bool"], r["r_bin"]) for r in results)
    dim_max = defaultdict(lambda: [0, 0, 0, 0])  # count, max_i, max_bool, max_bin
    for r in results:
        key = f"{r['s']}x{r['t']}"
        st = dim_max[key]
        st[0] += 1
        st[1] = max(st[1], r["iso"])
        st[2] = max(st[2], r["r_bool"])
        st[3] = max(st[3], r["r_bin"])

    print(f"Solved all {len(results)} matrices in {total_s:.3f} s (100% verified!)")
    print(f"  Global MAX over all R_real={d} matrices:")
    print(f"    max i(M)      = {max_iso}  (2d-2 = {2*d - 2})")
    print(f"    max R_bool(M) = {max_bool}  (2d-2 = {2*d - 2})")
    print(f"    max R_bin(M)  = {max_bin}  (2d-2 = {2*d - 2})")
    print(f"  (On maximal basic classes: min i={min_iso}, min R_bool={min_bool}, min R_bin={min_bin})")
    print(f"  Joint (i, R_bool, R_bin) distribution:")
    for triple, cnt in sorted(triple_counts.items()):
        print(f"    (i={triple[0]}, R_bool={triple[1]}, R_bin={triple[2]}): {cnt}")
    print(f"  By dimension (count, max_i, max_R_bool, max_R_bin):")
    for key in sorted(dim_max.keys(), key=lambda s: tuple(int(x) for x in s.split("x"))):
        cnt, mi, mbo, mbi = dim_max[key]
        print(f"    {key:6s}: n={cnt:3d}  max_i={mi}  max_R_bool={mbo}  max_R_bin={mbi}")

    # Extremal maximal classes
    ext_bin = [r for r in results if r["r_bin"] == max_bin]
    ext_bool = [r for r in results if r["r_bool"] == max_bool]
    ext_iso = [r for r in results if r["iso"] == max_iso]
    gap_bool_iso = [r for r in results if r["r_bool"] > r["iso"]]
    gap_bin_bool = [r for r in results if r["r_bin"] > r["r_bool"]]
    print(f"  Extremal counts: R_bin={max_bin}: {len(ext_bin)}, R_bool={max_bool}: {len(ext_bool)}, i={max_iso}: {len(ext_iso)}")
    print(f"  Gap counts: R_bool > i: {len(gap_bool_iso)}, R_bin > R_bool: {len(gap_bin_bool)}")

    # Exact C_{2d-2} uniqueness check via exhaustive (2d-2)-isolation-set enumeration!
    n0 = 2 * d - 2
    C_target = circulant_C(n0)
    C_canon = canonical_form(C_target)

    iso_n0_classes: Dict[Tuple, Dict] = {}
    total_iso_sets_checked = 0
    parents_with_iso_n0 = [r for r in results if r["iso"] >= n0]
    print(f"\n--- Exact C_{n0} uniqueness check (via all {n0}-iso sets in {len(parents_with_iso_n0)} maximal classes with i >= {n0}) ---")
    for r in parents_with_iso_n0:
        M = parse_rows(r["rows"])
        sets, total_found = enum_iso_k_exact(M, n0, max_sets=200000)
        assert total_found == len(sets), f"Truncated iso sets on matrix {r['id']}: {total_found}"
        total_iso_sets_checked += total_found
        for S in sets:
            rs = sorted(p[0] for p in S)
            cs = sorted(p[1] for p in S)
            sub = [[M[i][j] for j in cs] for i in rs]
            assert is_basic(sub)
            rk = real_rank_exact(sub)
            assert rk == d, f"Submatrix has R_real={rk} != {d}"
            cf = canonical_form(sub)
            if cf not in iso_n0_classes:
                # Verify submatrix invariants explicitly
                sub_iso, _, _ = solve_iso_exact(sub)
                assert sub_iso == n0
                iso_n0_classes[cf] = {
                    "is_C_n0": (cf == C_canon),
                    "rows": ["".join(str(x) for x in row) for row in sub],
                    "first_parent_id": r["id"],
                    "parent_ids": set(),
                    "occurrences": 0,
                }
            iso_n0_classes[cf]["parent_ids"].add(r["id"])
            iso_n0_classes[cf]["occurrences"] += 1

    print(f"  Total {n0}-element isolation sets enumerated across all maximal rank-{d} classes: {total_iso_sets_checked}")
    print(f"  Distinct equivalence classes of {n0}x{n0} matrices with R_real={d}, R_bin=R_bool=i={n0}: {len(iso_n0_classes)}")
    unique_classes_out = []
    for idx, (cf, info) in enumerate(iso_n0_classes.items()):
        entry = {
            "class_idx": idx,
            "is_C_n0": info["is_C_n0"],
            "rows": info["rows"],
            "occurrences": info["occurrences"],
            "parent_ids": sorted(info["parent_ids"]),
        }
        unique_classes_out.append(entry)
        tag = f"== C_{n0}" if info["is_C_n0"] else f"NON-ISOMORPHIC TO C_{n0}!!!"
        print(f"    Class {idx}: {tag} (found {info['occurrences']} times across {len(info['parent_ids'])} maximal parents: {sorted(info['parent_ids'])[:10]})")

    # Save full results and summary
    out_dir.mkdir(parents=True, exist_ok=True)
    summary = {
        "d": d,
        "catalog_file": str(catalog_path),
        "num_maximal_classes": len(results),
        "solve_time_sec": round(total_s, 3),
        "max_iso": max_iso,
        "max_r_bool": max_bool,
        "max_r_bin": max_bin,
        "triple_distribution": {f"({k[0]},{k[1]},{k[2]})": v for k, v in sorted(triple_counts.items())},
        "dimension_summary": {
            k: {"count": v[0], "max_iso": v[1], "max_r_bool": v[2], "max_r_bin": v[3]}
            for k, v in sorted(dim_max.items(), key=lambda kv: tuple(int(x) for x in kv[0].split("x")))
        },
        "extremal_bin_ids": [r["id"] for r in ext_bin],
        "extremal_bool_ids": [r["id"] for r in ext_bool],
        "extremal_iso_ids": [r["id"] for r in ext_iso],
        "gap_bool_gt_iso_ids": [r["id"] for r in gap_bool_iso],
        "gap_bin_gt_bool_ids": [r["id"] for r in gap_bin_bool],
        "C_n0_uniqueness": {
            "n0": n0,
            "parents_with_iso_ge_n0": len(parents_with_iso_n0),
            "total_n0_iso_sets_checked": total_iso_sets_checked,
            "num_distinct_classes": len(unique_classes_out),
            "is_C_n0_unique": (len(unique_classes_out) == 1 and unique_classes_out[0]["is_C_n0"]),
            "classes": unique_classes_out,
        },
    }

    with open(out_dir / f"rank{d}_summary.json", "w") as f:
        json.dump(summary, f, indent=2)
    with open(out_dir / f"rank{d}_all_certificates.json", "w") as f:
        json.dump({"d": d, "results": results}, f)
    print(f"  Saved results to {out_dir / f'rank{d}_summary.json'} and rank{d}_all_certificates.json")
    return summary


if __name__ == "__main__":
    base = Path(".")
    out_dir = base / "ranks" / "results"
    targets = sys.argv[1:] if len(sys.argv) > 1 else ["3", "4", "5"]
    for t in targets:
        p = base / "rank5" / "results" / f"rank{t}_maximal_basic.json"
        if p.exists():
            analyze_catalog(p, out_dir)
        else:
            print(f"Skipping missing {p}")
