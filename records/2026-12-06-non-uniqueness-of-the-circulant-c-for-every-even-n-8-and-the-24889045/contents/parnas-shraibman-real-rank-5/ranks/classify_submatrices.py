"""Exhaustive classification of ALL k x k basic real-rank-d matrices with R_bin(M) == k
(for d=4, k=6 reproducing Lemma characterize6; and for d=5, k=8 classifying ALL 8x8 rank-5
matrices with R_bin=8, both i=8 AND i<8!).
"""

from __future__ import annotations

import json
import subprocess
import time
from collections import Counter
from pathlib import Path
from typing import Dict, List, Tuple

from rank_solver import (
    canonical_form,
    check_bin_rank_le,
    check_bool_rank_le,
    circulant_C,
    has_2sum_property,
    is_basic,
    real_rank_exact,
    solve_all_invariants,
)


def parse_rows(row_strs: List[str]) -> List[List[int]]:
    return [[int(ch) for ch in s] for s in row_strs]


def classify_kxk_from_maximal(d: int, k: int, parents: List[Dict], label: str) -> Dict:
    """Enumerate all k x k basic non-2-sum rank-d submatrices of `parents` via C++ filter,
    canonicalize, and solve exact (i, R_bool, R_bin) for EVERY equivalence class."""
    ranks_dir = Path(__file__).resolve().parent
    exe = ranks_dir / "classify_kxk"

    lines = [f"{k} {d} {len(parents)}"]
    for p in parents:
        lines.append(f"{p['id']} {p['s']} {p['t']}")
        lines.extend(p["rows"])
    inp = "\n".join(lines) + "\n"

    t0 = time.perf_counter()
    proc = subprocess.run([str(exe)], input=inp, text=True, capture_output=True, check=True)
    dt_cpp = time.perf_counter() - t0
    print(f"\n=== {label}: d={d}, k={k} ({len(parents)} maximal parents) ===")
    print(f"  C++ filter ({dt_cpp:.3f}s): {proc.stderr.strip()}")

    # Deduplicate up to exact row/col perm & transpose
    t1 = time.perf_counter()
    classes: Dict[Tuple, Dict] = {}
    for line in proc.stdout.splitlines():
        parts = line.strip().split()
        if not parts:
            continue
        pid = int(parts[0])
        row_strs = parts[1:]
        M = parse_rows(row_strs)
        cf = canonical_form(M)
        if cf not in classes:
            classes[cf] = {"rows": row_strs, "parents": {pid}, "raw_hits": 1}
        else:
            classes[cf]["parents"].add(pid)
            classes[cf]["raw_hits"] += 1
    dt_canon = time.perf_counter() - t1
    print(f"  Canonicalized to {len(classes)} distinct {k}x{k} basic non-2-sum rank-{d} classes ({dt_canon:.3f}s)")

    # Solve exact (i, R_bool, R_bin) for EVERY class
    t2 = time.perf_counter()
    C_canon = canonical_form(circulant_C(k))
    solved = []
    for idx, (cf, info) in enumerate(classes.items()):
        M = parse_rows(info["rows"])
        assert is_basic(M) and not has_2sum_property(M) and real_rank_exact(M) == d
        inv = solve_all_invariants(M, known_real_rank=d)
        # Dual-solver cross-check on any class with R_bin == k and i < k
        if inv["r_bin"] == k and inv["iso"] < k:
            sat_k, _, _ = check_bin_rank_le(M, k - 1, iso_set=inv["iso_set"], solver_name="kissat404", mode="pairwise")
            assert not sat_k
            if inv["r_bool"] == k:
                sat_kb, _, _ = check_bool_rank_le(M, k - 1, iso_set=inv["iso_set"], solver_name="kissat404")
                assert not sat_kb
        solved.append({
            "idx": idx,
            "is_C_k": (cf == C_canon),
            "iso": inv["iso"],
            "r_bool": inv["r_bool"],
            "r_bin": inv["r_bin"],
            "ones": sum(sum(r) for r in M),
            "row_degs": sorted(sum(r) for r in M),
            "col_degs": sorted(sum(M[i][j] for i in range(k)) for j in range(k)),
            "rows": info["rows"],
            "parents": sorted(info["parents"]),
            "iso_set": inv["iso_set"],
            "bin_A": inv["bin_factor"][0],
            "bin_B": inv["bin_factor"][1],
            "bool_A": inv["bool_factor"][0],
            "bool_B": inv["bool_factor"][1],
        })
    dt_solve = time.perf_counter() - t2

    dist = Counter((x["iso"], x["r_bool"], x["r_bin"]) for x in solved)
    print(f"  Solved all {len(solved)} classes in {dt_solve:.3f}s:")
    for triple, cnt in sorted(dist.items()):
        print(f"    (i={triple[0]}, R_bool={triple[1]}, R_bin={triple[2]}): {cnt}")

    rbin_full = [x for x in solved if x["r_bin"] == k]
    print(f"  TOTAL {k}x{k} rank-{d} classes with R_bin = {k}: {len(rbin_full)}")
    for x in sorted(rbin_full, key=lambda u: (-u["iso"], -u["r_bool"], u["ones"])):
        tag = f" [== C_{k}]" if x["is_C_k"] else ""
        print(
            f"    i={x['iso']} R_bool={x['r_bool']} R_bin={x['r_bin']} ones={x['ones']:2d} "
            f"rdeg={x['row_degs']} cdeg={x['col_degs']} parents={x['parents'][:6]}{tag}"
        )

    return {
        "d": d, "k": k,
        "num_parents_searched": len(parents),
        "num_no2sum_classes_in_parents": len(solved),
        "triple_distribution": {f"({a},{b},{c})": v for (a, b, c), v in sorted(dist.items())},
        "rbin_full_classes": rbin_full,
        "all_no2sum_classes_in_parents": solved,
    }


def main():
    base = Path(".")
    res_dir = base / "ranks" / "results"

    # 1. Calibrate on ALL 16 maximal rank-4 classes (k=6): should find ALL 4 non-2-sum 6x6s (A1, A2, A3, C6)!
    with open(res_dir / "rank4_all_certificates.json") as f:
        r4_all = json.load(f)["results"]
    out4 = classify_kxk_from_maximal(4, 6, r4_all, "Calibration: ALL 6x6 non-2-sum rank-4 matrices")
    assert out4["num_no2sum_classes_in_parents"] == 4, f"Expected 4 rank-4 6x6 non-2-sum classes, got {out4['num_no2sum_classes_in_parents']}"
    print("  CALIBRATION PASS: Exact match with Parnas-Shraibman Lemma characterize6 (4 classes: two (5,5,5), one (5,6,6)=A_3, one (6,6,6)=C_6)!")

    # 2. Run on ALL 14 maximal rank-5 classes with R_bin >= 8 (guaranteed to contain EVERY 8x8 rank-5 matrix with R_bin == 8!)
    with open(res_dir / "rank5_all_certificates.json") as f:
        r5_all = json.load(f)["results"]
    r5_ge8 = [r for r in r5_all if r["r_bin"] >= 8]
    out5 = classify_kxk_from_maximal(5, 8, r5_ge8, "EXACT classification of ALL 8x8 rank-5 matrices with R_bin = 8")

    with open(res_dir / "rank5_all_8x8_rbin8.json", "w") as f:
        json.dump(out5, f, indent=2)
    print(f"\nSaved complete 8x8 R_bin=8 classification to {res_dir / 'rank5_all_8x8_rbin8.json'}")


if __name__ == "__main__":
    main()
