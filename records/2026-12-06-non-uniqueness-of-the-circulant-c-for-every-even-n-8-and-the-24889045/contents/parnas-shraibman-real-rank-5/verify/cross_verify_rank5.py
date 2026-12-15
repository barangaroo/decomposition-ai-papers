"""Clean-room matrix-for-matrix cross-verification of rank5-classifier's catalogs
against verifier's independent clean-room C++20 enumeration (zero floats, explicit witnesses).
"""

import json
import os
import sys
import time
from collections import Counter

VERIFY_DIR = os.path.dirname(os.path.abspath(__file__))
CAMPAIGN_DIR = os.path.dirname(VERIFY_DIR)
RANK5_RES = os.path.join(CAMPAIGN_DIR, "rank5", "results")
VERIFY_RES = os.path.join(VERIFY_DIR, "results")
sys.path.insert(0, VERIFY_DIR)

from exact_verifier import (
    VerificationError,
    assert_basic,
    canonical_form,
    circulant_C2k,
    exact_det_bareiss,
    exact_real_rank,
    find_isomorphism,
    has_2sum,
    verify_isomorphism,
)


def parse_row_strings(rows):
    return [[int(ch) for ch in s] for s in rows]


def verify_bijection(name, mats_a, mats_b):
    """Verify exact 1-to-1 bijection up to row/col perm & transpose between mats_a and mats_b,
    verifying an explicit isomorphism witness for EVERY matched pair!
    """
    assert len(mats_a) == len(mats_b), f"{name}: count mismatch {len(mats_a)} vs {len(mats_b)}"
    map_a = {}
    for idx, M in enumerate(mats_a):
        c = canonical_form(M, allow_transpose=True)
        assert c not in map_a, f"{name}: duplicate class inside set A at idx={idx}"
        map_a[c] = (idx, M)

    map_b = {}
    for idx, M in enumerate(mats_b):
        c = canonical_form(M, allow_transpose=True)
        assert c not in map_b, f"{name}: duplicate class inside set B at idx={idx}"
        map_b[c] = (idx, M)

    only_a = set(map_a.keys()) - set(map_b.keys())
    only_b = set(map_b.keys()) - set(map_a.keys())
    if only_a or only_b:
        raise VerificationError(
            f"{name}: BIJECTION FAILED! only_in_A={len(only_a)}, only_in_B={len(only_b)}"
        )

    for c, (ia, ma) in map_a.items():
        ib, mb = map_b[c]
        w = find_isomorphism(ma, mb, allow_transpose=True)
        if w is None:
            raise VerificationError(f"{name}: canonical match but no isomorphism found for A[{ia}] vs B[{ib}]!")
        verify_isomorphism(ma, mb, w)
    print(f"[PASS] {name}: EXACT 1-to-1 bijection across all {len(mats_a)} classes (explicit witnesses verified!)")


def verify_basis_catalog(d, expected_a055165, expected_classes):
    path = os.path.join(RANK5_RES, f"rank{d}_basis_classes.json")
    data = json.load(open(path))
    classes = data["classes"]
    assert data["total_ordered_nonsingular"] == expected_a055165
    assert data["num_basis_classes"] == expected_classes == len(classes)

    canons = set()
    orbit_sum = 0
    det_hist = Counter()
    dfact = 1
    for i in range(2, d + 1):
        dfact *= i
    group_order = 2 * dfact * dfact

    for entry in classes:
        M = parse_row_strings(entry["rows"])
        assert len(M) == d and len(M[0]) == d
        assert_basic(M)
        det = abs(exact_det_bareiss(M))
        assert det > 0 and det == entry["det"], f"d={d} id={entry['id']} det mismatch: {det} vs {entry['det']}"
        det_hist[det] += 1
        assert entry["stab"] * entry["orbit"] == group_order, f"d={d} id={entry['id']} stab*orbit != {group_order}"
        orbit_sum += entry["orbit"]
        c = canonical_form(M, allow_transpose=True)
        assert c not in canons, f"d={d} duplicate basis class id={entry['id']}"
        canons.add(c)

    assert orbit_sum == expected_a055165, f"d={d} orbit sum {orbit_sum} != {expected_a055165}"
    print(f"[PASS] rank{d}_basis_classes.json: {len(classes)} distinct nonsingular classes, "
          f"sum(orbits)={orbit_sum}==A055165({d}), |det| dist={dict(sorted(det_hist.items()))}")


def verify_maximal_bijection(d):
    r5 = json.load(open(os.path.join(RANK5_RES, f"rank{d}_maximal_basic.json")))
    cr = json.load(open(os.path.join(VERIFY_RES, f"cleanroom_d{d}_maximal.json")))

    assert r5["total_raw_bicliques"] == cr["total_raw_maximal_bicliques"], (
        f"d={d} raw bicliques mismatch: {r5['total_raw_bicliques']} vs {cr['total_raw_maximal_bicliques']}"
    )
    assert r5["k_max_square"] == cr["k_max_square"]

    mats_r5 = [parse_row_strings(e["rows"]) for e in r5["matrices"]]
    mats_cr = [e["matrix"] for e in cr["maximal_matrices"]]
    for e, M in zip(r5["matrices"], mats_r5):
        assert_basic(M)
        assert exact_real_rank(M, certify=True) == d
        assert has_2sum(M) == e["has_2sum"]

    verify_bijection(f"d={d} maximal basic matrices (rank5 vs cleanroom)", mats_r5, mats_cr)


def verify_no2sum_file(fname, expected_count, expected_size=None):
    path = os.path.join(RANK5_RES, fname)
    data = json.load(open(path))
    mats = data["matrices"]
    assert data["count"] == expected_count == len(mats), f"{fname}: count mismatch"
    canons = set()
    shape_counts = Counter()
    for entry in mats:
        M = parse_row_strings(entry["rows"])
        n, m = len(M), len(M[0])
        assert n == entry["s"] and m == entry["t"]
        if expected_size is not None:
            assert n == expected_size and m == expected_size
        assert_basic(M)
        assert exact_real_rank(M, certify=True) == 5
        assert not has_2sum(M), f"{fname} id={entry['id']} HAS 2-sum property!"
        c = canonical_form(M, allow_transpose=True)
        assert c not in canons, f"{fname} duplicate class id={entry['id']}"
        canons.add(c)
        shape_counts[(min(n, m), max(n, m))] += 1
    print(f"[PASS] {fname}: all {len(mats)} matrices verified basic, R_real=5, 2-sum-free, pairwise distinct! "
          f"shapes={dict(sorted(shape_counts.items()))}")
    return canons


if __name__ == "__main__":
    t0 = time.time()
    verify_basis_catalog(3, 174, 7)
    verify_basis_catalog(4, 22560, 43)
    verify_basis_catalog(5, 12514320, 661)

    verify_maximal_bijection(3)
    verify_maximal_bijection(4)
    verify_maximal_bijection(5)

    verify_no2sum_file("rank5_11x11_no2sum.json", 0, expected_size=11)
    verify_no2sum_file("rank5_10x10_no2sum.json", 6, expected_size=10)
    verify_no2sum_file("rank5_9x9_no2sum.json", 54, expected_size=9)
    verify_no2sum_file("rank5_8x8_no2sum.json", 689, expected_size=8)
    verify_no2sum_file("rank5_maximal_2sum_free_min8.json", 95, expected_size=None)
    print(f"\nALL rank5-classifier CATALOG CHECKS PASSED in {time.time() - t0:.2f}s!")
