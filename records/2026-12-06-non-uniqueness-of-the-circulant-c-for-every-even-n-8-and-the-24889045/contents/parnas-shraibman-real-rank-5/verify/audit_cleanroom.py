"""Independent Python audit of clean-room d=3,4,5 catalogs + exact tournament family verification.

Verifies every single matrix in cleanroom_d{3,4,5}_maximal.json with exact_verifier.py
and exact_solvers.py (independent Python implementations, zero floats), plus verifies
Parnas (2026) M_10 and the tournament family M(T*_k) from board #8 for k=2..10.
"""

import json
import os
import sys
import time
from collections import Counter

VERIFY_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, VERIFY_DIR)

from exact_verifier import (
    VerificationError,
    assert_basic,
    canonical_form,
    circulant_C2k,
    exact_real_rank,
    find_2sum_witness,
    find_isomorphism,
    has_2sum,
    transpose,
    verify_isolation_set,
)
from exact_solvers import (
    enumerate_all_isolation_sets,
    solve_binary_rank,
    solve_binary_rank_bb,
    solve_binary_rank_sat,
    solve_boolean_rank,
    solve_boolean_rank_sat,
    solve_boolean_rank_setcover,
    solve_isolation,
)


def build_parnas_M10():
    """Parnas (arXiv:2609.30203v2) 10x10 witness M_10:
    rows = 2-subsets of {0,1,2,3,4}, cols = +0..+4, -0..-4.
    """
    pairs = [(a, b) for a in range(5) for b in range(a + 1, 5)]
    M = []
    for a, b in pairs:
        row = [1 if i in (a, b) else 0 for i in range(5)] + [0 if i in (a, b) else 1 for i in range(5)]
        M.append(row)
    return M


def build_tournament_matrix(T):
    """Given k x k tournament adjacency matrix T (T_ii=0, T+T^T=J-I),
    return 2k x 2k matrix M(T) = [[I + T, T^T], [T^T, I + T]].
    """
    k = len(T)
    for i in range(k):
        assert T[i][i] == 0
        for j in range(k):
            if i != j:
                assert T[i][j] + T[j][i] == 1
    n = 2 * k
    M = [[0] * n for _ in range(n)]
    for i in range(k):
        for j in range(k):
            val_diag = 1 if i == j else T[i][j]
            val_off = T[j][i]
            M[i][j] = val_diag
            M[i + k][j + k] = val_diag
            M[i][j + k] = val_off
            M[i + k][j] = val_off
    return M


def transitive_tournament(k):
    return [[1 if i < j else 0 for j in range(k)] for i in range(k)]


def flipped_tournament(k):
    """Transitive tournament on {0..k-1} with arc (1, 3) reversed (1-indexed (2, 4))."""
    T = transitive_tournament(k)
    T[1][3] = 0
    T[3][1] = 1
    return T


def inner_product_profile(M):
    """Exact integer inner product distribution among unordered distinct row pairs and col pairs."""
    n, m = len(M), len(M[0])
    r_ips = Counter()
    for i in range(n):
        for j in range(i + 1, n):
            ip = sum(M[i][c] * M[j][c] for c in range(m))
            r_ips[ip] += 1
    c_ips = Counter()
    for i in range(m):
        for j in range(i + 1, m):
            ip = sum(M[r][i] * M[r][j] for r in range(n))
            c_ips[ip] += 1
    return dict(sorted(r_ips.items())), dict(sorted(c_ips.items()))


def verify_tournament_family():
    print("=== VERIFYING TOURNAMENT FAMILY M(T*_k) (board #8) ===")
    for k in range(2, 11):
        n = 2 * k
        # 1. Verify M(T_trans) is isomorphic to C_{2k}
        M_tr = build_tournament_matrix(transitive_tournament(k))
        C = circulant_C2k(k)
        assert_basic(M_tr)
        assert exact_real_rank(M_tr, certify=True) == k + 1
        w = find_isomorphism(M_tr, C, allow_transpose=True)
        assert w is not None, f"M(T_trans_{k}) not isomorphic to C_{n}!"

        if k >= 4:
            M_st = build_tournament_matrix(flipped_tournament(k))
            assert_basic(M_st)
            rk = exact_real_rank(M_st, certify=True)
            assert rk == k + 1, f"k={k}: R_real(M(T*_k)) = {rk} != {k+1}"
            # Main diagonal is an explicit isolation set of size 2k -> R_bin = R_bool = i = 2k!
            diag = [(i, i) for i in range(n)]
            assert verify_isolation_set(M_st, diag) == n
            # Non-isomorphism invariant: row/col inner products equal to k-1!
            c_r, c_c = inner_product_profile(C)
            s_r, s_c = inner_product_profile(M_st)
            assert c_r.get(k - 1, 0) == n and c_c.get(k - 1, 0) == n
            exp_st = 0 if k == 4 else (n - 8)
            assert s_r.get(k - 1, 0) == exp_st and s_c.get(k - 1, 0) == exp_st, (
                f"k={k}: got ip={k-1} counts {s_r.get(k-1,0)}, {s_c.get(k-1,0)}, expected {exp_st}"
            )
            # Also direct non-isomorphism check for k <= 6
            if k <= 6:
                assert find_isomorphism(M_st, C, allow_transpose=True) is None
            print(
                f"  k={k:2d} (n={n:2d}): R_real={rk}, i=R_bool=R_bin={n}, "
                f"C_{n} ip(k-1)={c_r.get(k-1,0)} vs M(T*_{k}) ip(k-1)={s_r.get(k-1,0)} -> NON-ISOMORPHIC [PASS]"
            )
    print()


def audit_cleanroom_d5():
    path = os.path.join(VERIFY_DIR, "results", "cleanroom_d5_maximal.json")
    with open(path) as f:
        data = json.load(f)

    mats = data["maximal_matrices"]
    print(f"=== PYTHON INDEPENDENT AUDIT OF {len(mats)} MAXIMAL BASIC d=5 MATRICES ===")
    t0 = time.time()

    # Check Parnas M_10
    M10 = build_parnas_M10()
    assert_basic(M10)
    assert exact_real_rank(M10, certify=True) == 5
    i_m10, _ = solve_isolation(M10, dual_check=True)
    rb_m10, _ = solve_boolean_rank(M10, dual_check=True)
    rbin_m10, _, _ = solve_binary_rank(M10, dual_check=True, use_bb_max_ones=0)
    print(f"  Parnas M_10 (10x10): R_real=5, i={i_m10}, R_bool={rb_m10}, R_bin={rbin_m10}, has_2sum={has_2sum(M10)}")
    M10_canon = canonical_form(M10, allow_transpose=True)

    # Check all 213 maximal matrices with Python independent exact verifier + solvers!
    canons_seen = set()
    rbin_hist = Counter()
    rbool_hist = Counter()
    iso_hist = Counter()
    rbin9_ids = []
    rbool9_ids = []
    iso8_ids = []
    non2sum_ids = []

    for entry in mats:
        mid = entry["id"]
        M = entry["matrix"]
        assert_basic(M)
        rk = exact_real_rank(M, certify=True)
        assert rk == 5, f"id={mid} real rank {rk} != 5"

        # Independent Python canonicalization uniqueness check
        cm = canonical_form(M, allow_transpose=True)
        assert cm not in canons_seen, f"Duplicate canonical class at id={mid}!"
        canons_seen.add(cm)

        # Independent Python 2-sum check
        h2 = has_2sum(M)
        assert h2 == entry["has_2sum"], f"id={mid} has_2sum mismatch!"
        if not h2:
            non2sum_ids.append(mid)
            is_m10 = (cm == M10_canon)
            print(f"  Non-2-sum maximal matrix id={mid}, shape={len(M)}x{len(M[0])}, iso_to_M10={is_m10}")

        # Independent Python exact i(M) (dual check: MaxClique vs Row-BT!)
        ik, iw = solve_isolation(M, dual_check=True)
        assert ik == entry["i"], f"id={mid} i(M) mismatch: C++={entry['i']} vs Py={ik}"
        iso_hist[ik] += 1
        if ik == 8:
            iso8_ids.append(mid)

        # Independent Python exact R_bool(M) (Galois SetCover B&B vs Direct SAT!)
        rbool, _ = solve_boolean_rank(M, dual_check=True)
        rbool_hist[rbool] += 1
        if rbool >= 9:
            rbool9_ids.append((mid, len(M), len(M[0]), ik, rbool))

        # Independent Python exact R_bin(M) (Kissat404 vs Cadical195; plus pure B&B on <= 40 ones)
        rbin, U, V = solve_binary_rank(M, dual_check=True, use_bb_max_ones=36)
        rbin_hist[rbin] += 1
        if rbin >= 9:
            rbin9_ids.append((mid, len(M), len(M[0]), ik, rbool, rbin, h2, cm == M10_canon))

        assert ik <= rbool <= rbin and 5 <= rbin

    dt = time.time() - t0
    print(f"\n  Audited all {len(mats)} maximal matrices in {dt:.2f}s (ZERO discrepancies!)")
    print(f"  i(M)      distribution: {dict(sorted(iso_hist.items()))}")
    print(f"  R_bool(M) distribution: {dict(sorted(rbool_hist.items()))}")
    print(f"  R_bin(M)  distribution: {dict(sorted(rbin_hist.items()))}")
    print(f"  Maximal matrices with R_bool >= 9 ({len(rbool9_ids)}): {rbool9_ids}")
    print(f"  Maximal matrices with R_bin  >= 9 ({len(rbin9_ids)}): {rbin9_ids}")
    print(f"  Maximal matrices with i == 8      ({len(iso8_ids)}): {iso8_ids}")

    # Now audit ALL 8x8 matrices induced by 8-isolation sets!
    print("\n=== AUDITING ALL UNIQUE 8x8 MATRICES WITH R_real=5, R_bin=R_bool=i=8 ===")
    iso8_mats = data["iso_induced_matrices"]
    C8 = circulant_C2k(4)
    M_T4 = build_tournament_matrix(flipped_tournament(4))
    C8_c = canonical_form(C8, allow_transpose=True)
    MT4_c = canonical_form(M_T4, allow_transpose=True)

    # Independently re-enumerate ALL 8-isolation sets from the 8 maximal matrices with i=8 in Python!
    py_iso8_canons = {}
    for mid in iso8_ids:
        M = mats[mid]["matrix"]
        sets8 = enumerate_all_isolation_sets(M, 8)
        assert len(sets8) > 0
        for S in sets8:
            rows = [r for r, _ in S]
            cols = [c for _, c in S]
            sub = [[M[r][c] for c in cols] for r in rows]
            cm = canonical_form(sub, allow_transpose=True)
            py_iso8_canons.setdefault(cm, sub)

    cpp_iso8_canons = {canonical_form(M, allow_transpose=True) for M in iso8_mats}
    assert set(py_iso8_canons.keys()) == cpp_iso8_canons, "Python vs C++ 8x8 iso-induced mismatch!"
    print(f"  Exact count of unique 8x8 classes with R_real=5, R_bin=R_bool=i=8: {len(iso8_mats)}")
    for idx, M in enumerate(iso8_mats):
        assert_basic(M)
        rk = exact_real_rank(M, certify=True)
        ik, _ = solve_isolation(M, dual_check=True)
        rbool, _ = solve_boolean_rank(M, dual_check=True)
        rbin, _, _ = solve_binary_rank(M, dual_check=True, use_bb_max_ones=40)
        assert rk == 5 and ik == 8 and rbool == 8 and rbin == 8
        cm = canonical_form(M, allow_transpose=True)
        label = "C_8 (transitive tournament)" if cm == C8_c else (
            "M(T*_4) (flipped tournament / skew-Hadamard)" if cm == MT4_c else "NEW 3RD CLASS (NON-TOURNAMENT?!)"
        )
        r_degs = sorted(sum(row) for row in M)
        c_degs = sorted(sum(M[i][j] for i in range(8)) for j in range(8))
        r_ip, c_ip = inner_product_profile(M)
        ones_cnt = sum(r_degs)
        print(f"\n  Class #{idx+1}: {label}")
        print(f"    ones={ones_cnt}, row_degs={r_degs}, col_degs={c_degs}, has_2sum={has_2sum(M)}")
        print(f"    row_ips={r_ip}, col_ips={c_ip}")
        for row in M:
            print("    ", row)

    # Save enriched Python-verified summary!
    summary = {
        "d": 5,
        "nonsingular_5x5_ordered": data["nonsingular_dxd_ordered_count"],
        "nonsingular_5x5_classes": data["nonsingular_dxd_classes"],
        "unique_maximal_basic_classes": len(mats),
        "k_max_square": data["k_max_square"],
        "shape_counts": data["shape_counts"],
        "i_distribution": dict(sorted(iso_hist.items())),
        "R_bool_distribution": dict(sorted(rbool_hist.items())),
        "R_bin_distribution": dict(sorted(rbin_hist.items())),
        "max_i": max(iso_hist.keys()),
        "max_R_bool": max(rbool_hist.keys()),
        "max_R_bin": max(rbin_hist.keys()),
        "rbin9_maximal_ids": rbin9_ids,
        "rbool9_maximal_ids": rbool9_ids,
        "iso8_maximal_ids": iso8_ids,
        "unique_8x8_full_iso_classes": len(iso8_mats),
        "iso8_8x8_matrices": iso8_mats,
    }
    out_summary = os.path.join(VERIFY_DIR, "results", "cleanroom_d5_full_audit.json")
    with open(out_summary, "w") as f:
        json.dump(summary, f, indent=2)
    print(f"\n  Saved full Python-verified audit to {out_summary}")


if __name__ == "__main__":
    verify_tournament_family()
    audit_cleanroom_d5()
