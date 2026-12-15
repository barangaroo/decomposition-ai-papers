"""Clean-room independent verification of ALL results and certificates in ranks/results/.

Zero shared code with rank-solver or rank5-classifier; zero floats.
Independently checks:
1. All certificates (iso_set, bool_A/B, bin_A/B) in rank{3,4,5}_all_certificates.json
   via exact_verifier.py, AND cross-checks every (iso, r_bool, r_bin) against our own
   sealed cleanroom_d5_full_audit.json (exact bijection on all 213 maximals).
2. Exact global minima min i = 3 and min R_bool = 3 over ALL 7 (d=3), 43 (d=4), 661 (d=5)
   nonsingular bases using independent pure-combinatorial solvers (zero SAT!).
3. Complete classification of ALL basic real-rank-5 matrices (any size) with R_bin=9 or R_bool=9:
   exhaustively checks all row/col deletions of [M_10 | 1] + all 54 9x9_no2sum -> exact 4 classes!
4. Complete classification of ALL 8x8 rank-5 matrices with R_bin=8:
   independently solves ALL 689 classes in rank5_8x8_no2sum.json -> exact 29 classes
   (exact 1-to-1 bijection with rank5_all_8x8_rbin8.json + verifies every certificate),
   and confirms exact 3 classes with R_bin=R_bool=i=8.
5. Exact verification of the new infinite non-tournament family N_{2m+2} for m=3..10 (n=8..22),
   including isomorphism of N_8 to our cleanroom 3rd 8x8 class.
"""

import itertools
import json
import os
import sys
import time
from collections import Counter

VERIFY_DIR = os.path.dirname(os.path.abspath(__file__))
CAMPAIGN_DIR = os.path.dirname(VERIFY_DIR)
RANK5_RES = os.path.join(CAMPAIGN_DIR, "rank5", "results")
RANKS_RES = os.path.join(CAMPAIGN_DIR, "ranks", "results")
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
    verify_binary_decomposition,
    verify_boolean_decomposition,
    verify_isolation_set,
    verify_isomorphism,
)
from exact_solvers import (
    solve_binary_rank,
    solve_binary_rank_bb,
    solve_binary_rank_sat,
    solve_boolean_rank,
    solve_boolean_rank_setcover,
    solve_isolation,
    solve_isolation_maxclique,
)


def parse_rows(rows):
    return [[int(ch) for ch in s] for s in rows]


def verify_all_maximal_certificates():
    print("=== 1. VERIFYING rank{3,4,5}_all_certificates.json ===")
    for d in (3, 4, 5):
        data = json.load(open(os.path.join(RANKS_RES, f"rank{d}_all_certificates.json")))
        res = data["results"]
        triples = Counter()
        r_map = {}
        for entry in res:
            M = parse_rows(entry["rows"])
            assert len(M) == entry["s"] and len(M[0]) == entry["t"]
            assert_basic(M)
            rk = exact_real_rank(M, certify=True)
            assert rk == d == entry["r_real"]
            assert has_2sum(M) == entry["has_2sum"]

            # Verify EVERY certificate in entry using exact_verifier!
            iso_len = verify_isolation_set(M, [tuple(p) for p in entry["iso_set"]])
            assert iso_len == entry["iso"], f"d={d} id={entry['id']} iso cert len mismatch"
            bool_rk = verify_boolean_decomposition(M, entry["bool_A"], entry["bool_B"])
            assert bool_rk == entry["r_bool"], f"d={d} id={entry['id']} bool cert rank mismatch"
            bin_rk = verify_binary_decomposition(M, entry["bin_A"], entry["bin_B"])
            assert bin_rk == entry["r_bin"], f"d={d} id={entry['id']} bin cert rank mismatch"

            # Verify optimality independently on d=3,4 (and via sealed cleanroom + fresh re-check on d=5)
            c = canonical_form(M, allow_transpose=True)
            assert c not in r_map
            r_map[c] = (entry["iso"], entry["r_bool"], entry["r_bin"], entry["id"])
            triples[(entry["iso"], entry["r_bool"], entry["r_bin"])] += 1

        if d == 5:
            # Cross-compare EVERY ONE of the 213 triples against our independent cleanroom d=5 catalog,
            # computing EXACT max-isolation, R_bool, and R_bin fresh with ZERO reliance on saved flags!
            cr = json.load(open(os.path.join(VERIFY_RES, "cleanroom_d5_maximal.json")))
            assert len(r_map) == len(cr["maximal_matrices"]) == 213
            rbin9_maximals = []
            for ce in cr["maximal_matrices"]:
                M_cr = ce["matrix"]
                c = canonical_form(M_cr, allow_transpose=True)
                assert c in r_map, f"Cleanroom id={ce['id']} missing from ranks catalog!"
                r_iso, r_bool, r_bin, r_id = r_map[c]
                # Independent live exact max-isolation (do NOT trust saved ce["i"] for upper bound!)
                py_iso, py_iso_w = solve_isolation_maxclique(M_cr)
                assert verify_isolation_set(M_cr, py_iso_w) == py_iso
                assert py_iso == r_iso == ce["i"], (
                    f"iso mismatch at cleanroom id={ce['id']}/ranks id={r_id}: "
                    f"live_py={py_iso}, ranks={r_iso}, saved_cr={ce['i']}"
                )
                # Independent optimality check via pure combinatorial SetCover for R_bool!
                py_bool, _ = solve_boolean_rank_setcover(M_cr, iso_lb=py_iso)
                assert py_bool == r_bool, f"R_bool mismatch at ranks id={r_id}: ranks={r_bool} vs py_setcover={py_bool}"
                # Independent optimality check for R_bin (if r_bin > r_bool, double check with Kissat+Cadical;
                # if r_bin == r_bool, then r_bin >= r_bool already proves optimality!)
                if r_bin > r_bool:
                    py_bin, _, _ = solve_binary_rank(M_cr, dual_check=True, use_bb_max_ones=40)
                    assert py_bin == r_bin
                if r_bin >= 9 or r_bool >= 9:
                    rbin9_maximals.append((ce["id"], r_id, M_cr))
            assert len(rbin9_maximals) == 1, f"Expected unique R_bin>=9 maximal, got {len(rbin9_maximals)}"
            unique_rbin9_info = rbin9_maximals[0]
        else:
            for c, (r_iso, r_bool, r_bin, r_id) in r_map.items():
                M = [list(row) for row in c]
                py_i, _ = solve_isolation_maxclique(M)
                py_b, _ = solve_boolean_rank_setcover(M)
                py_p, _, _ = solve_binary_rank(M, dual_check=True, use_bb_max_ones=40)
                assert (py_i, py_b, py_p) == (r_iso, r_bool, r_bin)

        print(f"  [PASS] d={d}: all {len(res)} certificates & live exact optima verified! triples={dict(sorted(triples.items()))}")
    return unique_rbin9_info


def verify_basis_minima():
    print("\n=== 2. VERIFYING BASIS MINIMA (d=3:7, d=4:43, d=5:661) VIA PURE COMBINATORIAL SOLVERS ===")
    aux = json.load(open(os.path.join(RANKS_RES, "rank5_auxiliary_results.json")))["basis_minima"]
    for d in (3, 4, 5):
        bases = json.load(open(os.path.join(RANK5_RES, f"rank{d}_basis_classes.json")))["classes"]
        triples = Counter()
        for entry in bases:
            M = parse_rows(entry["rows"])
            ik, _ = solve_isolation_maxclique(M)
            rbool, _ = solve_boolean_rank_setcover(M, iso_lb=ik)
            # Every d x d nonsingular matrix has R_bin == d (since d = R_real <= R_bin <= d)
            triples[f"({ik},{rbool},{d})"] += 1
        claimed = aux[f"d={d}"]["triple_distribution"]
        assert dict(triples) == claimed, f"d={d} basis triple dist mismatch: {dict(triples)} vs {claimed}"
        print(f"  [PASS] d={d} ({len(bases)} bases): exact triple_dist={dict(sorted(triples.items()))}")


def verify_all_rbin9_classes(unique_rbin9_info):
    print("\n=== 3. VERIFYING COMPLETE CLASSIFICATION OF ALL BASIC RANK-5 MATRICES WITH R_bin=9 OR R_bool=9 ===")
    cr_id, cert_id, M_rbin9_cr = unique_rbin9_info
    # Construct [M_10 | 1] (10x11) and EXPLICITLY verify canonical & witness isomorphism to the unique
    # R_bin>=9 maximal from the exhaustive 213-class classification (cleanroom id=199 / cert id=198)!
    pairs = [(a, b) for a in range(5) for b in range(a + 1, 5)]
    M10 = [[1 if i in (a, b) else 0 for i in range(5)] + [0 if i in (a, b) else 1 for i in range(5)] for a, b in pairs]
    M10_plus1 = [row + [1] for row in M10]
    assert canonical_form(M10_plus1, allow_transpose=True) == canonical_form(M_rbin9_cr, allow_transpose=True), (
        f"M10_plus1 canonical form does not match unique R_bin=9 maximal (cleanroom id={cr_id}, cert id={cert_id})!"
    )
    iso_w = find_isomorphism(M10_plus1, M_rbin9_cr, allow_transpose=True)
    assert iso_w is not None, "Failed to find explicit isomorphism between M10_plus1 and unique R_bin=9 maximal!"
    verify_isomorphism(M10_plus1, M_rbin9_cr, iso_w)
    print(f"  [PASS] Verified canonical_form([M_10|1]) == canonical_form(unique R_bin=9 maximal: cleanroom id={cr_id}, cert id={cert_id}) + explicit witness!")

    # Step A: Check ALL 10 deletions of 1 row (9x11) -> MUST all have R_bin <= 8!
    for drop_r in range(10):
        sub = [M10_plus1[i] for i in range(10) if i != drop_r]
        rbin, U, V = solve_binary_rank_sat(sub, solver_name="kissat404")
        assert rbin <= 8, f"9x11 submatrix drop_r={drop_r} has R_bin={rbin}!"

    # Step B: Check ALL 1 + 11 + 55 = 67 col subsets of size >= 9 with all 10 rows!
    found_rbin9 = {}
    found_rbool9 = {}
    for kcols in (9, 10, 11):
        for cols in itertools.combinations(range(11), kcols):
            sub = [[M10_plus1[i][c] for c in cols] for i in range(10)]
            assert_basic(sub)
            assert exact_real_rank(sub, certify=True) == 5
            cm = canonical_form(sub, allow_transpose=True)
            if cm in found_rbin9:
                continue
            ik, _ = solve_isolation_maxclique(sub)
            rbool, _ = solve_boolean_rank_setcover(sub, iso_lb=ik)
            if rbool == 9:
                # Since R_bool <= R_bin <= min(10, kcols) and we already know R_bin(M10_plus1) == 9, R_bin == 9!
                rbin, U, V = solve_binary_rank_sat(sub, solver_name="kissat404", lb_hint=9)
                assert rbin == 9
                found_rbin9[cm] = (10, kcols, ik, rbool, rbin, has_2sum(sub))
                found_rbool9[cm] = (10, kcols, ik, rbool, rbin, has_2sum(sub))
            else:
                rbin, U, V = solve_binary_rank_sat(sub, solver_name="kissat404", lb_hint=rbool)
                if rbin == 9:
                    found_rbin9[cm] = (10, kcols, ik, rbool, rbin, has_2sum(sub))

    assert len(found_rbin9) == 4 and set(found_rbin9.keys()) == set(found_rbool9.keys())

    # Compare 1-to-1 with ranks/results/rank5_extremal_analysis.json + verify certificates!
    ex = json.load(open(os.path.join(RANKS_RES, "rank5_extremal_analysis.json")))
    claimed4 = ex["all_basic_rank5_classes_with_Rbin_eq_9"]
    assert len(claimed4) == 4
    claimed_canons = set()
    for e in claimed4:
        M = parse_rows(e["rows"])
        assert_basic(M)
        assert exact_real_rank(M, certify=True) == 5
        assert verify_isolation_set(M, [tuple(p) for p in e["iso_set"]]) == 7
        assert verify_boolean_decomposition(M, e["bool_A"], e["bool_B"]) == 9
        assert verify_binary_decomposition(M, e["bin_A"], e["bin_B"]) == 9
        claimed_canons.add(canonical_form(M, allow_transpose=True))
    assert claimed_canons == set(found_rbin9.keys())

    # Step C: Also verify ALL 54 classes in rank5_9x9_no2sum.json have R_bin <= 8!
    n9 = json.load(open(os.path.join(RANK5_RES, "rank5_9x9_no2sum.json")))["matrices"]
    assert len(n9) == 54
    for e in n9:
        M = parse_rows(e["rows"])
        rbin, U, V = solve_binary_rank_sat(M, solver_name="kissat404")
        assert rbin <= 8, f"9x9_no2sum id={e['id']} has R_bin={rbin}!"

    print(f"  [PASS] EXACTLY 4 basic rank-5 classes (any size) have R_bin=9 <=> R_bool=9 (all i=7):")
    for v in sorted(found_rbin9.values()):
        print(f"    shape={v[0]}x{v[1]}, i={v[2]}, R_bool={v[3]}, R_bin={v[4]}, has_2sum={v[5]}")
    print("  [PASS] All 10 9x11 submatrices of [M_10|1] and all 54 9x9_no2sum classes verified R_bin <= 8!")


def verify_all_8x8_rbin8():
    print("\n=== 4. VERIFYING ALL 689 8x8_no2sum -> EXACT 29 CLASSES WITH R_bin=8 (3 WITH i=8) ===")
    t0 = time.time()
    n8 = json.load(open(os.path.join(RANK5_RES, "rank5_8x8_no2sum.json")))["matrices"]
    assert len(n8) == 689
    rbin8_canons = {}
    all_triples = Counter()
    rbin8_triples = Counter()
    for e in n8:
        M = parse_rows(e["rows"])
        ik, iw = solve_isolation_maxclique(M)
        if ik == 8:
            rbool, rbin = 8, 8
        else:
            rbool, _ = solve_boolean_rank_setcover(M, iso_lb=ik)
            if rbool == 8:
                rbin = 8
            else:
                rbin, _, _ = solve_binary_rank_sat(M, solver_name="kissat404", iso_witness=iw, lb_hint=rbool)
        all_triples[(ik, rbool, rbin)] += 1
        if rbin == 8:
            # Dual-check R_bin==8 with Cadical195 AND pure combinatorial B&B on every single one of the 29!
            if rbool < 8:
                rb2, _, _ = solve_binary_rank_sat(M, solver_name="cadical195", iso_witness=iw, lb_hint=rbool)
                assert rb2 == 8
                rb3, _ = solve_binary_rank_bb(M, lb_hint=rbool)
                assert rb3 == 8
            cm = canonical_form(M, allow_transpose=True)
            rbin8_canons[cm] = (ik, rbool, rbin, e["id"])
            rbin8_triples[(ik, rbool, rbin)] += 1

    assert len(rbin8_canons) == 29, f"Expected 29 classes with R_bin=8, got {len(rbin8_canons)}"
    expected_r8_triples = {(8, 8, 8): 3, (7, 8, 8): 13, (7, 7, 8): 5, (6, 8, 8): 6, (6, 7, 8): 2}
    assert dict(rbin8_triples) == expected_r8_triples, f"Triple mismatch: {dict(rbin8_triples)}"

    # Cross-compare 1-to-1 with ranks/results/rank5_all_8x8_rbin8.json + verify ALL 29 certificates!
    r8_file = json.load(open(os.path.join(RANKS_RES, "rank5_all_8x8_rbin8.json")))["rbin_full_classes"]
    assert len(r8_file) == 29
    file_canons = set()
    for e in r8_file:
        M = parse_rows(e["rows"])
        assert_basic(M)
        assert exact_real_rank(M, certify=True) == 5
        assert verify_isolation_set(M, [tuple(p) for p in e["iso_set"]]) == e["iso"]
        assert verify_boolean_decomposition(M, e["bool_A"], e["bool_B"]) == e["r_bool"]
        assert verify_binary_decomposition(M, e["bin_A"], e["bin_B"]) == e["r_bin"] == 8
        cm = canonical_form(M, allow_transpose=True)
        assert cm in rbin8_canons
        assert (e["iso"], e["r_bool"], e["r_bin"]) == rbin8_canons[cm][:3]
        file_canons.add(cm)
    assert file_canons == set(rbin8_canons.keys())
    print(f"  [PASS] Solved all 689 8x8_no2sum in {time.time() - t0:.2f}s -> EXACT 29 classes with R_bin=8!")
    print(f"  [PASS] Exact 1-to-1 bijection + all 29 certificates verified! R_bin=8 triples={dict(sorted(rbin8_triples.items()))}")


def build_N_2m_plus_2(m):
    """Construct N_{2m+2} = [[C_{2m}, v, 0], [u^T, 0, 1], [0, 1, 1]] (board #12)."""
    C = circulant_C2k(m)
    n0 = 2 * m
    u = [C[0][j] - C[1][j] + C[2][j] for j in range(n0)]
    v = [C[i][1] - C[i][0] + C[i][m + 2] for i in range(n0)]
    assert all(x in (0, 1) for x in u)
    assert all(x in (0, 1) for x in v)
    M = []
    for i in range(n0):
        M.append(list(C[i]) + [v[i], 0])
    M.append(u + [0, 1])
    M.append([0] * n0 + [1, 1])
    return M


def verify_bordering_family():
    print("\n=== 5. VERIFYING NEW INFINITE NON-TOURNAMENT FAMILY N_{2m+2} (m=3..10, n=8..22) ===")
    cr_d5 = json.load(open(os.path.join(VERIFY_RES, "cleanroom_d5_full_audit.json")))
    class1_8x8 = cr_d5["iso8_8x8_matrices"][0]  # The 27-ones non-tournament 8x8 class!

    for m in range(3, 11):
        n = 2 * m + 2
        M = build_N_2m_plus_2(m)
        assert_basic(M)
        assert not has_2sum(M)
        rk = exact_real_rank(M, certify=True)
        assert rk == m + 2, f"m={m}: R_real={rk} != {m+2}"
        # Explicit size-(2m+2) isolation set: first 2m diagonal entries + (2m, 2m+1) + (2m+1, 2m)
        iso = [(i, i) for i in range(2 * m)] + [(2 * m, 2 * m + 1), (2 * m + 1, 2 * m)]
        assert verify_isolation_set(M, iso) == n
        ones = sum(sum(r) for r in M)
        assert ones == 2 * m * m + 2 * m + 3
        rdegs = sorted(sum(r) for r in M)
        cdegs = sorted(sum(M[i][j] for i in range(n)) for j in range(n))
        assert rdegs[0] == 2 and cdegs[0] == 2  # Non-regular => non-isomorphic to every M(T)!
        if m == 3:
            w = find_isomorphism(M, class1_8x8, allow_transpose=True)
            assert w is not None, "N_8 not isomorphic to cleanroom 3rd 8x8 class!"
            verify_isomorphism(M, class1_8x8, w)
        print(f"  m={m:2d} (n={n:2d}): R_real={rk}, i=R_bool=R_bin={n}, ones={ones} (< {2*(m+1)**2}), min_deg=2 -> NON-TOURNAMENT [PASS]")


def int_isqrt(n):
    """Exact pure-integer floor(sqrt(n)) with zero float/math imports."""
    assert isinstance(n, int) and n >= 0
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            assert x * x <= n < (x + 1) * (x + 1)
            return x
        x = y


def verify_min_iso_and_min_rbool():
    print("\n=== 6. VERIFYING PROPOSITION 14 (J_d - I_d, O_{k,d}, d=1..15) & MASTER TABLE BOUNDS ===")
    # Part A: J_d - I_d has exact det = (-1)^(d-1)*(d-1), exact R_real = d, and exact i = 3 for all d >= 3
    for d in range(3, 16):
        Jd_minus_Id = [[0 if i == j else 1 for j in range(d)] for i in range(d)]
        assert_basic(Jd_minus_Id)
        det = exact_det_bareiss(Jd_minus_Id)
        expected_det = (d - 1) if ((d - 1) % 2 == 0) else -(d - 1)
        assert det == expected_det, f"det(J_{d}-I_{d})={det} != {expected_det}"
        assert exact_real_rank(Jd_minus_Id, certify=True) == d
        ik, iw = solve_isolation_maxclique(Jd_minus_Id)
        assert verify_isolation_set(Jd_minus_Id, iw) == ik == 3, f"J_{d}-I_{d} has i={ik} != 3"
    print("  [PASS] J_d - I_d (d=3..15): exact det=(-1)^(d-1)(d-1), exact R_real=d, live exact i=3!")

    # Part B: Leading d x d principal submatrix O_{k, d} of OR-matrix O_k (k = ceil(log2(d + 1)))
    # has exact |det(O_{k,d})| = 1 (via down-set factorization), exact R_real = d, and exact R_bool = k!
    for d in range(1, 16):
        k = d.bit_length()  # exact ceil(log2(d + 1)) for all d >= 1: 2^(k-1) <= d <= 2^k - 1
        assert (1 << (k - 1)) <= d <= (1 << k) - 1
        U_kd = [[(s >> b) & 1 for b in range(k)] for s in range(1, d + 1)]
        V_kd = [[U_kd[t][b] for t in range(d)] for b in range(k)]
        Okd = [[1 if (s & t) != 0 else 0 for t in range(1, d + 1)] for s in range(1, d + 1)]
        assert_basic(Okd)
        det = exact_det_bareiss(Okd)
        assert abs(det) == 1, f"|det(O_{k},{d})|={abs(det)} != 1"
        assert exact_real_rank(Okd, certify=True) == d
        assert verify_boolean_decomposition(Okd, U_kd, V_kd) == k
        # Confirm exact optimality R_bool == k on small d <= 7 via live combinatorial SetCover too!
        if d <= 7:
            py_rb, _ = solve_boolean_rank_setcover(Okd)
            assert py_rb == k
    print("  [PASS] Leading d x d OR-matrices O_{k,d} (d=1..15): exact |det|=1, exact R_real=d, verified R_bool=ceil(log2(d+1))!")

    # Part C: Verify Master Table Kupavskii-Tsarev upper bounds k_max(d) <= isqrt(d * 2^d + 2d) - 1 (d=7..12)
    expected_kt_ub = {7: 29, 8: 44, 9: 67, 10: 100, 11: 149, 12: 220}
    for d, ub in expected_kt_ub.items():
        kd = d * (1 << d) + 2 * d
        got = int_isqrt(kd) - 1
        assert got == ub, f"d={d}: isqrt({kd})-1 = {got} != {ub}"
        assert (ub + 1) * (ub + 1) <= kd < (ub + 2) * (ub + 2)
    # Also confirm k_max(2) = 2: (3+1)^2 = 16 > 12 = 2*2^2 + 2*2
    assert (2 + 1) * (2 + 1) <= 2 * (1 << 2) + 4 < (3 + 1) * (3 + 1)
    print(f"  [PASS] Master Table Kupavskii-Tsarev bounds verified exact: {expected_kt_ub} and k_max(2)=2!")


if __name__ == "__main__":
    t_all = time.time()
    unique_rbin9_info = verify_all_maximal_certificates()
    verify_basis_minima()
    verify_all_rbin9_classes(unique_rbin9_info)
    verify_all_8x8_rbin8()
    verify_bordering_family()
    verify_min_iso_and_min_rbool()
    print(f"\nALL rank-solver CERTIFICATES & CLAIMS INDEPENDENTLY VERIFIED in {time.time() - t_all:.2f}s!")
