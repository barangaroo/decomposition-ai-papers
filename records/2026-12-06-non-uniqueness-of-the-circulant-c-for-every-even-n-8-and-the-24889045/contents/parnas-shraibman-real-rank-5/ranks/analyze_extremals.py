"""Deep exact analysis of all extremal real-rank-5 matrices:
1. All 3 equivalence classes of 8x8 matrices with R_real=5, R_bin=R_bool=i=8
   (comparing against C_8 and the skew-Hadamard tournament matrix M(T*_4)).
2. Complete classification of ALL basic rank-5 matrices with R_bin=9 and/or R_bool=9
   (via all submatrices of the unique maximal 10x11 class with R_bin=9).
3. Complete classification of ALL 8x8 rank-5 matrices with R_bin=8 (including i < 8).
4. Complete analysis of all 6 gap maximal classes (R_bool > i) and all 8 i=8 maximal classes.
5. Exporting exact DIMACS CNF + DRAT UNSAT proofs for all extremal optimality bounds.
"""

from __future__ import annotations

import itertools
import json
from collections import Counter
from pathlib import Path
from typing import Dict, List, Tuple

from rank_solver import (
    are_equivalent,
    build_bin_cnf,
    build_bool_cnf,
    canonical_form,
    check_bin_rank_le,
    check_bool_rank_le,
    circulant_C,
    has_2sum_property,
    is_basic,
    real_rank_exact,
    solve_all_invariants,
    solve_iso_exact,
    transpose,
)


def parse_rows(row_strs: List[str]) -> List[List[int]]:
    return [[int(ch) for ch in s] for s in row_strs]


def rows_to_str(M: List[List[int]]) -> List[str]:
    return ["".join(str(x) for x in r) for r in M]


def tournament_M(T: List[List[int]]) -> List[List[int]]:
    """Build 2k x 2k matrix M(T) = [[I_k + T, T^T], [T^T, I_k + T]]."""
    k = len(T)
    A = [[(1 if i == j else 0) + T[i][j] for j in range(k)] for i in range(k)]
    B = [[T[j][i] for j in range(k)] for i in range(k)]
    M = []
    for i in range(k):
        M.append(A[i] + B[i])
    for i in range(k):
        M.append(B[i] + A[i])
    return M


def parnas_M10() -> List[List[int]]:
    """Parnas (2026) 10x10 matrix M_10: rows = 2-subsets of [5], cols = +1..+5, -1..-5."""
    subsets = list(itertools.combinations(range(5), 2))
    M = []
    for S in subsets:
        row = [1 if i in S else 0 for i in range(5)] + [0 if i in S else 1 for i in range(5)]
        M.append(row)
    return M


def write_dimacs(path: Path, num_vars: int, clauses: List[List[int]]) -> None:
    with open(path, "w") as f:
        f.write(f"p cnf {num_vars} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(str(lit) for lit in cl) + " 0\n")


def matrix_invariants_profile(M: List[List[int]]) -> Dict:
    """Compute human-readable structural invariants (degrees, pairwise inner products, symmetry)."""
    n, m = len(M), len(M[0])
    r_degs = sorted(sum(r) for r in M)
    c_degs = sorted(sum(M[i][j] for i in range(n)) for j in range(m))
    # Pairwise row inner products and sum-to-all-ones pairs
    r_ips = Counter()
    comp_rows = 0
    for i in range(n):
        for j in range(i + 1, n):
            ip = sum(M[i][c] * M[j][c] for c in range(m))
            r_ips[ip] += 1
            if all(M[i][c] + M[j][c] == 1 for c in range(m)):
                comp_rows += 1
    c_ips = Counter()
    comp_cols = 0
    for i in range(m):
        for j in range(i + 1, m):
            ip = sum(M[r][i] * M[r][j] for r in range(n))
            c_ips[ip] += 1
            if all(M[r][i] + M[r][j] == 1 for r in range(n)):
                comp_cols += 1
    # Check if M is self-transpose (M ~ M^T)
    self_t = are_equivalent(M, transpose(M))
    # Check if M is symmetric up to row/col perm? (we can check if rows & cols have same degree/ip profiles)
    return {
        "ones": sum(r_degs),
        "row_degrees": r_degs,
        "col_degrees": c_degs,
        "row_inner_products": dict(sorted(r_ips.items())),
        "col_inner_products": dict(sorted(c_ips.items())),
        "complementary_row_pairs": comp_rows,
        "complementary_col_pairs": comp_cols,
        "self_transpose": self_t,
    }


def main():
    base = Path(".")
    res_dir = base / "ranks" / "results"
    with open(res_dir / "rank5_summary.json") as f:
        summ = json.load(f)
    with open(res_dir / "rank5_all_certificates.json") as f:
        all_certs = json.load(f)["results"]
    cert_by_id = {r["id"]: r for r in all_certs}

    # =========================================================================
    # PART 1: Analyze ALL 3 classes of 8x8 matrices with R_real=5, R_bin=R_bool=i=8
    # =========================================================================
    print("=========================================================================")
    print("PART 1: ALL 8x8 matrices with R_real=5 and R_bin = R_bool = i = 8")
    print("=========================================================================")

    # Build ALL 4 isomorphism classes of tournaments on k=4 vertices!
    # Wait: how many tournaments on 4 vertices exist up to isomorphism? 4:
    #   T0: transitive (scores 0,1,2,3) -> C_8
    #   T1: 3-cycle beating 1 sink (scores 0,2,2,2)
    #   T2: 1 source beating 3-cycle (scores 1,1,1,3)
    #   T3: strong 4-tournament (scores 1,1,2,2) -- this is T*_4 (arc (2,4) reversed = (1,3) in 0-indexed)!
    # Let's generate ALL 2^6 = 64 labeled tournaments on 4 vertices and find ALL canonical classes of M(T)!
    tourn_classes: Dict[Tuple, List[int]] = {}
    edges = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    for mask in range(1 << 6):
        T = [[0] * 4 for _ in range(4)]
        for bit, (i, j) in enumerate(edges):
            if (mask >> bit) & 1:
                T[i][j] = 1
            else:
                T[j][i] = 1
        MT = tournament_M(T)
        cf = canonical_form(MT)
        scores = sorted(sum(r) for r in T)
        if cf not in tourn_classes:
            tourn_classes[cf] = scores
    print(f"Total distinct M(T) equivalence classes over ALL 64 tournaments on k=4 vertices: {len(tourn_classes)}")
    for idx, (cf, scores) in enumerate(tourn_classes.items()):
        print(f"  Tournament class {idx}: out-degree sequence {scores}")

    # Also build T*_4 explicitly (0-indexed: transitive i<j with (1,3) reversed to (3,1))
    T_star = [[1 if i < j else 0 for j in range(4)] for i in range(4)]
    T_star[1][3] = 0
    T_star[3][1] = 1
    M_Tstar = tournament_M(T_star)
    cf_C8 = canonical_form(circulant_C(8))
    cf_Tstar = canonical_form(M_Tstar)

    classes_8x8 = summ["C_n0_uniqueness"]["classes"]
    class_analysis = []
    for cl in classes_8x8:
        M = parse_rows(cl["rows"])
        cf = canonical_form(M)
        inv = solve_all_invariants(M)
        prof = matrix_invariants_profile(M)
        # Reorder M so its 8-element isolation set is on the main diagonal!
        iso = inv["iso_set"]
        M_diag = [[M[iso[i][0]][iso[j][1]] for j in range(8)] for i in range(8)]
        label = "UNKNOWN (NON-TOURNAMENT!)"
        if cf == cf_C8:
            label = "C_8 = M(T_transitive)"
        elif cf == cf_Tstar:
            label = "M(T*_4) [skew-Hadamard tournament]"
        elif cf in tourn_classes:
            label = f"M(T) with scores {tourn_classes[cf]}"

        print(f"\n--- 8x8 Class {cl['class_idx']}: {label} ---")
        print(f"  R_real={inv['r_real']}, i={inv['iso']}, R_bool={inv['r_bool']}, R_bin={inv['r_bin']}, has_2sum={has_2sum_property(M)}")
        print(f"  Maximal parents ({len(cl['parent_ids'])}): {cl['parent_ids']}")
        print(f"  Profile: {prof}")
        print("  Representative with isolation set on main diagonal:")
        for row in M_diag:
            print("    " + " ".join(str(x) for x in row))
        class_analysis.append({
            "class_idx": cl["class_idx"],
            "label": label,
            "is_tournament_M_T": cf in tourn_classes,
            "parent_ids": cl["parent_ids"],
            "occurrences": cl["occurrences"],
            "profile": prof,
            "rows_diag_iso": rows_to_str(M_diag),
            "rows_orig": cl["rows"],
        })

    # =========================================================================
    # PART 2: Complete classification of ALL basic rank-5 matrices with R_bin=9 or R_bool=9
    # =========================================================================
    print("\n=========================================================================")
    print("PART 2: Complete classification of ALL rank-5 matrices with R_bin=9 / R_bool=9")
    print("=========================================================================")
    ext9_ids = summ["extremal_bin_ids"]
    print(f"Maximal basic rank-5 classes with R_bin=9: {ext9_ids} (count={len(ext9_ids)})")
    assert ext9_ids == summ["extremal_bool_ids"], "Extremal R_bin and R_bool maximal IDs differ!"
    assert len(ext9_ids) == 1
    m9_cert = cert_by_id[ext9_ids[0]]
    M9_max = parse_rows(m9_cert["rows"])
    print(f"Unique maximal R_bin=9 class: id={m9_cert['id']}, size={m9_cert['s']}x{m9_cert['t']}, "
          f"i={m9_cert['iso']}, R_bool={m9_cert['r_bool']}, R_bin={m9_cert['r_bin']}")
    print("Matrix M9_max (10x11):")
    for row in M9_max:
        print("  " + " ".join(str(x) for x in row))

    M10 = parnas_M10()
    cf_M10 = canonical_form(M10)
    inv_M10 = solve_all_invariants(M10)
    print(f"\nParnas M_10 check: {len(M10)}x{len(M10[0])}, R_real={inv_M10['r_real']}, "
          f"i={inv_M10['iso']}, R_bool={inv_M10['r_bool']}, R_bin={inv_M10['r_bin']}")

    # Enumerate ALL submatrices of M9_max (size 10x11) with s >= 9 and t >= 9!
    # Wait: any submatrix with min(s, t) <= 8 has R_bin <= 8 trivially!
    # So EVERY basic matrix with R_real=5 and R_bin=9 (or R_bool=9) MUST be a basic submatrix
    # of M9_max of size 9x9, 9x10, 9x11, 10x9, 10x10, or 10x11!!
    n9, m9 = len(M9_max), len(M9_max[0])
    sub_classes_rbin9: Dict[Tuple, Dict] = {}
    sub_classes_rbool9: Dict[Tuple, Dict] = {}
    all_subs_checked = 0
    for s in range(9, n9 + 1):
        for t in range(9, m9 + 1):
            for rs in itertools.combinations(range(n9), s):
                for cs in itertools.combinations(range(m9), t):
                    all_subs_checked += 1
                    sub = [[M9_max[r][c] for c in cs] for r in rs]
                    if not is_basic(sub):
                        continue
                    rk = real_rank_exact(sub)
                    if rk != 5:
                        continue
                    cf = canonical_form(sub)
                    if cf in sub_classes_rbin9:
                        sub_classes_rbin9[cf]["occurrences"] += 1
                        continue
                    # Solve exact invariants!
                    inv = solve_all_invariants(sub, known_real_rank=5)
                    if inv["r_bin"] == 9:
                        # Cross-check UNSAT with kissat404!
                        sat_k, _, _ = check_bin_rank_le(
                            sub, 8, iso_set=inv["iso_set"], solver_name="kissat404", mode="pairwise"
                        )
                        assert not sat_k
                        if inv["r_bool"] == 9:
                            sat_kb, _, _ = check_bool_rank_le(
                                sub, 8, iso_set=inv["iso_set"], solver_name="kissat404"
                            )
                            assert not sat_kb
                        info = {
                            "s": s, "t": t,
                            "rows": rows_to_str(sub),
                            "r_real": 5,
                            "iso": inv["iso"],
                            "r_bool": inv["r_bool"],
                            "r_bin": inv["r_bin"],
                            "has_2sum": has_2sum_property(sub),
                            "is_parnas_M10": (cf == cf_M10),
                            "occurrences": 1,
                            "profile": matrix_invariants_profile(sub),
                            "bin_A": inv["bin_factor"][0],
                            "bin_B": inv["bin_factor"][1],
                            "bool_A": inv["bool_factor"][0],
                            "bool_B": inv["bool_factor"][1],
                            "iso_set": inv["iso_set"],
                        }
                        sub_classes_rbin9[cf] = info
                        if inv["r_bool"] == 9:
                            sub_classes_rbool9[cf] = info

    print(f"\nChecked ALL {all_subs_checked} submatrices of M9_max with s,t >= 9:")
    print(f"  TOTAL distinct basic real-rank-5 equivalence classes with R_bin = 9:  {len(sub_classes_rbin9)}")
    print(f"  TOTAL distinct basic real-rank-5 equivalence classes with R_bool = 9: {len(sub_classes_rbool9)}")
    rbin9_list = sorted(sub_classes_rbin9.values(), key=lambda x: (x["s"], x["t"], x["rows"]))
    for idx, info in enumerate(rbin9_list):
        tag = " == PARNAS M_10!" if info["is_parnas_M10"] else ""
        print(f"  Class {idx}: {info['s']}x{info['t']}  i={info['iso']}  R_bool={info['r_bool']}  R_bin={info['r_bin']}  "
              f"2sum={info['has_2sum']}  ones={info['profile']['ones']}  occ={info['occurrences']}{tag}")

    # =========================================================================
    # PART 3: Export exact DIMACS CNF + DRAT UNSAT proofs for ALL 6 gap maximal classes + R_bin=9 classes
    # =========================================================================
    print("\n=========================================================================")
    print("PART 3: Exporting exact DIMACS CNF + DRAT UNSAT proofs for extremal & gap classes")
    print("=========================================================================")
    proofs_dir = res_dir / "drat_proofs"
    proofs_dir.mkdir(parents=True, exist_ok=True)
    proof_manifest = []

    # Export for all 6 maximal gap classes (R_bool > i)
    for mid in summ["gap_bool_gt_iso_ids"]:
        rc = cert_by_id[mid]
        M = parse_rows(rc["rows"])
        k_fail = rc["r_bool"] - 1
        clauses, nvars, _, _ = build_bool_cnf(M, k_fail, iso_set=rc["iso_set"])
        sat_c, _, proof = check_bool_rank_le(
            M, k_fail, iso_set=rc["iso_set"], solver_name="cadical195", with_proof=True
        )
        assert not sat_c and proof is not None
        sat_k, _, _ = check_bool_rank_le(M, k_fail, iso_set=rc["iso_set"], solver_name="kissat404")
        assert not sat_k
        cnf_path = proofs_dir / f"max_id{mid}_bool_le_{k_fail}.cnf"
        drat_path = proofs_dir / f"max_id{mid}_bool_le_{k_fail}.drat"
        write_dimacs(cnf_path, nvars, clauses)
        with open(drat_path, "w") as f:
            for line in proof:
                f.write(line + "\n")
        proof_manifest.append({
            "matrix_id": mid, "size": f"{rc['s']}x{rc['t']}",
            "claim": f"R_bool(M) > {k_fail} (hence R_bin(M) >= R_bool(M) >= {k_fail+1})",
            "nvars": nvars, "nclauses": len(clauses), "drat_lines": len(proof),
            "cnf": cnf_path.name, "drat": drat_path.name,
            "dual_solver_confirmed": "kissat404",
        })
        print(f"  Exported max id={mid} ({rc['s']}x{rc['t']}, i={rc['iso']}, R_bool={rc['r_bool']}, R_bin={rc['r_bin']}): "
              f"CNF({nvars}v, {len(clauses)}c) + DRAT({len(proof)} lines)")

    # Also export for every R_bin=9 submatrix class (e.g., M_10 and any 9x9/9x10!)
    for idx, info in enumerate(rbin9_list):
        M = parse_rows(info["rows"])
        if info["r_bool"] == 9:
            clauses, nvars, _, _ = build_bool_cnf(M, 8, iso_set=info["iso_set"])
            sat_c, _, proof = check_bool_rank_le(M, 8, iso_set=info["iso_set"], solver_name="cadical195", with_proof=True)
            assert not sat_c and proof is not None
            cnf_path = proofs_dir / f"rbin9_class{idx}_{info['s']}x{info['t']}_bool_le_8.cnf"
            drat_path = proofs_dir / f"rbin9_class{idx}_{info['s']}x{info['t']}_bool_le_8.drat"
        else:
            clauses, nvars, _, _ = build_bin_cnf(M, 8, iso_set=info["iso_set"], mode="dts")
            sat_c, _, proof = check_bin_rank_le(M, 8, iso_set=info["iso_set"], solver_name="cadical195", mode="dts", with_proof=True)
            assert not sat_c and proof is not None
            cnf_path = proofs_dir / f"rbin9_class{idx}_{info['s']}x{info['t']}_bin_le_8.cnf"
            drat_path = proofs_dir / f"rbin9_class{idx}_{info['s']}x{info['t']}_bin_le_8.drat"
        write_dimacs(cnf_path, nvars, clauses)
        with open(drat_path, "w") as f:
            for line in proof:
                f.write(line + "\n")
        print(f"  Exported rbin9 class {idx} ({info['s']}x{info['t']}): CNF({nvars}v, {len(clauses)}c) + DRAT({len(proof)} lines)")

    # =========================================================================
    # PART 4: Inspect ALL 8 maximal classes with i=8 and ALL 5 maximal classes with (7,8,8)
    # =========================================================================
    print("\n=========================================================================")
    print("PART 4: Summary of ALL 14 maximal classes with R_bin >= 8")
    print("=========================================================================")
    ext8plus = [r for r in all_certs if r["r_bin"] >= 8]
    for r in ext8plus:
        M = parse_rows(r["rows"])
        prof = matrix_invariants_profile(M)
        print(f"  id={r['id']:3d}  {r['s']:2d}x{r['t']:<2d}  i={r['iso']} R_bool={r['r_bool']} R_bin={r['r_bin']}  "
              f"2sum={str(r['has_2sum']):5s}  ones={prof['ones']:2d}  comp_r={prof['complementary_row_pairs']} comp_c={prof['complementary_col_pairs']}")

    # Save comprehensive extremal analysis JSON
    out_obj = {
        "d": 5,
        "three_8x8_classes_with_Rbin_Rbool_i_eq_8": class_analysis,
        "all_basic_rank5_classes_with_Rbin_eq_9": rbin9_list,
        "all_14_maximal_classes_with_Rbin_ge_8": [
            {
                "id": r["id"], "s": r["s"], "t": r["t"],
                "iso": r["iso"], "r_bool": r["r_bool"], "r_bin": r["r_bin"],
                "rows": r["rows"],
            }
            for r in ext8plus
        ],
        "drat_proof_manifest": proof_manifest,
    }
    with open(res_dir / "rank5_extremal_analysis.json", "w") as f:
        json.dump(out_obj, f, indent=2)
    print(f"\nSaved full extremal analysis to {res_dir / 'rank5_extremal_analysis.json'}")


if __name__ == "__main__":
    main()
