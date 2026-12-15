#!/usr/bin/env python3
"""Exact-integer Python audit of all rank5/results JSON catalogs and witness checks."""
import json
from itertools import combinations
from pathlib import Path

RES = Path("./rank5/results")


def exact_rank_bareiss(rows_str):
    s = len(rows_str)
    t = len(rows_str[0])
    A = [[1 if ch == "1" else 0 for ch in r] for r in rows_str]
    rank = 0
    prev = 1
    for col in range(t):
        if rank == s:
            break
        piv = -1
        for i in range(rank, s):
            if A[i][col] != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != rank:
            A[piv], A[rank] = A[rank], A[piv]
        cur = A[rank][col]
        for i in range(rank + 1, s):
            for j in range(col + 1, t):
                num = cur * A[i][j] - A[i][col] * A[rank][j]
                assert num % prev == 0
                A[i][j] = num // prev
            A[i][col] = 0
        prev = cur
        rank += 1
    return rank


def is_basic(rows_str):
    s = len(rows_str)
    t = len(rows_str[0])
    if any("1" not in r for r in rows_str):
        return False
    if len(set(rows_str)) != s:
        return False
    cols = ["".join(rows_str[i][j] for i in range(s)) for j in range(t)]
    if any("1" not in c for c in cols):
        return False
    if len(set(cols)) != t:
        return False
    return True


def has_2sum(rows_str):
    s = len(rows_str)
    t = len(rows_str[0])
    rints = [int(r, 2) for r in rows_str]
    rset = set(rints)
    for i in range(s):
        for j in range(i + 1, s):
            if (rints[i] & rints[j]) == 0 and (rints[i] | rints[j]) in rset:
                return True
    cols = ["".join(rows_str[i][j] for i in range(s)) for j in range(t)]
    cints = [int(c, 2) for c in cols]
    cset = set(cints)
    for i in range(t):
        for j in range(i + 1, t):
            if (cints[i] & cints[j]) == 0 and (cints[i] | cints[j]) in cset:
                return True
    return False


def mat_signature(rows_str):
    """Isomorphism invariant signature for quick lookup (row degs, col degs, Gram multiset)."""
    s = len(rows_str)
    t = len(rows_str[0])
    def orient(rs):
        rints = [int(r, 2) for r in rs]
        rdegs = tuple(sorted(bin(x).count("1") for x in rints))
        cols = [int("".join(rs[i][j] for i in range(len(rs))), 2) for j in range(len(rs[0]))]
        cdegs = tuple(sorted(bin(x).count("1") for x in cols))
        rgram = tuple(sorted(bin(rints[i] & rints[j]).count("1") for i in range(len(rints)) for j in range(i + 1, len(rints))))
        cgram = tuple(sorted(bin(cols[i] & cols[j]).count("1") for i in range(len(cols)) for j in range(i + 1, len(cols))))
        return (len(rs), len(rs[0]), rdegs, cdegs, rgram, cgram)
    tr = ["".join(rows_str[i][j] for i in range(s)) for j in range(t)]
    return min(orient(rows_str), orient(tr))


def audit_file(fname, expected_d, expect_no2sum=None):
    data = json.loads((RES / fname).read_text())
    mats = data["matrices"]
    for m in mats:
        rs = m["rows"]
        assert len(rs) == m["s"] and len(rs[0]) == m["t"]
        assert is_basic(rs), f"Not basic in {fname} id={m['id']}"
        assert exact_rank_bareiss(rs) == expected_d, f"Wrong rank in {fname} id={m['id']}"
        if expect_no2sum is not None:
            assert has_2sum(rs) == (not expect_no2sum), f"2sum mismatch in {fname} id={m['id']}"
    print(f"  [OK] {fname}: {len(mats)} matrices all verified basic, exact Q-rank={expected_d}" +
          (f", 2-sum-free={expect_no2sum}" if expect_no2sum is not None else ""))
    return data


def main():
    print("Auditing all JSON catalogs in pure Python (zero-float Bareiss)...")
    d3_max = audit_file("rank3_maximal_basic.json", 3)
    d4_max = audit_file("rank4_maximal_basic.json", 4)
    d5_max = audit_file("rank5_maximal_basic.json", 5)
    d5_8 = audit_file("rank5_8x8_no2sum.json", 5, expect_no2sum=True)
    d5_9 = audit_file("rank5_9x9_no2sum.json", 5, expect_no2sum=True)
    d5_10 = audit_file("rank5_10x10_no2sum.json", 5, expect_no2sum=True)
    d5_11 = audit_file("rank5_11x11_no2sum.json", 5, expect_no2sum=True)
    d5_m8 = audit_file("rank5_maximal_2sum_free_min8.json", 5, expect_no2sum=True)

    # Check Pareto-maximal dimensions and Kupavskii-Tsarev (s+1)(t+1) <= 170 for s,t >= 6
    dims = sorted({(m["s"], m["t"]) for m in d5_max["matrices"]})
    pareto = []
    for s, t in dims:
        if not any((s2 >= s and t2 >= t and (s2 > s or t2 > t)) for s2, t2 in dims):
            pareto.append((s, t))
    print(f"\nMaximal basic rank-5 Pareto-dominant dimensions (s <= t): {pareto}")

    max_kt = max((m["s"] + 1) * (m["t"] + 1) for m in d5_max["matrices"] if m["s"] >= 6)
    kt_hit = [(m["id"], m["s"], m["t"]) for m in d5_max["matrices"]
              if m["s"] >= 6 and (m["s"] + 1) * (m["t"] + 1) == max_kt]
    print(f"Max (s+1)(t+1) for s,t >= 6: {max_kt} (Kupavskii-Tsarev bound 5*32+10 = 170), achieved by: {kt_hit}")

    max_area = max(m["s"] * m["t"] for m in d5_max["matrices"] if m["s"] >= 6)
    area_hit = [(m["id"], m["s"], m["t"]) for m in d5_max["matrices"]
                if m["s"] >= 6 and m["s"] * m["t"] == max_area]
    print(f"Max s*t for s,t >= 6: {max_area}, achieved by: {area_hit}")

    # Check Parnas's M_10 (rows = 2-subsets of [5], cols = +1..+5, -1..-5)
    subsets = list(combinations(range(5), 2))
    M10 = []
    for S in subsets:
        row = "".join("1" if i in S else "0" for i in range(5)) + \
              "".join("1" if i not in S else "0" for i in range(5))
        M10.append(row)
    assert exact_rank_bareiss(M10) == 5 and is_basic(M10) and not has_2sum(M10)
    sig_m10 = mat_signature(M10)
    matches_m10 = [m["id"] for m in d5_10["matrices"] if mat_signature(m["rows"]) == sig_m10]
    print(f"\nParnas M_10 signature match in rank5_10x10_no2sum.json: ids={matches_m10}")

    # Check all 4 non-isomorphic tournaments on k=4 -> M(T) = [[I+T, T^T], [T^T, I+T]]
    # T_trans: i < j
    # T_star: transitive with (1, 3) reversed (0-indexed: (1,3) is (2,4) in 1-indexed)
    # T_cyc3_top: 3-cycle + sink
    # T_cyc3_bot: source + 3-cycle
    def build_MT(arcs, k=4):
        T = [[0] * k for _ in range(k)]
        for u, v in arcs:
            T[u][v] = 1
        rows = []
        for i in range(k):
            left = "".join("1" if (i == j or T[i][j]) else "0" for j in range(k))
            right = "".join("1" if T[j][i] else "0" for j in range(k))
            rows.append(left + right)
        for i in range(k):
            left = "".join("1" if T[j][i] else "0" for j in range(k))
            right = "".join("1" if (i == j or T[i][j]) else "0" for j in range(k))
            rows.append(left + right)
        return rows

    t_trans = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    t_star = [e for e in t_trans if e != (1, 3)] + [(3, 1)]
    M_c8 = build_MT(t_trans)
    M_tstar = build_MT(t_star)
    assert exact_rank_bareiss(M_c8) == 5 and is_basic(M_c8) and not has_2sum(M_c8)
    assert exact_rank_bareiss(M_tstar) == 5 and is_basic(M_tstar) and not has_2sum(M_tstar)
    sig_c8 = mat_signature(M_c8)
    sig_ts = mat_signature(M_tstar)
    print(f"C_8 = M(T_trans) signature match in rank5_8x8_no2sum.json: ids={[m['id'] for m in d5_8['matrices'] if mat_signature(m['rows']) == sig_c8]}")
    print(f"M(T*_4) skew-Hadamard match in rank5_8x8_no2sum.json: ids={[m['id'] for m in d5_8['matrices'] if mat_signature(m['rows']) == sig_ts]}")

    # Inspect the 6 10x10 2-sum-free matrices & 2 maximal (10x10, 10x12)
    print("\nAll 6 classes in rank5_10x10_no2sum.json (ones count, row/col degree multisets):")
    for m in d5_10["matrices"]:
        rs = m["rows"]
        ones = sum(r.count("1") for r in rs)
        rdegs = sorted(r.count("1") for r in rs)
        cdegs = sorted(sum(rs[i][j] == "1" for i in range(10)) for j in range(10))
        print(f"  id={m['id']}: ones={ones}, rdegs={rdegs}, cdegs={cdegs}")

    print("\nAll 7 maximal basic matrices with min(s,t) = 11:")
    for m in d5_max["matrices"]:
        if m["s"] == 11:
            rs = m["rows"]
            ones = sum(r.count("1") for r in rs)
            print(f"  id={m['id']}: {m['s']}x{m['t']}, ones={ones}")

    # Write clean machine-readable summary JSON
    summary = {
        "d": 5,
        "total_ordered_nonsingular_5x5": 12514320,
        "num_basis_classes_5x5": 661,
        "det_distribution_5x5": {"1": 470, "2": 145, "3": 32, "4": 11, "5": 3},
        "total_raw_maximal_bicliques": 2035087,
        "num_maximal_basic_classes": len(d5_max["matrices"]),
        "num_maximal_basic_no2sum": 0,
        "k_max_square": 11,
        "exists_12x12_basic": False,
        "maximal_basic_dimension_counts": d5_max["dimension_counts"],
        "pareto_maximal_dimensions": [f"{s}x{t}" for s, t in pareto],
        "max_kupavskii_tsarev_product_s_ge_6": max_kt,
        "square_2sum_free_counts": {
            "8x8": len(d5_8["matrices"]),
            "9x9": len(d5_9["matrices"]),
            "10x10": len(d5_10["matrices"]),
            "11x11": len(d5_11["matrices"]),
        },
        "num_maximal_2sum_free_min8": len(d5_m8["matrices"]),
        "maximal_2sum_free_min8_dimension_counts": d5_m8["dimension_counts"],
        "calibration": {
            "d3": {
                "total_ordered_nonsingular": 174,
                "num_basis_classes": 7,
                "num_maximal_basic_classes": len(d3_max["matrices"]),
                "k_max_square": 4,
            },
            "d4": {
                "total_ordered_nonsingular": 22560,
                "num_basis_classes": 43,
                "num_maximal_basic_classes": len(d4_max["matrices"]),
                "k_max_square": 7,
                "num_6x6_no2sum": 4,
                "num_7x7_no2sum": 0,
                "num_7x8_basic": 2,
            },
        },
    }
    (RES / "rank5_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"\nSaved {RES / 'rank5_summary.json'}")


if __name__ == "__main__":
    main()
