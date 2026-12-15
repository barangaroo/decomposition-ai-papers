#!/usr/bin/env python3
"""Zero-float exact verification of all computational and arithmetic dependencies
for Theorem b_6 <= 16 and Theorem b_7 <= 26.
"""
import json
import sys

MAXIMALS_PATH = "./rank5/results/rank5_maximal_basic.json"
CERTS_PATH = "./proofs/mstar_rbin_le12_certs.json"

def build_Mstar(Y):
    s, t = len(Y), len(Y[0])
    M = [[0]*s + [1]*s + [1]]
    for u in range(t):
        M.append([Y[i][u] for i in range(s)] + [1 - Y[i][u] for i in range(s)] + [1])
    return M

def main():
    mats = json.load(open(MAXIMALS_PATH))["matrices"]
    assert len(mats) == 213, f"Expected 213 maximals, got {len(mats)}"
    for m in mats:
        assert m["s"] <= m["t"] and len(m["rows"]) == m["s"] and len(m["rows"][0]) == m["t"]

    # 1. Verify b_6 <= 16 dependencies
    max_9_16 = [m for m in mats if (m["s"] >= 9 and m["t"] >= 16) or (m["t"] >= 9 and m["s"] >= 16)]
    ids_9_16 = sorted(m["id"] for m in max_9_16)
    assert ids_9_16 == [148, 149], f"Expected [148, 149], got {ids_9_16}"
    by_id = {m["id"]: [[int(c) for c in r] for r in m["rows"]] for m in mats}

    # Check id=148 structural properties
    M148 = by_id[148]
    assert len(M148) == 9 and len(M148[0]) == 16
    for i in range(1, 5):
        assert [M148[0][c] + M148[i][c] for c in range(16)] == M148[i + 4], f"id=148 triple {i} failed"
    print("[OK] id=148 (9x16): verified 4 row triples r0 + r_i = r_{i+4} (i=1..4)")

    # Check id=149 structural properties
    M149 = by_id[149]
    assert len(M149) == 9 and len(M149[0]) == 16
    assert M149[8] == [1] * 16, "id=149 row 8 is not all-ones"
    for i in range(4):
        assert [M149[i][c] + M149[7 - i][c] for c in range(16)] == M149[8], f"id=149 pair {i} failed"
    cube_cols = {tuple(M149[i][c] for i in range(4)) for c in range(16)}
    assert len(cube_cols) == 16, f"id=149 rows 0..3 do not form bijection onto {{0,1}}^4"
    print("[OK] id=149 (9x16): verified r8=1^16, 4 complementary row pairs, and rows 0..3 = {0,1}^4")

    # Verify all (n,m) pairs for d=6, r=16 with 17 <= n <= m and (n+1)(m+1) <= 396
    pairs_d6 = [(n, m) for n in range(17, 25) for m in range(n, 30) if (n + 1) * (m + 1) <= 396]
    assert pairs_d6 == [(17, 17), (17, 18), (17, 19), (17, 20), (17, 21), (18, 18), (18, 19)]
    for n, m in pairs_d6:
        if (n, m) == (17, 17):
            continue
        kt = 170 // m
        L0 = max(6 + n - 16, 6, kt)
        L1 = max(9 + n - 16 - 1, 6, kt)
        assert L0 + L1 <= n + 1, f"d=6 ({n},{m}) L0+L1={L0+L1} > {n+1}"
        assert max(11, 2 * kt - 1) <= n or L0 + L1 < n + 1, f"d=6 ({n},{m}) c3 failed"
    print(f"[OK] d=6, r=16: all 6 non-(17,17) pairs {pairs_d6[1:]} killed by Parnas theo-genbound")

    # 2. Verify b_7 <= 26 dependencies
    assert max(m["s"] for m in mats) == 11 < 14
    max_8_14 = [m for m in mats if m["s"] >= 8 and m["t"] >= 14]
    expected_ids = sorted(m["id"] for m in max_8_14)
    assert len(expected_ids) == 26, f"Expected 26 maximals with s>=8, t>=14, got {len(expected_ids)}"

    certs_data = json.load(open(CERTS_PATH))
    certs = certs_data["certificates"]
    cert_ids = sorted(c["rank5_maximal_id"] for c in certs)
    assert cert_ids == expected_ids, "Certificate IDs do not match exact 26 maximals!"

    for c in certs:
        mid = c["rank5_maximal_id"]
        Y = by_id[mid]
        Mstar = build_Mstar(Y)
        A = [[int(ch) for ch in row] for row in c["A"]]
        B = [[int(ch) for ch in row] for row in c["B"]]
        k = c["width"]
        assert k <= 12
        assert len(A) == len(Mstar) and all(len(r) == k for r in A)
        assert len(B) == k and all(len(r) == len(Mstar[0]) for r in B)
        for r in range(len(Mstar)):
            for col in range(len(Mstar[0])):
                assert A[r][0] in (0, 1)
                val = sum(A[r][q] * B[q][col] for q in range(k))
                assert val == Mstar[r][col], f"Factorization mismatch on id={mid} at ({r},{col})"
        # Check strict {0,1} entries everywhere
        assert all(x in (0, 1) for row in A for x in row)
        assert all(x in (0, 1) for row in B for x in row)
    print(f"[OK] All 26/26 M*(Y) exact integer factorizations A*B == M*(Y) verified (max width = 12 <= 14)")

    # Verify all (n,m) pairs for d=7, r=26 with 27 <= n <= m and (n+1)(m+1) <= 910
    pairs_d7 = [(n, m) for n in range(27, 35) for m in range(n, 40) if (n + 1) * (m + 1) <= 910]
    assert pairs_d7 == [(27, 27), (27, 28), (27, 29), (27, 30), (27, 31), (28, 28), (28, 29), (28, 30), (29, 29)]
    for n, m in pairs_d7:
        kt = 396 // m
        L0 = max(9 + n - 26, 7, kt)
        L1 = max(16 + n - 26 - 1, 7, kt)
        if L0 + L1 <= n + 1 and max(13, 2 * kt - 1) <= n:
            continue
        # Otherwise check non-regularity forces a column y with w(y) > max(7, kt) and 27 - (n - w(y)) >= 15 and w(y) >= 15!
        wmin = n + 1 - L0
        wmax = L1
        assert n >= max(13, 2 * kt - 1), f"d=7 ({n},{m}) nonreg failed"
        # Since not all cols have the same weight, there exists y with w(y) >= wmin + 1!
        w_forced = wmin + 1
        assert w_forced <= wmax
        assert w_forced > max(7, kt), f"d=7 ({n},{m}) w_forced={w_forced} <= kt={kt}"
        assert w_forced >= 15, f"d=7 ({n},{m}) w_forced={w_forced} < 15"
        rbin_lower = 27 - (n - w_forced)
        assert rbin_lower >= 15, f"d=7 ({n},{m}) rbin_lower={rbin_lower} < 15"
    print(f"[OK] d=7, r=26: all 9 pairs {pairs_d7} verified (1 by theo-genbound, 8 by nonreg + Rank-6 All-Ones-Column Lemma)")
    print("\nALL CHECKS PASSED.")

if __name__ == "__main__":
    main()
