"""Clean-room independent verification of Theorem 9 (b_6 <= 16), Lemma 10, and Theorem 11 (b_7 <= 26)
from the paper.

ZERO floats, ZERO shared code with proofs/verify_b6_b7_proof_deps.py.
Every computational dependency is verified directly against verifier's own cleanroom_d5_maximal.json
plus exact integer certificate verification with negative tamper checks.
"""

import itertools
import json
import os
import sys

VERIFY_DIR = os.path.dirname(os.path.abspath(__file__))
CAMPAIGN_DIR = os.path.dirname(VERIFY_DIR)
RANK5_RES = os.path.join(CAMPAIGN_DIR, "rank5", "results")
PROOFS_DIR = os.path.join(CAMPAIGN_DIR, "proofs")
VERIFY_RES = os.path.join(VERIFY_DIR, "results")
sys.path.insert(0, VERIFY_DIR)

from exact_verifier import (
    VerificationError,
    assert_basic,
    canonical_form,
    exact_real_rank,
    find_isomorphism,
    verify_binary_decomposition,
    verify_isomorphism,
)


def parse_bin_strings(rows):
    return [[int(ch) for ch in s] for s in rows]


def build_Mstar(Z):
    """Build (b+1) x (2a+1) matrix M*(Z) for a x b {0,1} matrix Z:
      row 0 = (0^a, 1^a, 1)
      row u (1 <= u <= b) = (Z[0][u-1], ..., Z[a-1][u-1], 1-Z[0][u-1], ..., 1-Z[a-1][u-1], 1)
    """
    a = len(Z)
    b = len(Z[0])
    out = [[0] * a + [1] * a + [1]]
    for u in range(b):
        col = [Z[i][u] for i in range(a)]
        out.append(col + [1 - x for x in col] + [1])
    return out


def verify_b6_le_16():
    print("=== 1. INDEPENDENT VERIFICATION OF THEOREM 9 (b_6 <= 16) ===")
    # 1a. All integer pairs (n, m) with 17 <= n <= m and (n+1)(m+1) <= 396
    pairs = []
    for n in range(17, 30):
        for m in range(n, 30):
            if (n + 1) * (m + 1) <= 396:
                pairs.append((n, m))
    assert pairs == [(17, 17), (17, 18), (17, 19), (17, 20), (17, 21), (18, 18), (18, 19)], f"Unexpected pairs: {pairs}"

    # 1b. Check theo-genbound hypotheses on all 6 non-(17,17) pairs (d=6, r=16, b_4=6, b_5=9, k_5=170)
    for n, m in pairs:
        if (n, m) == (17, 17):
            continue
        q = 170 // m
        L0 = max(6 + n - 16, 6, q)
        L1 = max(9 + n - 16 - 1, 6, q)
        assert L0 + L1 <= n + 1, f"theo-genbound cond 2 failed for {(n, m)}: {L0}+{L1} > {n+1}"
        assert max(11, 2 * q - 1) <= n, f"theo-genbound cond 3 failed for {(n, m)}"
    print("  [PASS] All 6 non-(17,17) pairs satisfy Parnas Theorem theo-genbound for r=16.")

    # 1c. From OUR OWN cleanroom 213 maximals, find ALL classes with s >= 9, t >= 16 (and assert 0 with s >= 16)
    cr = json.load(open(os.path.join(VERIFY_RES, "cleanroom_d5_maximal.json")))["maximal_matrices"]
    assert len(cr) == 213
    assert all(e["rows"] < 16 for e in cr), "Unexpected maximal with rows >= 16!"
    cr_9x16 = [e["matrix"] for e in cr if e["rows"] >= 9 and e["cols"] >= 16]
    assert len(cr_9x16) == 2 and all(len(M) == 9 and len(M[0]) == 16 for M in cr_9x16)

    # Match with rank5 id=148 and id=149
    r5 = json.load(open(os.path.join(RANK5_RES, "rank5_maximal_basic.json")))["matrices"]
    M148 = parse_bin_strings(r5[148]["rows"])
    M149 = parse_bin_strings(r5[149]["rows"])
    assert len(M148) == 9 and len(M148[0]) == 16
    assert len(M149) == 9 and len(M149[0]) == 16

    c_cr = {canonical_form(M, allow_transpose=False) for M in cr_9x16}
    c_r5 = {canonical_form(M148, allow_transpose=False), canonical_form(M149, allow_transpose=False)}
    assert c_cr == c_r5 and len(c_r5) == 2
    print("  [PASS] Cleanroom 213 maximals confirm EXACTLY 2 classes with s>=9, t>=16 (= id=148, id=149; 0 with s>=16).")

    # 1d. Verify structural properties of id=148 and id=149 directly!
    # Check id=148: find a row r0 participating in 4 disjoint additive triples r0 + r_a = r_b
    triples_148 = []
    for i in range(9):
        for j in range(i + 1, 9):
            s = [M148[i][c] + M148[j][c] for c in range(16)]
            for k in range(9):
                if k != i and k != j and M148[k] == s:
                    triples_148.append((i, j, k))
    # Find hub row appearing as summand in 4 triples with pairwise distinct partners!
    hub_found = False
    for hub in range(9):
        partners = []
        for i, j, k in triples_148:
            if i == hub:
                partners.append((j, k))
            elif j == hub:
                partners.append((i, k))
        used = {hub}
        disjoint_pairs = []
        for a, b in partners:
            if a not in used and b not in used:
                used.add(a)
                used.add(b)
                disjoint_pairs.append((a, b))
        if len(disjoint_pairs) == 4:
            hub_found = True
            print(f"  [PASS] id=148 has hub row {hub} with 4 disjoint additive triples: {disjoint_pairs}")
            break
    assert hub_found, "id=148 hub with 4 disjoint additive triples NOT found!"

    # Check id=149: all-ones row r8, 4 complementary pairs r_a + r_b = r8, and 16 cols on 4 chosen rows == {0,1}^4!
    all1_rows = [i for i in range(9) if all(v == 1 for v in M149[i])]
    assert len(all1_rows) == 1
    r8 = all1_rows[0]
    others = [i for i in range(9) if i != r8]
    comp_pairs = []
    used = set()
    for i in others:
        if i in used:
            continue
        for j in others:
            if j > i and j not in used and all(M149[i][c] + M149[j][c] == 1 for c in range(16)):
                comp_pairs.append((i, j))
                used.add(i)
                used.add(j)
                break
    assert len(comp_pairs) == 4, f"Expected 4 complementary pairs in id=149, got {comp_pairs}"
    chosen4 = [p[0] for p in comp_pairs]
    col_tuples = {tuple(M149[r][c] for r in chosen4) for c in range(16)}
    assert len(col_tuples) == 16, "id=149 chosen 4 rows do NOT surject onto {0,1}^4!"
    print(f"  [PASS] id=149 has all-1s row {r8}, 4 comp pairs {comp_pairs}, and rows {chosen4} biject onto {{0,1}}^4!")

    # 1e. Exhaustive check of Claim 9.2 Case id=149: ALL affine L(x) = c8 + sum c_i x_i in {-1, 0, +1} on {0,1}^4
    cube = list(itertools.product((0, 1), repeat=4))
    valid_L = []
    for c8 in range(-2, 3):
        for c0 in range(-2, 3):
            for c1 in range(-2, 3):
                for c2 in range(-2, 3):
                    for c3 in range(-2, 3):
                        vals = [c8 + c0 * x[0] + c1 * x[1] + c2 * x[2] + c3 * x[3] for x in cube]
                        if all(v in (-1, 0, 1) for v in vals):
                            nz = sum(1 for v in vals if v != 0)
                            valid_L.append(((c8, c0, c1, c2, c3), vals, nz))
    # Any L compatible with a balanced partition (|C0|=|C1|=8) must have #{v=+1} <= 8 and #{v=-1} <= 8
    # AND weight nz >= 9!
    surviving = []
    for coeffs, vals, nz in valid_L:
        pos_set = frozenset(x for x, v in zip(cube, vals) if v == 1)
        neg_set = frozenset(x for x, v in zip(cube, vals) if v == -1)
        if nz >= 9 and len(pos_set) <= 8 and len(neg_set) <= 8:
            surviving.append((coeffs, pos_set, neg_set))
    # Verify EVERY surviving L is +-(2*x_p - 1) and pos_set uniquely identifies coeffs!
    assert len(surviving) == 8, f"Expected exactly 8 surviving L (+-(2x_p-1)), got {len(surviving)}: {surviving}"
    pos_sets = [ps for _, ps, _ in surviving]
    assert len(set(pos_sets)) == 8, "pos_set (C0) did NOT uniquely determine L!"
    for coeffs, ps, ns in surviving:
        assert len(ps) == 8 and len(ns) == 8 and len(ps & ns) == 0
        c8, c0, c1, c2, c3 = coeffs
        assert sorted(abs(v) for v in (c0, c1, c2, c3)) == [0, 0, 0, 2] and abs(c8) == 1
    print("  [PASS] Claim 9.2 affine check: across ALL integer L in [-2,2]^5, ONLY the 8 functions +-(2x_p-1) "
          "have weight>=9 & balanced signs, and C0 uniquely fixes L (so <= 1 row s, contradicting 7)!")

    # 1f. Exhaustive check of Step 3: for BOTH id=148 and id=149, EVERY 17-subset of the 19 vectors
    #     C(V') = {h, v_0..v_8, h-v_0..h-v_8} contains an explicit additive triple of distinct vectors!
    for label, M in [("id=148", M148), ("id=149", M149)]:
        # Embed C(V') explicitly as vectors in {0,1}^17 (row 0 = u0, rows 1..16 = u' in U'\u0):
        # h = (1, 1^16), v_i = (0, row i of M), h - v_i = (1, 1 - row i of M)!
        h_vec = tuple([1] * 17)
        vecs = [h_vec]
        for i in range(9):
            v_i = tuple([0] + list(M[i]))
            hv_i = tuple([1] + [1 - x for x in M[i]])
            vecs.append(v_i)
            vecs.append(hv_i)
        assert len(set(vecs)) == 19
        # Check ALL C(19, 2) = 171 pairs of omitted vectors!
        for miss1, miss2 in itertools.combinations(range(19), 2):
            sub_vecs = [vecs[idx] for idx in range(19) if idx not in (miss1, miss2)]
            sub_set = set(sub_vecs)
            found_tri = False
            for a in range(17):
                va = sub_vecs[a]
                for b in range(a + 1, 17):
                    vb = sub_vecs[b]
                    s = tuple(va[t] + vb[t] for t in range(17))
                    if s in sub_set:
                        found_tri = True
                        break
                if found_tri:
                    break
            assert found_tri, f"Step 3 FAILED for {label} missing ({miss1}, {miss2})!"
    print("  [PASS] Step 3 exhaustive check: ALL 171 + 171 = 342 size-17 subsets of C(V') for id=148 & id=149 contain an additive triple!")


def verify_lemma10_and_b7_le_26():
    print("\n=== 2. INDEPENDENT VERIFICATION OF LEMMA 10 & THEOREM 11 (b_7 <= 26) ===")
    # 2a. From OUR OWN cleanroom 213 maximals, find ALL classes with s >= 8, t >= 14 (and assert 0 with s >= 14)
    cr = json.load(open(os.path.join(VERIFY_RES, "cleanroom_d5_maximal.json")))["maximal_matrices"]
    assert all(e["rows"] < 14 for e in cr), "Unexpected maximal with rows >= 14!"
    cr_26 = [e["matrix"] for e in cr if e["rows"] >= 8 and e["cols"] >= 14]
    assert len(cr_26) == 26, f"Expected 26 cleanroom maximals with s>=8, t>=14, got {len(cr_26)}"

    # 2b. Load proofs/mstar_rbin_le12_certs.json and verify 1-to-1 bijection (NO transpose!) + exact A*B == M*(Y)
    certs_data = json.load(open(os.path.join(PROOFS_DIR, "mstar_rbin_le12_certs.json")))
    certs = certs_data["certificates"]
    assert len(certs) == 26 and certs_data["count"] == 26 and certs_data["max_width"] == 12

    r5 = json.load(open(os.path.join(RANK5_RES, "rank5_maximal_basic.json")))["matrices"]
    cr_canon_map = {canonical_form(M, allow_transpose=False): M for M in cr_26}
    assert len(cr_canon_map) == 26
    matched_canons = set()

    for idx, cert in enumerate(certs):
        rid = cert["rank5_maximal_id"]
        Y = parse_bin_strings(r5[rid]["rows"])
        assert len(Y) == cert["Y_s"] and len(Y[0]) == cert["Y_t"]
        assert_basic(Y)
        assert exact_real_rank(Y, certify=True) == 5

        # Match Y to our cleanroom 26 (strictly allow_transpose=False!)
        cy = canonical_form(Y, allow_transpose=False)
        assert cy in cr_canon_map, f"Cert {idx} (rank5 id={rid}) NOT in cleanroom 26!"
        w = find_isomorphism(Y, cr_canon_map[cy], allow_transpose=False)
        assert w is not None
        verify_isomorphism(Y, cr_canon_map[cy], w)
        matched_canons.add(cy)

        # Build M*(Y) independently and verify exact integer binary decomposition A * B == M*(Y)!
        Mstar = build_Mstar(Y)
        assert len(Mstar) == cert["Mstar_rows"] and len(Mstar[0]) == cert["Mstar_cols"]
        assert exact_real_rank(Mstar, certify=True) == 6
        A = parse_bin_strings(cert["A"])
        B = parse_bin_strings(cert["B"])
        width = verify_binary_decomposition(Mstar, A, B)
        assert width == cert["width"] <= 12

        # Negative tamper test on cert 0: flip 1 bit in A and verify it MUST fail!
        if idx == 0:
            A_bad = [list(row) for row in A]
            A_bad[0][0] ^= 1
            try:
                verify_binary_decomposition(Mstar, A_bad, B)
                raise AssertionError("Tampered M*(Y) certificate unexpectedly passed!")
            except VerificationError:
                pass

    assert matched_canons == set(cr_canon_map.keys())
    print("  [PASS] All 26 M*(Y) width-12 certificates verified (exact 1-to-1 bijection w/ cleanroom 26, "
          "allow_transpose=False, exact A*B==M*(Y) over Z, R_real(M*(Y))=6, tamper test passed)!")

    # 2c. Verify ALL integer pairs (n, m) with 27 <= n <= m and (n+1)(m+1) <= 910 (d=7, r=26, b_5=9, b_6<=16, k_6=396)
    pairs7 = []
    for n in range(27, 40):
        for m in range(n, 40):
            if (n + 1) * (m + 1) <= 910:
                pairs7.append((n, m))
    assert len(pairs7) == 9, f"Expected 9 pairs for d=7, got {len(pairs7)}: {pairs7}"

    for n, m in pairs7:
        q = 396 // m
        L0 = max(9 + n - 26, 7, q)
        L1 = max(16 + n - 26 - 1, 7, q)
        wmin = n + 1 - L0
        nonreg_ok = max(13, 2 * q - 1) <= n
        assert nonreg_ok, f"theo-nonregular failed for {(n, m)}"
        if L0 + L1 <= n + 1:
            assert (n, m) == (27, 31)
            print(f"    {(n, m)}: q={q}, L0={L0}, L1={L1}, L0+L1={L0+L1} <= {n+1} -> killed by theo-genbound [PASS]")
        else:
            # Non-regularity forces some column y with w(y) >= wmin + 1!
            w_high = wmin + 1
            assert w_high <= L1
            assert w_high > max(7, q), f"{(n, m)}: w_high={w_high} <= max(7, {q})"
            assert w_high >= 15, f"{(n, m)}: w_high={w_high} < 15"
            rbin_lb = 27 - (n - w_high)
            assert rbin_lb >= 15, f"{(n, m)}: R_bin(M_1(y)) lb = {rbin_lb} < 15"
            print(f"    {(n, m)}: q={q}, w in [{wmin},{L1}], non-reg => w(y)>={w_high} > max(7,{q}), "
                  f"n_K>={w_high}>=15, R_bin(K)>={rbin_lb}>=15 vs Lemma 10 <=14 [PASS]")
    print("  [PASS] Theorem 11 (b_7 <= 26) verified across all 9 (n, m) cases!")


if __name__ == "__main__":
    verify_b6_le_16()
    verify_lemma10_and_b7_le_26()
    print("\nALL INDEPENDENT CHECKS FOR b_6 <= 16, LEMMA 10, AND b_7 <= 26 PASSED!")
