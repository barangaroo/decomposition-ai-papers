"""
Independent from-scratch verifier for any candidate rank-n k-dimensional
division algebra triple (G1, G2, G3) over GF(4) (especially k = 5, n = 10).

Zero external dependencies. Zero floating-point arithmetic.
Verifies:
  1. Code parameters [n, k, d_i >= k]_4, weight distributions, and (for [10,5,5]_4)
     exact monomial equivalence class (M0, M1, M2, or M3) of each of C1, C2, C3.
  2. ALL (4^k - 1)^2 pairs (u, v) in (C1\{0}) x (C2\{0}): u odot v not in C3^perp.
     (Also cross-checks a random/deterministic sample with naive non-bitpacked GF(4) ops.)
  3. ALL 4^k - 1 nonzero w in C3: det(G1 diag(w) G2^T) != 0.
  4. Explicit multiplication tensor T_{i,j,m} = sum_r G1[i][r] G2[j][r] G3[m][r],
     rank-n bilinear decomposition matching all k^2 basis products, and invertibility
     of all 4^k - 1 left and right multiplication operators L_x, R_y.
  5. Kaplansky unital isotope (D, *, 1) + explicit transformed rank-n decomposition
     (G1*, G2*, G3*) matching all k^2 basis products of (D, *, 1).
  6. Exact structural invariants of (D, *, 1): commutativity, associativity,
     exact F_4 and F_2 nuclei (N_l, N_m, N_r, N), center Z, centroid Gamma,
     and (if associative) explicit finite field F_{4^k} isomorphism (primitive
     element of order 4^k - 1 and irreducible minimal polynomial over GF(4)).
     If non-associative, also checks flexibility, alternativity, power-associativity,
     and Albert twisted field / Knuth transpose invariants.
"""

from __future__ import annotations
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")

import json
import os
import sys
import time
from typing import Dict, List, Sequence

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from classify_10_5_5_independent import canonical_monomial_form_and_aut
from gf4_lib import (
    GF4_MUL,
    analyze_division_algebra,
    dual_code,
    enumerate_codewords,
    kaplansky_unital_isotope,
    left_mult_matrix,
    mat_det,
    mat_identity,
    mat_mul,
    mat_transpose,
    tensor_mul,
    vec_dot,
    vec_schur,
    verify_gf4_axioms,
    verify_trilinear_triple,
)


def _load_class_canon_map() -> Dict[tuple, int]:
    path = os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "independent_10_5_5_classification.json"
    )
    if not os.path.exists(path):
        return {}
    with open(path, "r", encoding="utf-8") as f:
        data = json.load(f)
    out = {}
    for c in data["classes"]:
        canon_p = tuple(tuple(r) for r in c["canon_p_rows"])
        out[canon_p] = c["class_id"]
    return out


def verify_candidate(
    G1: Sequence[Sequence[int]],
    G2: Sequence[Sequence[int]],
    G3: Sequence[Sequence[int]],
    label: str = "candidate",
) -> Dict[str, object]:
    t0 = time.monotonic()
    verify_gf4_axioms()
    k = len(G1)
    n = len(G1[0])
    print(f"=== Verifying {label} (k={k}, n={n}) ===")

    # 1. Full trilinear triple verification (all 3 equivalent conditions)
    res = verify_trilinear_triple(G1, G2, G3, check_all_pairs=True)
    print(
        f"  Ranks: {res['ranks']}, Min distances: {res['min_distances']}, "
        f"Valid: {res['valid']}"
    )
    print(
        f"  Schur pairs checked: {res['pairs_checked']:,}, failures: {res['schur_failures']}"
    )
    print(
        f"  det(G1 diag(w) G2^T) != 0 checked: {res['c3_nonzero_checked']:,}, "
        f"singular: {res['singular_Mw_count']}"
    )
    print(
        f"  Direct tensor L_x/R_y singular: ({res['singular_L_count']}, {res['singular_R_count']}), "
        f"basis decomp match: {res['decomp_basis_match']}"
    )

    # Cross-check naive non-bitpacked Schur product on first 200 pairs (and verify C3^perp explicitly)
    c1_words = enumerate_codewords(G1, include_zero=False)
    c2_words = enumerate_codewords(G2, include_zero=False)
    H3 = dual_code(G3)
    naive_checked = 0
    naive_failures = 0
    for u in c1_words[:20]:
        for v in c2_words[:20]:
            uv = vec_schur(u, v)
            # u odot v in C3^perp <=> G3 (u odot v)^T == 0
            in_dual = all(vec_dot(row, uv) == 0 for row in G3)
            naive_checked += 1
            if in_dual:
                naive_failures += 1
    print(f"  Naive cross-check ({naive_checked} pairs): failures={naive_failures}")
    if res["valid"]:
        assert naive_failures == 0

    # Identify exact [10,5,5]_4 monomial classes if k=5, n=10 and valid codes
    class_ids = None
    if k == 5 and n == 10 and all(d == 5 for d in res["min_distances"]):
        cmap = _load_class_canon_map()
        if cmap:
            cids = []
            for idx, Gi in enumerate((G1, G2, G3), start=1):
                canon_p, paut, aut = canonical_monomial_form_and_aut(Gi)
                cid = cmap.get(canon_p, -1)
                cids.append(cid)
            class_ids = cids
            print(f"  Exact [10,5,5]_4 monomial classes of (C1, C2, C3): {[f'M{x}' for x in cids]}")

    alg_report = None
    iso_report = None
    if res["valid"]:
        iso = kaplansky_unital_isotope(
            res["tensor"], G1=G1, G2=G2, G3=G3, normalize_unit_to_e0=True
        )
        alg = analyze_division_algebra(iso["tensor"], unit=iso["unit"])
        # Additional non-associative checks if needed
        T_u = iso["tensor"]
        I_k = mat_identity(k)
        # Check flexibility: (x*y)*x == x*(y*x) on basis? (No, flexibility is quadratic in x.)
        # Check left/right alternative on all basis pairs/triples or full algebra if small
        is_flexible = True
        is_left_alt = True
        is_right_alt = True
        if not alg["is_associative"]:
            # Linearized identities (in char 2, check on all basis pairs + sums of pairs.)
            test_xs = [I_k[i] for i in range(k)] + [
                [a ^ b for a, b in zip(I_k[i], I_k[j])]
                for i in range(k)
                for j in range(i + 1, k)
            ]
            for x in test_xs:
                for y in I_k:
                    if tensor_mul(T_u, tensor_mul(T_u, x, y), x) != tensor_mul(T_u, x, tensor_mul(T_u, y, x)):
                        is_flexible = False
                    if tensor_mul(T_u, tensor_mul(T_u, x, x), y) != tensor_mul(T_u, x, tensor_mul(T_u, x, y)):
                        is_left_alt = False
                    if tensor_mul(T_u, tensor_mul(T_u, y, x), x) != tensor_mul(T_u, y, tensor_mul(T_u, x, x)):
                        is_right_alt = False
        alg["is_flexible"] = is_flexible
        alg["is_left_alternative"] = is_left_alt
        alg["is_right_alternative"] = is_right_alt

        # Verify explicit rank-n decomposition of unital isotope on ALL k^2 basis pairs
        G1u, G2u, G3u = iso["G1_iso"], iso["G2_iso"], iso["G3_iso"]
        for i in range(k):
            for j in range(k):
                got = [0] * k
                for r in range(n):
                    c = GF4_MUL[G1u[i][r]][G2u[j][r]]
                    if c:
                        mul_c = GF4_MUL[c]
                        for m in range(k):
                            got[m] ^= mul_c[G3u[m][r]]
                assert got == T_u[i][j], f"Unital rank-{n} decomp mismatch at ({i},{j})."

        kind = f"FINITE FIELD F_{{4^{k}}}" if alg["is_finite_field"] else "NON-ASSOCIATIVE SEMIFIELD"
        print(f"  Unital isotope classification: {kind}")
        print(
            f"    assoc={alg['is_associative']}, comm={alg['is_commutative']}, "
            f"flex={is_flexible}, L-alt={is_left_alt}, R-alt={is_right_alt}"
        )
        print(
            f"    |N_l|={alg['order_Nl']}, |N_m|={alg['order_Nm']}, |N_r|={alg['order_Nr']}, "
            f"|N|={alg['order_N']}, |Z|={alg['order_Z']}, |Gamma|={alg['order_centroid']}"
        )
        if alg["is_finite_field"]:
            print(
                f"    primitive_elem={alg['primitive_element']}, "
                f"min_poly_over_f4={alg['min_poly_over_f4']}"
            )
        alg_report = alg
        iso_report = {
            "unit": iso["unit"],
            "G1_unital": G1u,
            "G2_unital": G2u,
            "G3_unital": G3u,
            "tensor_unital": T_u,
        }

    elapsed = round(time.monotonic() - t0, 3)
    print(f"  Completed in {elapsed}s.\n")
    return {
        "label": label,
        "valid": res["valid"],
        "class_ids": class_ids,
        "trilinear": {k_: v_ for k_, v_ in res.items() if k_ != "tensor"},
        "algebra": alg_report,
        "unital_isotope": iso_report,
        "elapsed_s": elapsed,
    }


def _benchmark_and_selftest() -> None:
    # 1. Verify positive control witnesses from JSON
    wpath = os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "positive_control_witness.json"
    )
    with open(wpath, "r", encoding="utf-8") as f:
        w = json.load(f)
    r3 = verify_candidate(
        w["positive_control_k3_n6"]["G1"],
        w["positive_control_k3_n6"]["G2"],
        w["positive_control_k3_n6"]["G3"],
        label="Positive Control k=3, n=6",
    )
    assert r3["valid"] and r3["algebra"]["is_finite_field"]
    r4 = verify_candidate(
        w["positive_control_k4_n8"]["G1"],
        w["positive_control_k4_n8"]["G2"],
        w["positive_control_k4_n8"]["G3"],
        label="Positive Control k=4, n=8",
    )
    assert r4["valid"] and r4["algebra"]["is_finite_field"]

    # 2. Benchmark full 1023 x 1023 timing on a dummy [10,5,5]_4 triple (M0, M0, M0)
    cpath = os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "independent_10_5_5_classification.json"
    )
    with open(cpath, "r", encoding="utf-8") as f:
        cdata = json.load(f)
    G0 = cdata["classes"][0]["G_canon"]
    r5 = verify_candidate(G0, G0, G0, label="Benchmark k=5, n=10 (M0, M0, M0)")
    assert r5["trilinear"]["pairs_checked"] == 1023 * 1023
    print(f"[PASS] Self-test & 1023x1023 benchmark passed ({r5['elapsed_s']}s for full 1,046,529 pairs).")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        with open(sys.argv[1], "r", encoding="utf-8") as f:
            payload = json.load(f)
        verify_candidate(payload["G1"], payload["G2"], payload["G3"], label=sys.argv[1])
    else:
        _benchmark_and_selftest()
