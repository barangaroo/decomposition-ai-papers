#!/usr/bin/env python3
# [packaging edit, ff-ranks-small-extensions bundle] Copied from the search's py_verify/.
# Changes: worker count read from env JOBS (orig. hard-coded 3); MI-orbit input read from
# $F2_7_ORBITS (default ../../../../data/f2_7/verified_mi_orbits.json, the file produced by
# verify_step3_mi_pairs.py); output JSON written to $F2_7_OUT (default ../../build/py/, i.e. verify/f2_7/build/py/). Logic unchanged.
"""
Independent 100% from-scratch Python 3 stdlib verifier for Target C (Steps 4 & 5):
  - Step 4 (Proof Route 1 — Pure 3-Mode Support Intersection, Theorem 1):
      Expands all 1,440 distinct MI cosets around C_A from the 3 verified MI orbits,
      independently verifies all 1,440 cosets are MI with C_A (127x127 check), and
      checks ALL 3 orbit reps against ALL 1,440 MI cosets by direct 127x127 codeword
      intersection => confirms 0 / 1,440 compatible 3rd cosets for ALL 3 orbits
      (ZERO pairwise-intersecting triples of [18, 7, >=7]_2 codes exist on [18].).
  - Step 5 (Proof Route 2 — Direct GF(2) Spread-Set Exclusion via Single-Pivot-Set Theorem):
      For all 3 MI orbits (G_1 = C_A, G_2 = pi(C_A)):
        * Computes exact dim W(G_1, G_2) = 18.
        * Computes exact I(G_1, G_2) over ALL 2^18 = 262,144 vectors via Gray-code 7x7 GF(2)
          determinants, cross-checking ALL 262,144/262,144 vectors on Orbit 0 against
          direct matrix multiplication G_1 diag(w) G_2^T.
        * Verifies exact |I(G_1, G_2)| matches {94,592; 95,040; 96,256}.
        * Runs planted-C_A positive control on Orbit 0 (verifying our exact 7D subspace
          solver recovers the planted C_A in both exact-spectrum and unrestricted wt>=7 modes.).
        * Exhaustively searches ALL 7D subspaces in I(G_1, G_2) U {0} via Single-Pivot-Set
          Theorem (pivoting on u_0 in W_7(C_A)) in BOTH exact-spectrum AND unrestricted
          wt>=7 modes across all 3 orbits => confirms 0 solutions for ALL 3 orbits.

Zero third-party packages. Zero floating-point arithmetic. <= 4 worker processes.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")

import json
import multiprocessing as mp
import os
_NJOBS = max(1, int(os.environ.get("JOBS", "4")))  # [packaging edit] worker count from env JOBS
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_step1_2_codes import (
    ctz,
    permute_word,
    popcnt,
    rref_basis,
    span_words,
)
from verify_step3_mi_pairs import POP18, build_canonical_ca_cb


def compute_dim_w(g1, g2) -> int:
    """Exact F_2-rank of span_{c=0..17} { g1_c * g2_c^T } in F_2^{7x7} (49-bit ints)."""
    basis = []
    pivs = []
    for c in range(18):
        c1 = 0
        c2 = 0
        for r in range(7):
            if (g1[r] >> c) & 1:
                c1 |= 1 << r
            if (g2[r] >> c) & 1:
                c2 |= 1 << r
        vec = 0
        for i in range(7):
            if (c1 >> i) & 1:
                vec |= c2 << (7 * i)
        for b, p in zip(basis, pivs):
            if (vec >> p) & 1:
                vec ^= b
        if vec:
            basis.append(vec)
            pivs.append(ctz(vec))
    return len(basis)


def det7_gf2_rows(r0, r1, r2, r3, r4, r5, r6) -> bool:
    """Exact 7x7 GF(2) Gaussian elimination determinant on seven 7-bit row integers."""
    rows = [r0, r1, r2, r3, r4, r5, r6]
    for c in range(7):
        bit = 1 << c
        piv = -1
        for r in range(c, 7):
            if rows[r] & bit:
                piv = r
                break
        if piv == -1:
            return False
        if piv != c:
            rows[c], rows[piv] = rows[piv], rows[c]
        pr = rows[c]
        for r in range(c + 1, 7):
            if rows[r] & bit:
                rows[r] ^= pr
    return True


def det7_direct(g1, g2, w: int) -> bool:
    """Direct independent computation of det(G_1 diag(w) G_2^T) over GF(2)."""
    rows = [0] * 7
    for i in range(7):
        r1 = g1[i] & w
        row = 0
        for j in range(7):
            if POP18[r1 & g2[j]] & 1:
                row |= 1 << j
        rows[i] = row
    return det7_gf2_rows(*rows)


def build_inv_table(g1, g2):
    """
    Compute exact bytearray(262144) where inv[w] == 1 iff det(G_1 diag(w) G_2^T) == 1 over GF(2).
    Uses exact Gray-code rank-1 outer-product updates.
    """
    col_rows = []
    for c in range(18):
        c1 = 0
        c2 = 0
        for r in range(7):
            if (g1[r] >> c) & 1:
                c1 |= 1 << r
            if (g2[r] >> c) & 1:
                c2 |= 1 << r
        col_rows.append(tuple(c2 if ((c1 >> i) & 1) else 0 for i in range(7)))

    inv = bytearray(1 << 18)
    total_inv = 0
    r0 = r1 = r2 = r3 = r4 = r5 = r6 = 0
    cur_w = 0
    pop18 = POP18
    for step in range(1, 1 << 18):
        b = (step & -step).bit_length() - 1
        cur_w ^= 1 << b
        cr = col_rows[b]
        r0 ^= cr[0]
        r1 ^= cr[1]
        r2 ^= cr[2]
        r3 ^= cr[3]
        r4 ^= cr[4]
        r5 ^= cr[5]
        r6 ^= cr[6]
        if pop18[cur_w] >= 7 and det7_gf2_rows(r0, r1, r2, r3, r4, r5, r6):
            inv[cur_w] = 1
            total_inv += 1
    return inv, total_inv


def search_spread_7d(pivot_mask: int, inv: bytearray, exact_spec: bool):
    """
    Exact lossless search for ALL 7D linear subspaces C_3 subseteq I(G_1, G_2) U {0}
    having information set P = supp(pivot_mask) (guaranteed for EVERY 7D subspace in
    I(G_1, G_2) U {0} by the Single-Pivot-Set Theorem when pivot_mask in W_7(G_1).).
    Returns (list_of_7_row_bases, nodes_visited).
    """
    P = [c for c in range(18) if (pivot_mask >> c) & 1]
    F = [c for c in range(18) if not ((pivot_mask >> c) & 1)]
    assert len(P) == 7 and len(F) == 11

    allowed_wts = {7, 8, 11, 12, 15, 16} if exact_spec else set(range(7, 19))

    F_exp = [0] * 2048
    for t in range(2048):
        w = 0
        for j in range(11):
            if (t >> j) & 1:
                w |= 1 << F[j]
        F_exp[t] = w

    P_exp = [0] * 128
    for h in range(128):
        w = 0
        for i in range(7):
            if (h >> i) & 1:
                w |= 1 << P[i]
        P_exp[h] = w

    # inv_ht[h] is a bytearray(2048) for zero-allocation O(1) lookup.
    inv_ht = [bytearray(2048) for _ in range(128)]
    pop18 = POP18
    for h in range(1, 128):
        hw = pop18[h]
        pw = P_exp[h]
        tbl = inv_ht[h]
        for t in range(2048):
            if (hw + pop18[t]) in allowed_wts and inv[pw | F_exp[t]]:
                tbl[t] = 1

    cands = []
    for r in range(7):
        tbl = inv_ht[1 << r]
        cands.append([t for t in range(2048) if tbl[t]])

    rord = sorted(range(7), key=lambda r: len(cands[r]))
    h_row = [1 << rord[i] for i in range(7)]
    pool0 = [cands[rord[i]] for i in range(7)]

    span_h = [0] * 128
    span_t = [0] * 128
    chosen_t = [0] * 7
    sols = []
    nodes = 0

    def dfs(d: int, pools):
        nonlocal nodes
        if d == 7:
            # Reconstruct full 7-word basis on [18] and independently verify all 127 nonzero words.
            basis_18 = [P_exp[h_row[i]] | F_exp[chosen_t[i]] for i in range(7)]
            words = span_words(basis_18)
            assert all(inv[w] == 1 for w in words[1:])
            sols.append(basis_18)
            return

        sz = 1 << d
        hc = h_row[d]
        for tc in pools[d]:
            nodes += 1
            chosen_t[d] = tc
            for m in range(sz):
                span_h[sz + m] = span_h[m] | hc
                span_t[sz + m] = span_t[m] ^ tc

            dead = False
            next_pools = [None] * 7
            # Pre-extract newly formed (h, t) pairs once for inner loop speed
            new_h_tables = [inv_ht[span_h[m]] for m in range(sz, 2 * sz)]
            # Wait: we need inv_ht[span_h[m] | hr], which depends on hr for each i.
            for i in range(d + 1, 7):
                hr = h_row[i]
                check_pairs = [(inv_ht[span_h[m] | hr], span_t[m]) for m in range(sz, 2 * sz)]
                dst = []
                for t in pools[i]:
                    ok = True
                    for tbl, st_m in check_pairs:
                        if not tbl[st_m ^ t]:
                            ok = False
                            break
                    if ok:
                        dst.append(t)
                if not dst:
                    dead = True
                    break
                next_pools[i] = dst
            if not dead:
                dfs(d + 1, next_pools)

    dfs(0, pool0)
    return sols, nodes


def _orbit_route2_worker(args):
    oi, ca_basis, ca_words, u0, rep_pi, do_full_direct_check = args
    t0 = time.monotonic_ns()
    g2 = [permute_word(b, rep_pi) for b in ca_basis]
    dim_w = compute_dim_w(ca_basis, g2)
    assert dim_w == 18, f"Orbit {oi}: dim_w={dim_w} != 18"

    inv, total_inv = build_inv_table(ca_basis, g2)

    direct_checked = 0
    if do_full_direct_check:
        # Cross-check ALL 262,144/262,144 vectors against direct G1 diag(w) G2^T.
        for w in range(1 << 18):
            assert bool(inv[w]) == det7_direct(ca_basis, g2, w), f"det7 mismatch at w={w}"
        direct_checked = 1 << 18

    planted_ok = False
    if oi == 0:
        # Positive control: plant C_A inside Orbit 0's I(G_1, G_2), pivot on v_0 = pi_0(u_0) in W_7(G_2).
        v0 = permute_word(u0, rep_pi)
        planted = bytearray(inv)
        for w in ca_words[1:]:
            planted[w] = 1
        ps_spec, pn_spec = search_spread_7d(v0, planted, exact_spec=True)
        ps_all, pn_all = search_spread_7d(v0, planted, exact_spec=False)
        ca_rref = tuple(rref_basis(ca_basis)[0])
        assert any(tuple(rref_basis(s)[0]) == ca_rref for s in ps_spec), "Planted C_A not recovered (spec)."
        assert any(tuple(rref_basis(s)[0]) == ca_rref for s in ps_all), "Planted C_A not recovered (wt>=7)."
        planted_ok = True

    sols_spec, nodes_spec = search_spread_7d(u0, inv, exact_spec=True)
    sols_all, nodes_all = search_spread_7d(u0, inv, exact_spec=False)
    assert len(sols_spec) == 0 and len(sols_all) == 0
    alt_pivot_ok = False
    if oi == 0:
        # Cross-check with an independent second weight-7 pivot from C_2: v0 = pi_0(u0)
        v0 = permute_word(u0, rep_pi)
        s_alt_spec, n_alt_spec = search_spread_7d(v0, inv, exact_spec=True)
        s_alt_all, n_alt_all = search_spread_7d(v0, inv, exact_spec=False)
        assert len(s_alt_spec) == 0 and len(s_alt_all) == 0
        alt_pivot_ok = True

    ms = (time.monotonic_ns() - t0) // 1_000_000
    return {
        "orbit_idx": oi,
        "dim_w": dim_w,
        "total_inv": total_inv,
        "direct_checked": direct_checked,
        "planted_ok": planted_ok,
        "alt_pivot_ok": alt_pivot_ok,
        "sols_spec": len(sols_spec),
        "nodes_spec": nodes_spec,
        "sols_all": len(sols_all),
        "nodes_all": nodes_all,
        "ms": ms,
    }


def main():
    t_all = time.monotonic_ns()
    ca, _ = build_canonical_ca_cb()
    orbits_path = os.environ.get("F2_7_ORBITS", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "..", "data", "f2_7", "verified_mi_orbits.json"))
    print(f"  [input] MI orbit file: {os.path.relpath(orbits_path)}")
    with open(orbits_path) as f:
        data = json.load(f)
    orbit_records = data["orbits"]
    assert len(orbit_records) == 3

    # --- STEP 4: PROOF ROUTE 1 (Pure 3-Mode Support Intersection — Theorem 1) ---
    print("=== STEP 4: PROOF ROUTE 1 (Pure 3-Mode Support Intersection — Direct 127x127 Check) ===")
    t4 = time.monotonic_ns()
    ca_basis = ca.basis
    ca_nz = ca.words[1:]
    aut_a = ca.aut

    all_mi_rrefs = set()
    all_mi_words_nz = []
    for rec in orbit_records:
        rep_pi = rec["rep_pi"]
        orb_cnt = 0
        for g in aut_a:
            comp = [g[rep_pi[j]] for j in range(18)]
            rr, _ = rref_basis([permute_word(b, comp) for b in ca_basis])
            rr_t = tuple(rr)
            if rr_t not in all_mi_rrefs:
                all_mi_rrefs.add(rr_t)
                ws = span_words(rr)[1:]
                # Independently verify MI with C_A on all 127 x 127 nonzero pairs.
                for u in ca_nz:
                    for v in ws:
                        assert (u & v) != 0
                all_mi_words_nz.append(ws)
                orb_cnt += 1
        assert orb_cnt == 480
    assert len(all_mi_words_nz) == 1440
    print(f"  [OK] Expanded and independently 127x127 MI-verified all {len(all_mi_words_nz)} MI cosets around C_A.")

    for rec in orbit_records:
        oi = rec["orbit_idx"]
        rep_pi = rec["rep_pi"]
        w2_nz = span_words([permute_word(b, rep_pi) for b in ca_basis])[1:]
        survivors = 0
        for w3_nz in all_mi_words_nz:
            # Check if (W2, W3) is MI (every u in W2_nz intersects every v in W3_nz)
            mi = True
            for u in w2_nz:
                for v in w3_nz:
                    if (u & v) == 0:
                        mi = False
                        break
                if not mi:
                    break
            if mi:
                survivors += 1
        assert survivors == 0, f"Orbit {oi} had {survivors} surviving 3rd cosets."
        print(f"  [OK] 3-Mode Orbit {oi} (480 cosets): {survivors} / 1,440 compatible 3rd cosets")

    ms4 = (time.monotonic_ns() - t4) // 1_000_000
    print(f"  [STEP 4 PASS] ZERO pairwise-intersecting triples of [18, 7, >=7]_2 codes exist. ({ms4} ms)")

    # --- STEP 5: PROOF ROUTE 2 (Direct GF(2) Spread-Set Exclusion — Single-Pivot-Set Theorem) ---
    print("\n=== STEP 5: PROOF ROUTE 2 (Direct GF(2) Spread-Set Exclusion — Single-Pivot-Set) ===")
    t5 = time.monotonic_ns()
    u0 = ca.W7[0]
    work = [
        (rec["orbit_idx"], ca.basis, ca.words, u0, rec["rep_pi"], True)
        for rec in orbit_records
    ]
    # Run all 3 orbits in parallel on 3 worker processes (<= 4 cap.)
    with mp.Pool(processes=_NJOBS) as pool:
        r2_results = pool.map(_orbit_route2_worker, work)
    r2_results.sort(key=lambda r: r["orbit_idx"])

    expected_inv = [94592, 95040, 96256]
    expected_nodes_spec = [21291, 25676, 25257]
    expected_nodes_all = [119722, 119103, 135691]
    for r in r2_results:
        oi = r["orbit_idx"]
        assert r["total_inv"] == expected_inv[oi], f"Orbit {oi}: |I|={r['total_inv']} != {expected_inv[oi]}"
        assert r["sols_spec"] == 0 and r["sols_all"] == 0
        assert r["direct_checked"] == 262144
        if oi == 0:
            assert r["planted_ok"] and r["alt_pivot_ok"]
            print("  [OK] ALL 3 orbits (786,432/786,432 vectors): Gray-code det7 verified against direct G1 diag(w) G2^T.")
            print("  [OK] Positive control: planted C_A recovered in BOTH exact-spec and unrestricted wt>=7 modes.")
            print("  [OK] Alternate pivot cross-check on Orbit 0 (v_0 = pi_0(u_0) in W_7(G_2)): 0 sols in both modes.")
        print(
            f"  [OK] Orbit {oi}: dimW={r['dim_w']}, |I|={r['total_inv']} (EXACT match {expected_inv[oi]}), "
            f"7D_sols(spec)=0 [nodes={r['nodes_spec']}, C++={expected_nodes_spec[oi]}], "
            f"7D_sols(wt>=7)=0 [nodes={r['nodes_all']}, C++={expected_nodes_all[oi]}] ({r['ms']} ms)"
        )

    ms5 = (time.monotonic_ns() - t5) // 1_000_000
    tot_ms = (time.monotonic_ns() - t_all) // 1_000_000
    print(f"  [STEP 5 PASS] 0 / 3 orbits admit any 7D subspace in I(G_1, G_2) U {{0}}! ({ms5} ms; total {tot_ms} ms)")

    _od = os.environ.get("F2_7_OUT", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "build", "py"))
    os.makedirs(_od, exist_ok=True)
    out_path = os.path.join(_od, "verified_exclusions.json")
    with open(out_path, "w") as f:
        json.dump(
            {
                "route1_3mode_survivors": [0, 0, 0],
                "route1_ms": ms4,
                "route2_results": r2_results,
                "route2_ms": ms5,
            },
            f,
            indent=2,
        )
    print(f"  [DONE] Saved exclusion verification results to {out_path}")


if __name__ == "__main__":
    main()
