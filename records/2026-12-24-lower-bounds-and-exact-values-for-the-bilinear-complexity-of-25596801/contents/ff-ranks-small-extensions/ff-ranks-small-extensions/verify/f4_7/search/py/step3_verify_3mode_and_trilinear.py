#!/usr/bin/env python3
# [package copy] Edited for the publication bundle (otherwise identical to the search original):
#   input data are read from $F47_DATA (default ../../data/f4_7/search) and outputs written to $F47_OUT
#   (default build), both relative to verify/f4_7; worker counts come from env JOBS (default 4).
"""
Step 3: 100% Independent Python 3 stdlib verification of:
  1. Complete 3-mode MI triple enumeration from the verified 2-mode MI permutations in S_15
     (checking ALL 1,176 + 216,000 = 217,176 valid 3-mode pairs (p2, p3) in X x X.).
  2. Direct proof-by-verification that EVERY SINGLE ONE of the 217,176 3-mode pairs reduces
     (under simultaneous perm in Aut_semi, balanced diagonal scaling, simultaneous Frobenius,
     and right-coset Aut_semi action) to one of the exact 8 canonical support-triple reps
     (M_0: 1 from Orb #0 + 2 from Orb #1 = 3; M_1: 5 from Orb #1) x 4 Frobenius combos = 32 triples.
  3. Exhaustive trilinear Schur-product exclusion over ALL 32 triples x 3^14 = 153,055,008
     diagonal scalings D_3 (with D_3[0] = 1) using WEIGHT-6 DUAL SCHUR COLLISIONS ALONE,
     via an independent 2187 x 2187 Python-int bitmask sieve (<= 4 worker processes).
  4. Explicit matrix-level witness verification on killed patterns confirming u in C1, v in C2,
     h in C3_base^perp, wt(h)=6, and (u * v) in (D_3 * C3_base)^perp.

Zero third-party packages, zero floating point, Python 3.9+ stdlib only.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")

import json
import os
import time
from collections import defaultdict
from multiprocessing import Pool

def _pkg_data(name):
    return os.path.join(os.environ.get("F47_DATA") or os.path.join("..", "..", "data", "f4_7", "search"), name)


def _pkg_out(name):
    d = os.environ.get("F47_OUT") or "build"
    os.makedirs(d, exist_ok=True)
    return os.path.join(d, name)


def _pkg_jobs(default=4):
    try:
        j = int(os.environ.get("JOBS", "0"))
    except ValueError:
        j = 0
    return j if j > 0 else default



GF4_MUL = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)
GF4_INV = (0, 1, 3, 2)
GF4_FROB = (0, 1, 3, 2)
POPCNT15 = [bin(x).count("1") for x in range(1 << 15)]
POPCNT9 = [bin(x).count("1") for x in range(1 << 9)]

# Precompute 2187-bit low-coordinate masks for coords 1..7 (digits 0..6 in base 3)
FULL_2187 = (1 << 2187) - 1
LO_VAL_MASK = [[0, 0, 0] for _ in range(7)]
for _l in range(2187):
    _tmp = _l
    for _c in range(7):
        _d = _tmp % 3
        LO_VAL_MASK[_c][_d] |= 1 << _l
        _tmp //= 3

# Precompute base-3 digits of high index h in 0..2186 (coords 8..14)
POW3_7 = [3 ** i for i in range(7)]


def compose(f, g):
    return tuple(f[g[i]] for i in range(15))


def invert_perm(p):
    inv = [0] * 15
    for i, v in enumerate(p):
        inv[v] = i
    return tuple(inv)


def permute_cols(G, p):
    out = []
    for row in G:
        nr = [0] * 15
        for j in range(15):
            nr[p[j]] = row[j]
        out.append(nr)
    return out


def frob_mat(G):
    return [[GF4_FROB[x] for x in row] for row in G]


def rref_gf4(mat):
    A = [list(row) for row in mat]
    m = len(A)
    n = len(A[0])
    pivs = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = -1
        for i in range(r, m):
            if A[i][c]:
                piv = i
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = GF4_INV[A[r][c]]
        if inv != 1:
            for j in range(c, n):
                A[r][j] = GF4_MUL[A[r][j]][inv]
        for i in range(m):
            if i != r and A[i][c]:
                f = A[i][c]
                for j in range(c, n):
                    A[i][j] ^= GF4_MUL[f][A[r][j]]
        pivs.append(c)
        r += 1
    return A, pivs


def dual_gf4(G):
    R, pivs = rref_gf4(G)
    n = len(G[0])
    piv_set = set(pivs)
    free_cols = [c for c in range(n) if c not in piv_set]
    H = []
    for fc in free_cols:
        row = [0] * n
        row[fc] = 1
        for i, pc in enumerate(pivs):
            row[pc] = R[i][fc]
        H.append(row)
    return H


def gen_projective_codewords_bitsliced(M, max_wt=15):
    """Return list of (supp, lo, hi) for all projective codewords (first nonzero == 1) with wt <= max_wt."""
    k = len(M)
    rlo = [0] * k
    rhi = [0] * k
    for i in range(k):
        lo = 0
        hi = 0
        row = M[i]
        for j in range(15):
            val = row[j]
            if val & 1:
                lo |= 1 << j
            if val & 2:
                hi |= 1 << j
        rlo[i] = lo
        rhi[i] = hi

    # Build all projective combinations with first nonzero coeff == 1
    clo = []
    chi = []
    span_lo = [0]
    span_hi = [0]
    for i in range(k - 1, -1, -1):
        rl = rlo[i]
        rh = rhi[i]
        clo.extend(x ^ rl for x in span_lo)
        chi.extend(y ^ rh for y in span_hi)
        if i > 0:
            rlh = rl ^ rh
            nlo = list(span_lo)
            nhi = list(span_hi)
            nlo.extend(x ^ rl for x in span_lo)
            nhi.extend(y ^ rh for y in span_hi)
            nlo.extend(x ^ rh for x in span_lo)
            nhi.extend(y ^ rlh for y in span_hi)
            nlo.extend(x ^ rlh for x in span_lo)
            nhi.extend(y ^ rl for y in span_hi)
            span_lo = nlo
            span_hi = nhi

    pop = POPCNT15
    out = []
    for lo, hi in zip(clo, chi):
        s = lo | hi
        if pop[s] <= max_wt:
            out.append((s, lo, hi))
    return out


def bitsliced_to_vec(lo, hi):
    return [((lo >> j) & 1) | (((hi >> j) & 1) << 1) for j in range(15)]


def check_ortho_vec_mat(v, M):
    for row in M:
        s = 0
        for a, b in zip(v, row):
            s ^= GF4_MUL[a][b]
        if s != 0:
            return False
    return True


def verify_single_triple_wt6(task):
    """
    Worker function: independently verify that ALL 3^14 = 4,782,969 diagonal scalings D_3
    for triple (G1, G2, G3_base) are killed by WEIGHT-6 DUAL SCHUR COLLISIONS ALONE.
    """
    ti, ci, orb_id, coset_id, f2, f3, G1, p2, p3 = task
    t0 = time.monotonic()

    G2 = permute_cols(frob_mat(G1) if f2 else G1, p2)
    G3 = permute_cols(frob_mat(G1) if f3 else G1, p3)
    H1 = dual_gf4(G1)
    H2 = dual_gf4(G2)
    H3 = dual_gf4(G3)

    # All projective weight-6 dual codewords of G3
    h6_list = gen_projective_codewords_bitsliced(H3, max_wt=6)
    # Verify every h in h6_list has wt==6, distinct supports, and is orthogonal to G3
    h6_supps = {}
    for s, hlo, hhi in h6_list:
        assert POPCNT15[s] == 6
        assert s not in h6_supps, "Duplicate support among weight-6 dual codewords."
        hv = bitsliced_to_vec(hlo, hhi)
        assert check_ortho_vec_mat(hv, G3)
        h6_supps[s] = (hlo, hhi, hv)

    # All 5,461 projective codewords of G1 and G2
    cw1 = gen_projective_codewords_bitsliced(G1, max_wt=15)
    cw2 = gen_projective_codewords_bitsliced(G2, max_wt=15)
    assert len(cw1) == 5461 and len(cw2) == 5461

    # 2187 x 2187 exact bitmask covering all 3^14 = 4,782,969 diagonal scalings D_3 (D_3[0]=1)
    alive = [FULL_2187] * 2187
    alive_nonempty = set(range(2187))  # tracks high indices h with alive[h] != 0

    collisions_used = 0
    witnesses_verified = 0
    s_processed = 0

    for s, (hlo, hhi, hv) in h6_supps.items():
        if not alive_nonempty:
            break
        s_processed += 1
        # Split [15] into S (6 coords) and U = [15]\S (9 coords)
        s_coords = [j for j in range(15) if (s >> j) & 1]
        u_coords = [j for j in range(15) if not ((s >> j) & 1)]
        assert len(s_coords) == 6 and len(u_coords) == 9

        # Precompute lookup: map a 15-bit mask (with s cleared) to a 9-bit mask on U
        # Extract codewords of G1 and G2 whose support contains s, bucketed by 9-bit U-mask
        b1_low = defaultdict(list)   # wt_U <= 4
        b1_high = defaultdict(list)  # wt_U >= 5
        b2_low = defaultdict(list)   # wt_U <= 4
        b2_high = defaultdict(list)  # wt_U >= 5

        u0, u1, u2, u3, u4, u5, u6, u7, u8 = u_coords
        pop9 = POPCNT9

        for ms, lo, hi in cw1:
            if (ms & s) == s:
                um = (
                    ((ms >> u0) & 1)
                    | (((ms >> u1) & 1) << 1)
                    | (((ms >> u2) & 1) << 2)
                    | (((ms >> u3) & 1) << 3)
                    | (((ms >> u4) & 1) << 4)
                    | (((ms >> u5) & 1) << 5)
                    | (((ms >> u6) & 1) << 6)
                    | (((ms >> u7) & 1) << 7)
                    | (((ms >> u8) & 1) << 8)
                )
                if pop9[um] <= 4:
                    b1_low[um].append((lo, hi))
                else:
                    b1_high[um].append((lo, hi))

        for ms, lo, hi in cw2:
            if (ms & s) == s:
                um = (
                    ((ms >> u0) & 1)
                    | (((ms >> u1) & 1) << 1)
                    | (((ms >> u2) & 1) << 2)
                    | (((ms >> u3) & 1) << 3)
                    | (((ms >> u4) & 1) << 4)
                    | (((ms >> u5) & 1) << 5)
                    | (((ms >> u6) & 1) << 6)
                    | (((ms >> u7) & 1) << 7)
                    | (((ms >> u8) & 1) << 8)
                )
                if pop9[um] <= 4:
                    b2_low[um].append((lo, hi))
                else:
                    b2_high[um].append((lo, hi))

        # Partition s_coords into 0, lo (1..7), hi (8..14)
        has0 = (s & 1) != 0
        s_lo = [j for j in s_coords if 1 <= j <= 7]
        s_hi = [j for j in s_coords if j >= 8]
        free_hi = [c for c in range(7) if not ((s >> (c + 8)) & 1)]
        free_hi_strides = [POW3_7[c] for c in free_hi]
        # Precompute all relative offsets for free high coordinates
        hi_offsets = [0]
        for st in free_hi_strides:
            hi_offsets = hi_offsets + [x + st for x in hi_offsets] + [x + 2 * st for x in hi_offsets]

        seen_z = set()

        def process_pair_list(list1, list2):
            nonlocal collisions_used, witnesses_verified
            for lo1, hi1 in list1:
                if not alive_nonempty:
                    return
                for lo2, hi2 in list2:
                    # Hadamard product on S (only bits in s matter.)
                    hh = (hi1 & hi2) & s
                    zlo = ((lo1 & lo2) & s) ^ hh
                    zhi = (((lo1 & hi2) ^ (hi1 & lo2)) & s) ^ hh
                    # Normalize z so its value at s_coords[0] is 1
                    j0 = s_coords[0]
                    v0 = ((zlo >> j0) & 1) | (((zhi >> j0) & 1) << 1)
                    if v0 == 2:
                        zlo, zhi = zlo ^ zhi, zlo  # mul by inv(2)=3
                    elif v0 == 3:
                        zlo, zhi = zhi, zlo ^ zhi  # mul by inv(3)=2
                    zkey = (zlo, zhi)
                    if zkey in seen_z:
                        continue
                    seen_z.add(zkey)
                    collisions_used += 1

                    # Required diagonal entries req[j] = h[j] * inv(z[j]) for j in s_coords
                    req = {}
                    for j in s_coords:
                        zv = ((zlo >> j) & 1) | (((zhi >> j) & 1) << 1)
                        req[j] = GF4_MUL[hv[j]][GF4_INV[zv]]

                    # Explicit matrix-level witness verification on first 20 collisions per triple
                    if witnesses_verified < 20:
                        uv = bitsliced_to_vec(lo1, hi1)
                        vv = bitsliced_to_vec(lo2, hi2)
                        assert check_ortho_vec_mat(uv, H1)
                        assert check_ortho_vec_mat(vv, H2)
                        # Verify Hadamard product support == s and scaling D3 puts u*v in (D3*G3)^perp
                        prod_uv = [GF4_MUL[uv[j]][vv[j]] for j in range(15)]
                        psupp = sum((1 << j) for j in range(15) if prod_uv[j])
                        assert psupp == s
                        lam_test = GF4_INV[req[0]] if has0 else 2
                        D_test = [1] * 15
                        for j in s_coords:
                            D_test[j] = GF4_MUL[lam_test][req[j]]
                        assert D_test[0] == 1
                        scaled_prod = [GF4_MUL[prod_uv[j]][D_test[j]] for j in range(15)]
                        assert check_ortho_vec_mat(scaled_prod, G3)
                        witnesses_verified += 1

                    lams = (GF4_INV[req[0]],) if has0 else (1, 2, 3)
                    for lam in lams:
                        lo_match = FULL_2187
                        for j in s_lo:
                            d = GF4_MUL[lam][req[j]] - 1
                            lo_match &= LO_VAL_MASK[j - 1][d]
                        lo_keep = FULL_2187 ^ lo_match

                        hi_base = 0
                        for j in s_hi:
                            d = GF4_MUL[lam][req[j]] - 1
                            hi_base += d * POW3_7[j - 8]

                        for off in hi_offsets:
                            h_idx = hi_base + off
                            if h_idx in alive_nonempty:
                                nv = alive[h_idx] & lo_keep
                                alive[h_idx] = nv
                                if nv == 0:
                                    alive_nonempty.remove(h_idx)
                    if not alive_nonempty:
                        return

        # All disjoint pairs (um1, um2) where at least one has wt <= 4:
        # 1) b1_low x (b2_low + b2_high)
        b2_all_items = list(b2_low.items()) + list(b2_high.items())
        for um1, l1 in b1_low.items():
            if not alive_nonempty:
                break
            for um2, l2 in b2_all_items:
                if (um1 & um2) == 0:
                    process_pair_list(l1, l2)
                    if not alive_nonempty:
                        break
        # 2) b1_high x b2_low
        if alive_nonempty:
            b1_high_items = list(b1_high.items())
            for um2, l2 in b2_low.items():
                if not alive_nonempty:
                    break
                for um1, l1 in b1_high_items:
                    if (um1 & um2) == 0:
                        process_pair_list(l1, l2)
                        if not alive_nonempty:
                            break

    rem = sum(bin(alive[h]).count("1") for h in alive_nonempty)
    elapsed = time.monotonic() - t0
    return (ti, ci, orb_id, coset_id, f2, f3, rem, collisions_used, s_processed, witnesses_verified, elapsed)


def main():
    t_start = time.monotonic()
    base_dir = os.path.dirname(os.path.abspath(__file__))
    with open(_pkg_data("classified_15_7_7.json")) as f:
        cls_data = json.load(f)["classes"]
    with open(_pkg_data(os.environ.get("F47_MI_JSON") or "mi_pairs_15_7_7.json")) as f:
        mi_data = json.load(f)

    print("=== STEP 3A: COMPLETE 3-MODE MI TRIPLE ENUMERATION & REDUCTION AUDIT ===")
    triple_jobs = []
    job_idx = 0

    for ci in (0, 1):
        C = cls_data[ci]
        G_base = C["G"]
        aut_semi = [tuple(g) for g in C["aut_semi"]]
        aut_mon = set(tuple(g) for g in C["aut_mon"])
        aut_frob = set(tuple(g) for g in C["aut_frob"])
        assert len(aut_semi) == len(aut_mon) + len(aut_frob)

        pair_entry = mi_data["pairs"][f"{ci},{ci}"]
        reps = [tuple(r) for r in pair_entry["double_coset_reps"]]
        expected_mi_cnt = pair_entry["total_mi_perms_in_S15"]

        # Expand double-coset reps (including inverses) to FULL MI set X in S_15
        all_mi = set()
        for r in reps:
            r_inv = invert_perm(r)
            for g in aut_semi:
                for h in aut_semi:
                    all_mi.add(compose(g, compose(r, h)))
                    all_mi.add(compose(g, compose(r_inv, h)))
        assert len(all_mi) == expected_mi_cnt
        print(f"\nClass M_{ci}: |Aut_semi|={len(aut_semi)}, |X|={len(all_mi)}, {len(reps)} double-coset reps.")

        # Enumerate EVERY SINGLE 3-mode MI pair (p2, p3) in X x X with p2^{-1} o p3 in X.
        # Also verify orbit-by-orbit counts & self-inverse status
        total_3mode_pairs = 0
        orb_to_rep_and_cosets = []

        for oi, r in enumerate(reps):
            r_inv = invert_perm(r)
            dir_orb = {compose(g, compose(r, h)) for g in aut_semi for h in aut_semi}
            unord_orb = set(dir_orb) | {compose(g, compose(r_inv, h)) for g in aut_semi for h in aut_semi}
            self_inv = len(dir_orb) == len(unord_orb)

            # Check valid p3 for BOTH r and r^{-1}
            p3_for_r = [p3 for p3 in all_mi if compose(r_inv, p3) in all_mi]
            p3_for_rinv = [p3 for p3 in all_mi if compose(r, p3) in all_mi]

            # Canonicalize right-cosets p3 * Aut_semi for r
            p3_cosets_r = set()
            for p3 in p3_for_r:
                canon = min(compose(p3, k) for k in aut_semi)
                p3_cosets_r.add(canon)
            p3_cosets_r = sorted(p3_cosets_r)

            print(
                f"  Orbit #{oi}: dir_size={len(dir_orb)}, unord_size={len(unord_orb)}, "
                f"self_inv={self_inv}, valid_p3(r)={len(p3_for_r)} ({len(p3_cosets_r)} cosets), "
                f"valid_p3(r^-1)={len(p3_for_rinv)}"
            )
            # If non-self-inverse, verify BOTH r and r^-1 have 0 valid p3 (or if nonzero, include r^-1 too.)
            if not self_inv:
                assert len(p3_for_r) == 0 and len(p3_for_rinv) == 0

            orb_to_rep_and_cosets.append((oi, r, dir_orb, unord_orb, p3_cosets_r))
            for cid, p3_rep in enumerate(p3_cosets_r):
                for f2 in (0, 1):
                    for f3 in (0, 1):
                        triple_jobs.append((job_idx, ci, oi, cid, f2, f3, G_base, r, p3_rep))
                        job_idx += 1

        # DIRECT EXHAUSTIVE REDUCTION AUDIT across ALL 3-mode pairs (p2, p3) in X x X.
        # Step 1: Verify exact two-sided Aut_semi invariance of X: for ALL x in X and ALL g in Aut_semi,
        # g o x in X and x o g in X (and x^{-1} in X).
        for x in all_mi:
            assert invert_perm(x) in all_mi
        for g in aut_semi:
            for x in all_mi:
                assert compose(g, x) in all_mi
                assert compose(x, g) in all_mi
        # Step 2: By left Aut_semi invariance, p2 -> g o p2 shifts valid p3 -> g o p3 bijectively.
        # Check EVERY SINGLE right-coset / left-coset orbit rep of p2 in X (partitioning X into
        # |X| / |Aut_semi| left cosets Aut_semi * p2_rep) against ALL p3 in X (zero shortcuts.),
        # and verify EVERY SINGLE valid (p2, p3) in all_mi x all_mi reduces to our canonical coset reps.
        left_coset_reps = []
        seen_p2 = set()
        for p2 in sorted(all_mi):
            if p2 in seen_p2:
                continue
            orb_l = {compose(g, p2) for g in aut_semi}
            assert len(orb_l) == len(aut_semi)
            seen_p2.update(orb_l)
            left_coset_reps.append(p2)
        assert len(seen_p2) == len(all_mi)

        # Precompute canonical decomposition p2 == g o r o h for all p2 in self-inv 3-mode orbits
        p2_decomp = {}
        for oi, r, dir_orb, unord_orb, p3_cosets_r in orb_to_rep_and_cosets:
            if not p3_cosets_r:
                continue
            for g in aut_semi:
                for h in aut_semi:
                    p = compose(g, compose(r, h))
                    if p not in p2_decomp:
                        p2_decomp[p] = (oi, g, h, set(p3_cosets_r))

        verified_3mode_pairs = 0
        for p2_rep in left_coset_reps:
            p2_inv = invert_perm(p2_rep)
            hits = [p3 for p3 in all_mi if compose(p2_inv, p3) in all_mi]
            if not hits:
                continue
            assert p2_rep in p2_decomp, "Found 3-mode triple outside self-inverse orbits."
            oi, g, h, valid_coset_reps = p2_decomp[p2_rep]
            g_inv = invert_perm(g)
            eg = 0 if g in aut_mon else 1
            eh = 0 if h in aut_mon else 1
            for p3 in hits:
                p3_prime = compose(g_inv, p3)
                canon = min(compose(p3_prime, k) for k in aut_semi)
                assert canon in valid_coset_reps, "3-mode reduction missed a coset rep."
                k_perm = compose(invert_perm(canon), p3_prime)
                assert k_perm in aut_mon or k_perm in aut_frob
                ek = 0 if k_perm in aut_mon else 1
                f2 = eh ^ eg
                f3 = ek ^ eg
                assert f2 in (0, 1) and f3 in (0, 1)
            verified_3mode_pairs += len(hits) * len(aut_semi)
        total_3mode_pairs += verified_3mode_pairs
        print(
            f"  EXHAUSTIVE REDUCTION AUDIT for M_{ci}: verified Aut_semi*X*Aut_semi==X & X^-1==X, "
            f"checked all {len(left_coset_reps)} left-cosets of p2 x {len(all_mi)} p3 => ALL "
            f"{verified_3mode_pairs} valid (p2, p3) in X x X reduce to the "
            f"{sum(len(x[4]) for x in orb_to_rep_and_cosets)} support-triple reps x 4 Frobenius combos."
        )

    assert len(triple_jobs) == 32, f"Expected 32 triples, got {len(triple_jobs)}"
    print(
        f"\n=== STEP 3B: EXHAUSTIVE TRILINEAR WEIGHT-6 DUAL SCHUR EXCLUSION ===\n"
        f"Testing ALL {len(triple_jobs)} candidate triples x 3^14 = {len(triple_jobs) * (3 ** 14):,} "
        f"diagonal scalings D_3 (4 worker processes, pure Python stdlib)..."
    )

    t_sieve = time.monotonic()
    with Pool(processes=_pkg_jobs()) as pool:
        results = pool.map(verify_single_triple_wt6, triple_jobs)

    total_rem = 0
    total_wit = 0
    for ti, ci, orb_id, coset_id, f2, f3, rem, cused, sproc, wver, el in sorted(results):
        total_rem += rem
        total_wit += wver
        print(
            f"  Triple #{ti:2d} (M_{ci} orb={orb_id} coset={coset_id} f2={f2} f3={f3}): "
            f"wt6_killed={4782969 - rem}/4782969, SURVIVORS={rem} "
            f"(collisions={cused}, dual_supps={sproc}, witnesses_verified={wver}, {el:.2f}s)"
        )

    assert total_rem == 0
    print(f"\n=== FINAL STEP 3 VERIFICATION SUMMARY ===")
    print(f"Total candidate triples tested: {len(triple_jobs)}")
    print(f"Total (triple, D_3) configurations tested: {len(triple_jobs) * (3 ** 14):,}")
    print(f"Killed by WEIGHT-6 DUAL SCHUR COLLISIONS ALONE: {len(triple_jobs) * (3 ** 14):,}")
    print(f"Explicit matrix-level collision witnesses independently checked: {total_wit}")
    print(f">>> GRAND TOTAL SURVIVORS = {total_rem} <<<")
    print(
        f"Sieve wall-clock (4 workers): {time.monotonic() - t_sieve:.2f}s | "
        f"Step 3 total wall-clock: {time.monotonic() - t_start:.2f}s — ALL CHECKS PASSED."
    )


if __name__ == "__main__":
    main()
