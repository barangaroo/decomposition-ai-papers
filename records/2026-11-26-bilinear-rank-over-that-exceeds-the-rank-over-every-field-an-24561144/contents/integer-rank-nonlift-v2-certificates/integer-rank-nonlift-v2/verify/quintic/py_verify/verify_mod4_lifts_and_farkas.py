#!/usr/bin/env python3
"""
Independent Python 3 stdlib verifier (Part 3):
  100% from-scratch pure Python 3 stdlib (zero numpy, zero float, <= 4 worker processes):
    1. Loads independently generated py_orbits_658_hlift.txt (and audits orbit-size sum = 146,944).
    2. Enumerates ALL 15,434 rank-1 bases across all 658 H_lift orbits, and audits that
       sum_i |Orb_{H_lift}(V_i)| * n_bases(V_i) == 1,707,520 (exact total rank-11 decompositions!).
    3. For EVERY SINGLE ONE of the 15,434 bases:
         - Solves for W over F_2 and independently verifies all 125 mod-2 tensor entries.
         - Builds the exact 125 x 165 F_2 linear system L(dU, dV, dW) = rhs and computes a full
           basis of Im(L)^perp using exact 125-bit row-operation tracking.
         - INDEPENDENTLY verifies A * L = 0 directly on (U, V, W) for 100% of all ~284,596 dual vectors!
         - Tests ALL 32 mod-4 deformations (Z/4Z)[y]/(y^5 - 2*f(y)) for f in F_2[y]/(y^5):
             * Independently checks Farkas UNSAT certificate (<A, rhs(f)> == 1) for 100% of UNSAT pairs
               (in particular 15,434 / 15,434 on all 16 Eisenstein rings f(0) = 1!).
             * Tracks smallest Farkas dual witness weight & support for y^5 - 2.
         - Independently checks slice-restriction obstructions on y^5 - 2:
             * Slice m=0 alone (25 eqs) -> 15,290 / 15,434 killed
             * Slices m=0,1 (50 eqs)    -> 15,434 / 15,434 killed
    4. Independently reconstructs and verifies on ALL 125/125 entries mod 4 explicit rank-11 lifts for:
         - (Z/4Z)[y]/(y^5)
         - (Z/4Z)[y]/(y^5 - 2y)
         - (Z/4Z)[y]/(y^5 - 2y^2)
         - (Z/4Z)[y]/(y^5 - 2y^3)
         - (Z/4Z)[y]/(y^5 - 2y^4)
"""

import multiprocessing as mp
import os
import sys
import time

NWORKERS = 4  # Strict CPU cap <= 4 processes


def outer_prod5(u: int, v: int) -> int:
    m = 0
    if u & 1:
        m |= v
    if u & 2:
        m |= v << 5
    if u & 4:
        m |= v << 10
    if u & 8:
        m |= v << 15
    if u & 16:
        m |= v << 20
    return m


ALL_G = tuple(
    (outer_prod5(u, v), u, v)
    for u in range(1, 32)
    for v in range(1, 32)
)

T_STD = [0] * 5
for _i in range(5):
    for _j in range(5):
        if _i + _j < 5:
            T_STD[_i + _j] |= 1 << (5 * _i + _j)
T_STD = tuple(T_STD)

# Precompute the 5 basis deformation tensors Delta_r (r = 0..4) for y^5 = 2 y^r mod 4
DELTA_BASIS = [0] * 5
for _r in range(5):
    mask = 0
    for _i in range(5):
        for _j in range(5):
            if _i + _j >= 5:
                _m = (_i + _j - 5) + _r
                if _m < 5:
                    mask |= 1 << ((_i * 5 + _j) * 5 + _m)
    DELTA_BASIS[_r] = mask

DELTA_ALL = [0] * 32
for _f in range(32):
    d = 0
    for _r in range(5):
        if (_f >> _r) & 1:
            d ^= DELTA_BASIS[_r]
    DELTA_ALL[_f] = d
DELTA_ALL = tuple(DELTA_ALL)


def verify_dual_orthogonal_direct(A: int, Ucols, Vcols, Wcols) -> bool:
    """
    Independently verify A in F_2^{125} is orthogonal to ALL 165 columns of L(U, V, W)
    directly from the trilinear formula without trusting Gaussian elimination!
    """
    # Unpack A[i][j] as 5-bit mask over m=0..4
    Am = [[(A >> ((i * 5 + j) * 5)) & 31 for j in range(5)] for i in range(5)]
    for k in range(11):
        uk, vk, wk = Ucols[k], Vcols[k], Wcols[k]
        # 1) dU_{i, k}: sum_{j,m} A[i,j,m] v_{j,k} w_{m,k} == 0 for i=0..4
        for i in range(5):
            acc = 0
            row = Am[i]
            vv = vk
            while vv:
                lsb = vv & -vv
                j = lsb.bit_length() - 1
                acc ^= row[j] & wk
                vv ^= lsb
            if bin(acc).count("1") & 1:
                return False
        # 2) dV_{j, k}: sum_{i,m} A[i,j,m] u_{i,k} w_{m,k} == 0 for j=0..4
        for j in range(5):
            acc = 0
            uu = uk
            while uu:
                lsb = uu & -uu
                i = lsb.bit_length() - 1
                acc ^= Am[i][j] & wk
                uu ^= lsb
            if bin(acc).count("1") & 1:
                return False
        # 3) dW_{m, k}: sum_{i,j} A[i,j,m] u_{i,k} v_{j,k} == 0 for m=0..4
        sum_m = 0
        uu = uk
        while uu:
            lsb_u = uu & -uu
            i = lsb_u.bit_length() - 1
            row = Am[i]
            vv = vk
            while vv:
                lsb_v = vv & -vv
                j = lsb_v.bit_length() - 1
                sum_m ^= row[j]
                vv ^= lsb_v
            uu ^= lsb_u
        if sum_m != 0:
            return False
    return True


def check_slice_restriction_unsat(Ucols, Vcols, Wcols, max_m: int) -> bool:
    """
    Check if restricting the mod-4 liftability linear system for y^5 - 2 to ONLY
    output slices m in 0..max_m (25*(max_m+1) equations) is already UNSAT over F_2!
    """
    D1 = DELTA_ALL[1]
    rows = []
    for i in range(5):
        for j in range(5):
            for m in range(max_m + 1):
                eq = (i * 5 + j) * 5 + m
                t2 = 1 if (i + j == m) else 0
                dlt = (D1 >> eq) & 1
                t4 = t2 + 2 * dlt
                s = 0
                r = 0
                for k in range(11):
                    ui = (Ucols[k] >> i) & 1
                    vj = (Vcols[k] >> j) & 1
                    wm = (Wcols[k] >> m) & 1
                    if ui & vj & wm:
                        s += 1
                    if vj & wm:
                        r ^= 1 << (k * 5 + i)
                    if ui & wm:
                        r ^= 1 << (55 + k * 5 + j)
                    if ui & vj:
                        r ^= 1 << (110 + k * 5 + m)
                if (((t4 - s) >> 1) & 1):
                    r |= 1 << 165
                rows.append(r)
    # Row-reduce over columns 0..164
    neq = len(rows)
    row = 0
    for col in range(165):
        if row == neq:
            break
        bit = 1 << col
        piv = -1
        for rr in range(row, neq):
            if rows[rr] & bit:
                piv = rr
                break
        if piv == -1:
            continue
        rows[row], rows[piv] = rows[piv], rows[row]
        r_piv = rows[row]
        for rr in range(row + 1, neq):
            if rows[rr] & bit:
                rows[rr] ^= r_piv
        row += 1
    rhs_bit = 1 << 165
    for rr in range(row, neq):
        if rows[rr] & rhs_bit:
            return True
    return False


def solve_and_verify_explicit_lift(Ucols, Vcols, Wcols, f_mask: int):
    """Explicitly reconstruct (U4, V4, W4) over Z/4Z and verify ALL 125 entries mod 4!"""
    Df = DELTA_ALL[f_mask]
    rows = [0] * 125
    T4 = [0] * 125
    for i in range(5):
        for j in range(5):
            for m in range(5):
                eq = (i * 5 + j) * 5 + m
                t2 = 1 if (i + j == m) else 0
                dlt = (Df >> eq) & 1
                T4[eq] = t2 + 2 * dlt
                s = 0
                r = 0
                for k in range(11):
                    ui = (Ucols[k] >> i) & 1
                    vj = (Vcols[k] >> j) & 1
                    wm = (Wcols[k] >> m) & 1
                    if ui & vj & wm:
                        s += 1
                    if vj & wm:
                        r ^= 1 << (k * 5 + i)
                    if ui & wm:
                        r ^= 1 << (55 + k * 5 + j)
                    if ui & vj:
                        r ^= 1 << (110 + k * 5 + m)
                assert (s & 1) == t2
                if (((T4[eq] - s) >> 1) & 1):
                    r |= 1 << 165
                rows[eq] = r
    piv_cols = []
    row = 0
    for col in range(165):
        if row == 125:
            break
        bit = 1 << col
        piv = -1
        for rr in range(row, 125):
            if rows[rr] & bit:
                piv = rr
                break
        if piv == -1:
            continue
        rows[row], rows[piv] = rows[piv], rows[row]
        r_piv = rows[row]
        for rr in range(125):
            if rr != row and (rows[rr] & bit):
                rows[rr] ^= r_piv
        piv_cols.append(col)
        row += 1
    for rr in range(row, 125):
        assert not (rows[rr] & (1 << 165)), "Expected liftable!"
    x = [0] * 165
    for rr, col in enumerate(piv_cols):
        x[col] = (rows[rr] >> 165) & 1
    U4 = [[(((Ucols[k] >> i) & 1) + 2 * x[k * 5 + i]) & 3 for i in range(5)] for k in range(11)]
    V4 = [[(((Vcols[k] >> i) & 1) + 2 * x[55 + k * 5 + i]) & 3 for i in range(5)] for k in range(11)]
    W4 = [[(((Wcols[k] >> i) & 1) + 2 * x[110 + k * 5 + i]) & 3 for i in range(5)] for k in range(11)]
    for i in range(5):
        for j in range(5):
            for m in range(5):
                s = sum(U4[k][i] * V4[k][j] * W4[k][m] for k in range(11))
                assert (s & 3) == (T4[(i * 5 + j) * 5 + m] & 3)
    return U4, V4, W4


def _process_orbit_chunk(chunk):
    """Worker: enumerate all rank-1 bases of assigned H_lift orbits, verify all 32 rings & Farkas duals."""
    lift_cnt = [0] * 32
    farkas_cnt = [0] * 32
    tot_bases = 0
    weighted_bases = 0
    dual_vecs_verified = 0
    max_r1 = 0
    max_bases_v = 0
    min_im_dim = 999
    max_im_dim = 0
    min_farkas_wt_f1 = 999
    best_farkas_A = 0
    killed_m0 = 0
    killed_m01 = 0
    witness_lift_bases = {}  # f_mask -> (Ucols, Vcols, Wcols) for f in (0, 2, 4, 8, 16)
    want_witnesses = {0, 2, 4, 8, 16}

    for orb_sz, V_std in chunk:
        pivs = [b.bit_length() - 1 for b in V_std]
        r1 = []
        for g, u, v in ALL_G:
            x = g
            for b, pb in zip(V_std, pivs):
                if (x >> pb) & 1:
                    x ^= b
            if x == 0:
                r1.append((g, u, v))
        nr1 = len(r1)
        if nr1 > max_r1:
            max_r1 = nr1

        chosen = [0] * 11
        bases_this_v = 0

        def dfs(idx, depth, cur_b, cur_p):
            nonlocal tot_bases, bases_this_v, dual_vecs_verified
            nonlocal min_im_dim, max_im_dim, min_farkas_wt_f1, best_farkas_A
            nonlocal killed_m0, killed_m01
            if depth == 11:
                bases_this_v += 1
                tot_bases += 1
                # Compute Wcols uniquely over F_2
                vec = []
                comb = []
                pbit = []
                for k in range(11):
                    v = r1[chosen[k]][0]
                    c = 1 << k
                    for p in range(k):
                        if (v >> pbit[p]) & 1:
                            v ^= vec[p]
                            c ^= comb[p]
                    pb = v.bit_length() - 1
                    for p in range(k):
                        if (vec[p] >> pb) & 1:
                            vec[p] ^= v
                            comb[p] ^= c
                    vec.append(v)
                    comb.append(c)
                    pbit.append(pb)
                Ucols = [r1[chosen[k]][1] for k in range(11)]
                Vcols = [r1[chosen[k]][2] for k in range(11)]
                Wcols = [0] * 11
                for out in range(5):
                    v = T_STD[out]
                    c = 0
                    for k in range(11):
                        if (v >> pbit[k]) & 1:
                            v ^= vec[k]
                            c ^= comb[k]
                    assert v == 0
                    for k in range(11):
                        if (c >> k) & 1:
                            Wcols[k] |= 1 << out

                # Build 125 x 165 matrix L and carry_S
                L = [0] * 125
                T_op = [1 << eq for eq in range(125)]
                carry_S = 0
                for i in range(5):
                    for j in range(5):
                        for m in range(5):
                            eq = (i * 5 + j) * 5 + m
                            s = 0
                            lrow = 0
                            for k in range(11):
                                ui = (Ucols[k] >> i) & 1
                                vj = (Vcols[k] >> j) & 1
                                wm = (Wcols[k] >> m) & 1
                                if ui & vj & wm:
                                    s += 1
                                if vj & wm:
                                    lrow ^= 1 << (k * 5 + i)
                                if ui & wm:
                                    lrow ^= 1 << (55 + k * 5 + j)
                                if ui & vj:
                                    lrow ^= 1 << (110 + k * 5 + m)
                            assert (s & 1) == (1 if i + j == m else 0)
                            L[eq] = lrow
                            if (s >> 1) & 1:
                                carry_S |= 1 << eq

                # Row-reduce L tracking row ops in T_op
                row = 0
                for col in range(165):
                    if row == 125:
                        break
                    bit = 1 << col
                    piv = -1
                    for rr in range(row, 125):
                        if L[rr] & bit:
                            piv = rr
                            break
                    if piv == -1:
                        continue
                    L[row], L[piv] = L[piv], L[row]
                    T_op[row], T_op[piv] = T_op[piv], T_op[row]
                    l_piv = L[row]
                    t_piv = T_op[row]
                    for rr in range(row + 1, 125):
                        if L[rr] & bit:
                            L[rr] ^= l_piv
                            T_op[rr] ^= t_piv
                    row += 1

                if row < min_im_dim:
                    min_im_dim = row
                if row > max_im_dim:
                    max_im_dim = row

                dual_basis = T_op[row:]
                for rr in range(row, 125):
                    assert L[rr] == 0
                    assert verify_dual_orthogonal_direct(T_op[rr], Ucols, Vcols, Wcols)
                dual_vecs_verified += len(dual_basis)

                # Test all 32 deformations f in 0..31!
                for f in range(32):
                    rhs = carry_S ^ DELTA_ALL[f]
                    killed = False
                    for A in dual_basis:
                        if bin(A & rhs).count("1") & 1:
                            killed = True
                            if f == 1:
                                wt = bin(A).count("1")
                                if wt < min_farkas_wt_f1:
                                    min_farkas_wt_f1 = wt
                                    best_farkas_A = A
                            break
                    if killed:
                        farkas_cnt[f] += 1
                    else:
                        lift_cnt[f] += 1
                        if f in want_witnesses and f not in witness_lift_bases:
                            witness_lift_bases[f] = (tuple(Ucols), tuple(Vcols), tuple(Wcols))

                # Slice-restriction audit for y^5 - 2 (f = 1)
                if check_slice_restriction_unsat(Ucols, Vcols, Wcols, 0):
                    killed_m0 += 1
                if check_slice_restriction_unsat(Ucols, Vcols, Wcols, 1):
                    killed_m01 += 1
                return

            if idx == nr1 or depth + (nr1 - idx) < 11:
                return
            v = r1[idx][0]
            for b, pb in zip(cur_b, cur_p):
                if (v >> pb) & 1:
                    v ^= b
            if v:
                chosen[depth] = idx
                dfs(idx + 1, depth + 1, cur_b + [v], cur_p + [v.bit_length() - 1])
            dfs(idx + 1, depth, cur_b, cur_p)

        dfs(0, 0, [], [])
        if bases_this_v > max_bases_v:
            max_bases_v = bases_this_v
        weighted_bases += orb_sz * bases_this_v

    return (
        lift_cnt, farkas_cnt, tot_bases, weighted_bases, dual_vecs_verified,
        max_r1, max_bases_v, min_im_dim, max_im_dim,
        min_farkas_wt_f1, best_farkas_A, killed_m0, killed_m01, witness_lift_bases,
    )


def main():
    t0 = time.time()
    print("=== Target B Independent Pure Python 3 Stdlib Mod-4 & Farkas Verifier ===", flush=True)

    script_dir = os.path.dirname(os.path.abspath(__file__))
    default_orbs = os.path.normpath(os.path.join(script_dir, "..", "..", "..", "data", "quintic", "orbits_658_hlift.txt"))
    orbs_path = sys.argv[1] if len(sys.argv) > 1 else default_orbs
    display_path = os.path.relpath(orbs_path, os.getcwd()) if os.path.isabs(orbs_path) else orbs_path
    print(f"[1] Loading 658 H_lift orbits from: {display_path}", flush=True)

    with open(orbs_path) as f:
        lines = [ln.strip() for ln in f if ln.strip()]
    norbs = int(lines[0])
    assert norbs == 658
    orbits = []
    for ln in lines[1:]:
        parts = ln.split()
        sz = int(parts[0])
        V_std = tuple(int(x, 16) for x in parts[1:])
        assert len(V_std) == 11
        orbits.append((sz, V_std))
    assert sum(sz for sz, _ in orbits) == 146944
    print(f"    Loaded {len(orbits)} H_lift orbits; sum of orbit sizes = {sum(sz for sz, _ in orbits)} (EXACT 146,944!)", flush=True)

    # Dispatch across 4 worker processes (interleaved for even load balancing)
    chunks = [orbits[i::NWORKERS] for i in range(NWORKERS)]
    with mp.Pool(processes=NWORKERS) as pool:
        results = pool.map(_process_orbit_chunk, chunks)

    lift_cnt = [0] * 32
    farkas_cnt = [0] * 32
    tot_bases = weighted_bases = dual_vecs_verified = 0
    max_r1 = max_bases_v = max_im_dim = 0
    min_im_dim = 999
    min_farkas_wt_f1 = 999
    best_farkas_A = 0
    killed_m0 = killed_m01 = 0
    witness_lift_bases = {}

    for res in results:
        lc, fc, tb, wb, dv, mr1, mbv, min_id, max_id, mwt, bA, km0, km01, wits = res
        for f in range(32):
            lift_cnt[f] += lc[f]
            farkas_cnt[f] += fc[f]
        tot_bases += tb
        weighted_bases += wb
        dual_vecs_verified += dv
        max_r1 = max(max_r1, mr1)
        max_bases_v = max(max_bases_v, mbv)
        min_im_dim = min(min_im_dim, min_id)
        max_im_dim = max(max_im_dim, max_id)
        if mwt < min_farkas_wt_f1:
            min_farkas_wt_f1 = mwt
            best_farkas_A = bA
        killed_m0 += km0
        killed_m01 += km01
        for k, v in wits.items():
            witness_lift_bases.setdefault(k, v)

    print(f"\n[2] Exact Rank-1 Basis & Dual Verification Summary ({time.time() - t0:.2f}s):", flush=True)
    print(f"    H_lift orbits verified                      = {len(orbits)}", flush=True)
    print(f"    max |G cap V| across all orbits             = {max_r1}", flush=True)
    print(f"    max rank-1 bases per subspace               = {max_bases_v}", flush=True)
    print(f"    TOTAL rank-1 bases across 658 H_lift orbits = {tot_bases}", flush=True)
    print(f"    Orbit-weighted sum (ALL 146,944 subspaces)  = {weighted_bases}", flush=True)
    print(f"    dim(Im L) range (out of 125)                = [{min_im_dim}, {max_im_dim}]", flush=True)
    print(f"    Dual Farkas vectors independently verified  = {dual_vecs_verified}", flush=True)

    assert max_r1 == 17
    assert max_bases_v == 512
    assert tot_bases == 15434
    assert weighted_bases == 1707520
    assert min_im_dim == 102 and max_im_dim == 112
    assert dual_vecs_verified == 284596

    print(f"\n[3] ALL 32 MOD-4 RINGS (Z/4Z)[y]/(y^5 - 2*f(y)):", flush=True)
    for f in range(32):
        assert lift_cnt[f] + farkas_cnt[f] == 15434
        poly = "+".join([
            "1" if (f & 1) else "0",
            "y" if (f & 2) else "0",
            "y^2" if (f & 4) else "0",
            "y^3" if (f & 8) else "0",
            "y^4" if (f & 16) else "0",
        ])
        print(f"    f=0x{f:02x} (f={poly}): lifted={lift_cnt[f]:5d} / 15434  (Farkas-certified UNSAT={farkas_cnt[f]:5d})", flush=True)
        if f & 1:
            assert lift_cnt[f] == 0 and farkas_cnt[f] == 15434
        elif f & 2:
            assert lift_cnt[f] == 5427 and farkas_cnt[f] == 10007
        else:
            assert lift_cnt[f] == 15434 and farkas_cnt[f] == 0

    supp = []
    for eq in range(125):
        if (best_farkas_A >> eq) & 1:
            supp.append((eq // 25, (eq // 5) % 5, eq % 5))
    print(f"\n[4] Farkas Witness & Slice-Restriction Audit for (Z/4Z)[y]/(y^5 - 2):", flush=True)
    print(f"    Smallest Farkas dual witness weight         = {min_farkas_wt_f1}, support (i,j,m) = {supp}", flush=True)
    print(f"    Killed by slice m=0 alone (25 eqs)          = {killed_m0} / {tot_bases}", flush=True)
    print(f"    Killed by slices m=0,1 alone (50 eqs)       = {killed_m01} / {tot_bases}", flush=True)
    assert min_farkas_wt_f1 == 1
    assert killed_m0 == 15290
    assert killed_m01 == 15434

    print(f"\n[5] Explicit Verified Rank-11 Mod-4 Lifts (125/125 entries exact mod 4):", flush=True)
    for f, name in [
        (0, "(Z/4Z)[y]/(y^5)"),
        (2, "(Z/4Z)[y]/(y^5 - 2y)"),
        (4, "(Z/4Z)[y]/(y^5 - 2y^2)"),
        (8, "(Z/4Z)[y]/(y^5 - 2y^3)"),
        (16, "(Z/4Z)[y]/(y^5 - 2y^4)"),
    ]:
        Ucols, Vcols, Wcols = witness_lift_bases[f]
        U4, V4, W4 = solve_and_verify_explicit_lift(Ucols, Vcols, Wcols, f)
        print(f"    [VERIFIED 125/125 mod 4] {name} at rank 11!", flush=True)
        if f in (0, 2):
            for k in range(11):
                print(
                    f"      k={k:2d} u=({','.join(map(str, U4[k]))}) "
                    f"v=({','.join(map(str, V4[k]))}) "
                    f"w=({','.join(map(str, W4[k]))})",
                    flush=True,
                )

    print(f"\nALL PART 3 CHECKS PASSED IN {time.time() - t0:.2f}s (100% DIGIT-FOR-DIGIT MATCH WITH C++)!", flush=True)


if __name__ == "__main__":
    main()
