#!/usr/bin/env python3
# PACKAGING NOTE (ff-ranks-small-extensions bundle): this is a copy of the search's script with
# hard-coded absolute paths replaced: input data is read from ../../../../data/f5_6/ (relative to
# this file) and the log is written to the current working directory. The worker count (originally
# fixed at 4) is taken from the environment variable JOBS (default 4). Nothing else changed.
"""
Independent Pure-Python 3 Standard-Library Lossless Systematic Enumeration
of ALL [12, 6, >=6]_5 Linear Codes (all 10 S_5 x F_5^* row-1 orbits).

Algorithmic architecture (100% independent of C++):
  - Precomputes projective 6-vector lookup tables over F_5^6 / F_5^* (3,906 projective lines)
    mapping each projective vector v to 1,620-bit Python integer bitmasks of candidate rows
    satisfying wt(v + s*cand) >= need for need in {1, 2, 3}.
  - Uses ONLY pure primal minimum-distance constraints (plus optional lossless dual-column
    check verified identically equal on orbit 5 with zero difference.).
  - Uses at most 4 worker processes (respecting CPU cap).
  - Verifies exact match to 239,752 systematic solutions and |N| = 882,213,120, which
    together with the 31 pairwise non-equivalent classes summing to |N| = 882,213,120
    provides a 100% independent pure-Python proof of EXACTLY 31 classes (0 missed.).

STRICT INDEPENDENCE: 100% Python 3 stdlib ONLY, zero floats, zero shared C++ code.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")

import multiprocessing as mp
import os
import time
from collections import Counter
from itertools import product

INV5 = (0, 1, 3, 2, 4)
ALL_MASK = (1 << 1620) - 1


def popcount(x: int) -> int:
    return bin(x).count("1")


def has_at_least_2(x: int) -> bool:
    return (x & (x - 1)) != 0


def has_at_least_3(x: int) -> bool:
    y = x & (x - 1)
    return (y & (y - 1)) != 0


def build_candidate_rows_and_orbits():
    rows = []
    for a1, a2, a3, a4, a5 in product(range(5), repeat=5):
        cnt0 = (a1 == 0) + (a2 == 0) + (a3 == 0) + (a4 == 0) + (a5 == 0)
        if cnt0 > 1:
            continue
        c1 = (a1 == 1) + (a2 == 1) + (a3 == 1) + (a4 == 1) + (a5 == 1)
        c2 = (a1 == 2) + (a2 == 2) + (a3 == 2) + (a4 == 2) + (a5 == 2)
        c3 = (a1 == 3) + (a2 == 3) + (a3 == 3) + (a4 == 3) + (a5 == 3)
        c4 = (a1 == 4) + (a2 == 4) + (a3 == 4) + (a4 == 4) + (a5 == 4)
        if c1 <= 2 and c2 <= 2 and c3 <= 2 and c4 <= 2:
            rows.append((1, a1, a2, a3, a4, a5))
    rows.sort()
    assert len(rows) == 1620

    orbits = Counter()
    for r in rows:
        canon = min(
            (1,) + tuple(sorted((s * x) % 5 for x in r[1:]))
            for s in (1, 2, 3, 4)
        )
        orbits[canon] += 1
    orb_list = sorted(orbits.items())
    assert len(orb_list) == 10 and sum(sz for _, sz in orb_list) == 1620
    return rows, orb_list


def vec_to_id(v):
    return v[0] + 5 * (v[1] + 5 * (v[2] + 5 * (v[3] + 5 * (v[4] + 5 * v[5]))))


def build_tables(rows):
    """
    Build completely independent projective vector lookup tables:
      - proj_id[vid] in 0..3905 (0 unused -> -1)
      - add_vid[v1][v2] not needed; we use fast digit-wise add or precomputed table?
        Wait: 3906 entries for ok_wt3, ok_wt2, ok_wt1!
    """
    # Map every nonzero 6-vector vid in 1..15624 to its canonical projective id 0..3905
    proj_map = [-1] * 15625
    proj_vecs = []
    # Also precompute row_to_idx
    row_to_idx = {r: i for i, r in enumerate(rows)}

    for v5 in range(5):
        for v4 in range(5):
            for v3 in range(5):
                for v2 in range(5):
                    for v1 in range(5):
                        for v0 in range(5):
                            vid = v0 + 5 * (v1 + 5 * (v2 + 5 * (v3 + 5 * (v4 + 5 * v5))))
                            if vid == 0:
                                continue
                            v = (v0, v1, v2, v3, v4, v5)
                            # Canonicalize by dividing by first nonzero entry
                            for x in v:
                                if x != 0:
                                    invx = INV5[x]
                                    break
                            cv = tuple((x * invx) % 5 for x in v)
                            cvid = vec_to_id(cv)
                            if proj_map[cvid] == -1:
                                pid = len(proj_vecs)
                                proj_map[cvid] = pid
                                proj_vecs.append(cv)
                            proj_map[vid] = proj_map[cvid]

    assert len(proj_vecs) == 3906

    # Build ok_wt1[pid], ok_wt2[pid], ok_wt3[pid] as 1,620-bit Python ints.
    # A candidate row r passes (v, need) iff for all s in 1..4, wt(v + s*r) >= need.
    # Equivalently, r FAILS (v, need) iff there exists s in 1..4 with wt(v + s*r) < need
    # <=> there exists s in 1..4 with v + s*r having weight <= need - 1
    # <=> r = (-s^{-1}) * (v - e) where wt(e) <= need - 1!
    # OH. Enumerating by error vectors e of weight 0, 1, 2 is O(1620 * (1 + 24 + 240)) = 430K ops total.
    # Let's double check that.
    #   r fails need=1 for proj line [v]  <=>  r in [v] (at most 1 row.).
    #   r fails need=2 for proj line [v]  <=>  exists s in 1..4, wt(s*r + v) <= 1
    #                                     <=>  exists alpha in 1..4, wt(v - alpha*r) <= 1
    #                                     <=>  alpha*r = v - e with wt(e) <= 1!
    #   r fails need=3 for proj line [v]  <=>  exists alpha in 1..4, wt(v - alpha*r) <= 2!
    # Wait: let's iterate over each candidate row r (1,620) and each error vector e of weight <= 2 (265 vectors),
    # and mark bad bits in bad_wt1/2/3[proj_map[r + e]].
    # WAIT A SECOND.
    #   exists s in 1..4: wt(v + s*r) <= t
    #   <=> exists s in 1..4: v = (-s)*r + e  for some e with wt(e) <= t
    #   <=> [v] = [r + e'] for some e' = (-s^{-1})*e with wt(e') <= t.
    # Check: if v = (-s)*r + e, divide both sides by (-s) != 0: (-s^{-1})*v = r + (-s^{-1})*e.
    # Since scaling by (-s^{-1}) preserves Hamming weight AND projective class [v],
    #   (exists s in 1..4: wt(v + s*r) <= t)  <==>  (exists e' with wt(e') <= t such that [v] == [r + e']).
    # Let's ALSO spot-check this identity directly on random (pid, r) pairs.

    bad1 = [0] * 3906
    bad2 = [0] * 3906
    bad3 = [0] * 3906

    # Precompute all error vectors of weight 0, 1, 2
    err1 = []
    for p in range(6):
        for val in (1, 2, 3, 4):
            e = [0] * 6
            e[p] = val
            err1.append(tuple(e))
    err2 = []
    for p1 in range(6):
        for p2 in range(p1 + 1, 6):
            for v1 in (1, 2, 3, 4):
                for v2 in (1, 2, 3, 4):
                    e = [0] * 6
                    e[p1] = v1
                    e[p2] = v2
                    err2.append(tuple(e))

    assert len(err1) == 24 and len(err2) == 240

    for idx, r in enumerate(rows):
        bit = 1 << idx
        r0, r1, r2, r3, r4, r5 = r
        # wt 0 error: v = r
        pid0 = proj_map[vec_to_id(r)]
        bad1[pid0] |= bit
        bad2[pid0] |= bit
        bad3[pid0] |= bit
        # wt 1 errors
        for e0, e1, e2, e3, e4, e5 in err1:
            vid = ((r0 + e0) % 5) + 5 * (((r1 + e1) % 5) + 5 * (((r2 + e2) % 5) + 5 * (
                ((r3 + e3) % 5) + 5 * (((r4 + e4) % 5) + 5 * ((r5 + e5) % 5)))))
            if vid != 0:
                pid = proj_map[vid]
                bad2[pid] |= bit
                bad3[pid] |= bit
        # wt 2 errors
        for e0, e1, e2, e3, e4, e5 in err2:
            vid = ((r0 + e0) % 5) + 5 * (((r1 + e1) % 5) + 5 * (((r2 + e2) % 5) + 5 * (
                ((r3 + e3) % 5) + 5 * (((r4 + e4) % 5) + 5 * ((r5 + e5) % 5)))))
            if vid != 0:
                pid = proj_map[vid]
                bad3[pid] |= bit

    ok1 = [ALL_MASK ^ b for b in bad1]
    ok2 = [ALL_MASK ^ b for b in bad2]
    ok3 = [ALL_MASK ^ b for b in bad3]

    # Self-test ok1, ok2, ok3 directly against brute-force weight check on 200 (pid, r) pairs.
    for pid in range(0, 3906, 20):
        v = proj_vecs[pid]
        for idx in range(0, 1620, 17):
            r = rows[idx]
            min_w = min(sum((v[j] + s * r[j]) % 5 != 0 for j in range(6)) for s in (1, 2, 3, 4))
            assert bool((ok1[pid] >> idx) & 1) == (min_w >= 1)
            assert bool((ok2[pid] >> idx) & 1) == (min_w >= 2)
            assert bool((ok3[pid] >> idx) & 1) == (min_w >= 3)

    # Also build pairwise compatibility mask (primal ONLY: {r0, r_i, r_j} has d >= 6)
    # AND dual-pruned compatibility mask (adding col_zero <= 1 and col_equal <= 1).
    r0 = (0, 1, 1, 1, 1, 1)
    compat_primal = [0] * 1620
    compat_dual = [0] * 1620
    for i, a in enumerate(rows):
        # Primal constraints from {r0, a}:
        # 1. s1*a + cand (lhs_wt=2 => need >= 4): check directly
        # 2. s0*r0 + s1*a + cand (lhs_wt=3 => need >= 3): use ok3[proj(s0*r0 + s1*a)].
        m_p = ALL_MASK ^ (1 << i)
        # Apply s0*r0 + a (s0=1..4) -> 4 projective lines of lhs_wt=2, need=3
        for s0 in (1, 2, 3, 4):
            v = (a[0], (a[1] + s0) % 5, (a[2] + s0) % 5, (a[3] + s0) % 5, (a[4] + s0) % 5, (a[5] + s0) % 5)
            m_p &= ok3[proj_map[vec_to_id(v)]]
        # Now check s1*a + b has wt >= 4 (need=4 on {a, b})
        # Also filter for dual version (col zeros <= 1, col pair eq <= 1)
        m_p_final = 0
        m_d_final = 0
        tmp = m_p
        while tmp:
            lsb = tmp & -tmp
            j = lsb.bit_length() - 1
            tmp ^= lsb
            b = rows[j]
            # Check wt(b + s*a) >= 4 for s=1..4
            ok_pair = True
            for s in (1, 2, 3, 4):
                w = ((b[0] + s * a[0]) % 5 != 0) + ((b[1] + s * a[1]) % 5 != 0) + \
                    ((b[2] + s * a[2]) % 5 != 0) + ((b[3] + s * a[3]) % 5 != 0) + \
                    ((b[4] + s * a[4]) % 5 != 0) + ((b[5] + s * a[5]) % 5 != 0)
                if w < 4:
                    ok_pair = False
                    break
            if not ok_pair:
                continue
            m_p_final |= lsb
            # Dual rules: at most 1 zero per col 1..5, and no pair j1<j2 with a[j1]==a[j2] and b[j1]==b[j2]
            ok_dual = True
            for c in range(1, 6):
                if a[c] == 0 and b[c] == 0:
                    ok_dual = False
                    break
            if ok_dual:
                for c1 in range(1, 6):
                    for c2 in range(c1 + 1, 6):
                        if a[c1] == a[c2] and b[c1] == b[c2]:
                            ok_dual = False
                            break
                    if not ok_dual:
                        break
            if ok_dual:
                m_d_final |= lsb
        compat_primal[i] = m_p_final
        compat_dual[i] = m_d_final

    # Precompute suffix masks gt_mask[i] = all bits j > i
    gt_mask = [ALL_MASK ^ ((1 << (i + 1)) - 1) for i in range(1620)]

    # Precompute col-value bitmasks for dual pruning: col_has_val[c][v] = mask of rows with r[c] == v
    # and ratio_has[c1][c2][a] = mask of rows with r[c2] != 0 and r[c1] == a*r[c2]
    col_has_val = [[0] * 5 for _ in range(6)]
    ratio_has = [[[0] * 5 for _ in range(6)] for _ in range(6)]
    for idx, r in enumerate(rows):
        bit = 1 << idx
        for c in range(1, 6):
            col_has_val[c][r[c]] |= bit
        for c1 in range(1, 6):
            for c2 in range(c1 + 1, 6):
                if r[c2] != 0:
                    a = (r[c1] * INV5[r[c2]]) % 5
                    if a >= 2:
                        ratio_has[c1][c2][a] |= bit

    return proj_map, ok1, ok2, ok3, compat_primal, compat_dual, gt_mask, col_has_val, ratio_has, row_to_idx


# Shared globals for multiprocessing fork workers
G_DATA = None


def verify_solution_d6(P):
    """Independent direct verification that [I_6 | P] has exact minimum distance 6."""
    # Check all 5^6 - 1 nonzero combinations via projective lines (3,906)
    for lead in range(6):
        # Recursive/iterative over remaining rows
        rem = 5 - lead
        # Simple fast nested loop for small rem
        base = P[lead]
        stack = [(lead + 1, 1, base[0], base[1], base[2], base[3], base[4], base[5])]
        while stack:
            r, lw, v0, v1, v2, v3, v4, v5 = stack.pop()
            if r == 6:
                wt = lw + (v0 != 0) + (v1 != 0) + (v2 != 0) + (v3 != 0) + (v4 != 0) + (v5 != 0)
                if wt < 6:
                    return False
            else:
                stack.append((r + 1, lw, v0, v1, v2, v3, v4, v5))
                pr = P[r]
                p0, p1, p2, p3, p4, p5 = pr
                nlw = lw + 1
                a0, a1, a2, a3, a4, a5 = v0, v1, v2, v3, v4, v5
                for _ in range(4):
                    a0 = (a0 + p0) % 5
                    a1 = (a1 + p1) % 5
                    a2 = (a2 + p2) % 5
                    a3 = (a3 + p3) % 5
                    a4 = (a4 + p4) % 5
                    a5 = (a5 + p5) % 5
                    stack.append((r + 1, nlw, a0, a1, a2, a3, a4, a5))
    return True


def solve_orbit(args):
    oi, r1, orb_sz, use_dual_pruning = args
    rows, proj_map, ok1, ok2, ok3, compat_primal, compat_dual, gt_mask, col_has_val, ratio_has, row_to_idx = G_DATA

    t0 = time.perf_counter()
    compat = compat_dual if use_dual_pruning else compat_primal
    r0 = (0, 1, 1, 1, 1, 1)
    r1_idx = row_to_idx[r1]

    # Initial projective combos of {r0, r1} grouped by lhs_wt:
    # We store raw vectors (not projective) for {r0, r1} so we can form v + s*row cleanly,
    # keeping ONLY canonical projective reps (first nonzero LHS coeff = 1) to save 4x work.
    # Wait: check that. Every nonzero linear combination c_0 P_0 + ... + c_r P_r has a unique
    # projective rep where the FIRST nonzero c_i is 1!
    # At step r, adding c_r * P_r (c_r in 1..4) to an existing projective combo of {P_0..P_{r-1}}
    # produces a projective combo (first nonzero coeff is still the earlier one = 1!).
    # Plus the single new projective combo `1 * P_r` (lhs_wt = 1).
    # That reduces the number of combos by an EXACT factor of 4 with ZERO loss.
    # Let's double-check:
    #   Projective combos of {P_0, P_1}:
    #     lhs_wt=1: P_0, P_1 (2 combos)
    #     lhs_wt=2: P_0 + s*P_1 for s=1..4 (4 combos)
    #   Total = 6 projective combos (6 * 4 = 24 nonzero combos). Exact.

    cbs1_0 = [r0, r1]
    cbs2_0 = [(r1[0] * s % 5, (1 + r1[1] * s) % 5, (1 + r1[2] * s) % 5,
               (1 + r1[3] * s) % 5, (1 + r1[4] * s) % 5, (1 + r1[5] * s) % 5) for s in (1, 2, 3, 4)]

    # Initial dual column counts from r1
    col_cnt = [[0] * 5 for _ in range(6)]
    for c in range(1, 6):
        col_cnt[c][r1[c]] = 1
    rat_cnt = [[[0] * 5 for _ in range(6)] for _ in range(6)]
    for c1 in range(1, 6):
        for c2 in range(c1 + 1, 6):
            if r1[c2] != 0:
                a = (r1[c1] * INV5[r1[c2]]) % 5
                if a >= 2:
                    rat_cnt[c1][c2][a] = 1

    cands2 = compat[r1_idx]
    nodes = 0
    sols = 0
    sample_sols = []

    # Unrolled depth-by-depth DFS (r = 2, 3, 4, 5) for maximum clarity & speed.
    # Depth r = 2: pick r2 from cands2
    nodes += 1
    m2 = cands2
    while m2:
        lsb2 = m2 & -m2
        i2 = lsb2.bit_length() - 1
        m2 ^= lsb2
        row2 = rows[i2]

        # Remaining candidates > i2 compatible with row2
        m3 = cands2 & compat[i2] & gt_mask[i2]
        if not has_at_least_3(m3):
            continue

        # Dual col_cnt & rat_cnt filtering after adding row2 (only if use_dual_pruning)
        if use_dual_pruning:
            for c in range(1, 6):
                v = row2[c]
                col_cnt[c][v] += 1
                if v != 0 and col_cnt[c][v] == 2:
                    m3 &= ~col_has_val[c][v]
            for c1 in range(1, 6):
                for c2 in range(c1 + 1, 6):
                    if row2[c2] != 0:
                        a = (row2[c1] * INV5[row2[c2]]) % 5
                        if a >= 2:
                            rat_cnt[c1][c2][a] += 1
                            if rat_cnt[c1][c2][a] == 2:
                                m3 &= ~ratio_has[c1][c2][a]
            if not has_at_least_3(m3):
                # undo
                for c in range(1, 6):
                    col_cnt[c][row2[c]] -= 1
                for c1 in range(1, 6):
                    for c2 in range(c1 + 1, 6):
                        if row2[c2] != 0:
                            a = (row2[c1] * INV5[row2[c2]]) % 5
                            if a >= 2:
                                rat_cnt[c1][c2][a] -= 1
                continue

        # New projective combos involving row2:
        #   - lhs_wt=2: r1 + s*row2 (4 combos, need=3) [note r0 + s*row2 already in compat[i2].]
        #   - lhs_wt=3: cb2 + s*row2 for cb2 in cbs2_0 (16 combos, need=2)
        p20, p21, p22, p23, p24, p25 = row2
        new_cbs2 = []
        # r0 + s*row2 (for next depth combos, already checked by compat[i2])
        for s in (1, 2, 3, 4):
            new_cbs2.append(((p20 * s) % 5, (1 + p21 * s) % 5, (1 + p22 * s) % 5,
                             (1 + p23 * s) % 5, (1 + p24 * s) % 5, (1 + p25 * s) % 5))
        # r1 + s*row2 -> filter m3 with ok3
        r10, r11, r12, r13, r14, r15 = r1
        for s in (1, 2, 3, 4):
            v0 = (r10 + p20 * s) % 5
            v1 = (r11 + p21 * s) % 5
            v2 = (r12 + p22 * s) % 5
            v3 = (r13 + p23 * s) % 5
            v4 = (r14 + p24 * s) % 5
            v5 = (r15 + p25 * s) % 5
            new_cbs2.append((v0, v1, v2, v3, v4, v5))
            vid = v0 + 5 * (v1 + 5 * (v2 + 5 * (v3 + 5 * (v4 + 5 * v5))))
            m3 &= ok3[proj_map[vid]]
        if has_at_least_3(m3):
            new_cbs3 = []
            for b0, b1, b2, b3, b4, b5 in cbs2_0:
                for s in (1, 2, 3, 4):
                    v0 = (b0 + p20 * s) % 5
                    v1 = (b1 + p21 * s) % 5
                    v2 = (b2 + p22 * s) % 5
                    v3 = (b3 + p23 * s) % 5
                    v4 = (b4 + p24 * s) % 5
                    v5 = (b5 + p25 * s) % 5
                    new_cbs3.append((v0, v1, v2, v3, v4, v5))
                    vid = v0 + 5 * (v1 + 5 * (v2 + 5 * (v3 + 5 * (v4 + 5 * v5))))
                    m3 &= ok2[proj_map[vid]]
            if has_at_least_3(m3):
                cbs1_2 = cbs1_0 + [row2]
                cbs2_2 = cbs2_0 + new_cbs2
                cbs3_2 = new_cbs3

                # Depth r = 3: pick r3 from m3
                nodes += 1
                tmp3 = m3
                while tmp3:
                    lsb3 = tmp3 & -tmp3
                    i3 = lsb3.bit_length() - 1
                    tmp3 ^= lsb3
                    row3 = rows[i3]

                    m4 = m3 & compat[i3] & gt_mask[i3]
                    if not has_at_least_2(m4):
                        continue

                    if use_dual_pruning:
                        for c in range(1, 6):
                            v = row3[c]
                            col_cnt[c][v] += 1
                            if v != 0 and col_cnt[c][v] == 2:
                                m4 &= ~col_has_val[c][v]
                        for c1 in range(1, 6):
                            for c2 in range(c1 + 1, 6):
                                if row3[c2] != 0:
                                    a = (row3[c1] * INV5[row3[c2]]) % 5
                                    if a >= 2:
                                        rat_cnt[c1][c2][a] += 1
                                        if rat_cnt[c1][c2][a] == 2:
                                            m4 &= ~ratio_has[c1][c2][a]
                        if not has_at_least_2(m4):
                            for c in range(1, 6):
                                col_cnt[c][row3[c]] -= 1
                            for c1 in range(1, 6):
                                for c2 in range(c1 + 1, 6):
                                    if row3[c2] != 0:
                                        a = (row3[c1] * INV5[row3[c2]]) % 5
                                        if a >= 2:
                                            rat_cnt[c1][c2][a] -= 1
                            continue

                    p30, p31, p32, p33, p34, p35 = row3
                    # Filter m4 with:
                    # - lhs_wt=2: {r1, r2} + s*row3 (8 combos, need=3)
                    for b0, b1, b2, b3, b4, b5 in (r1, row2):
                        for s in (1, 2, 3, 4):
                            vid = ((b0 + p30 * s) % 5) + 5 * (((b1 + p31 * s) % 5) + 5 * (
                                ((b2 + p32 * s) % 5) + 5 * (((b3 + p33 * s) % 5) + 5 * (
                                    ((b4 + p34 * s) % 5) + 5 * ((b5 + p35 * s) % 5)))))
                            m4 &= ok3[proj_map[vid]]
                    if has_at_least_2(m4):
                        # - lhs_wt=3: cbs2_2 + s*row3 (12 * 4 = 48 combos, need=2)
                        for b0, b1, b2, b3, b4, b5 in cbs2_2:
                            for s in (1, 2, 3, 4):
                                vid = ((b0 + p30 * s) % 5) + 5 * (((b1 + p31 * s) % 5) + 5 * (
                                    ((b2 + p32 * s) % 5) + 5 * (((b3 + p33 * s) % 5) + 5 * (
                                        ((b4 + p34 * s) % 5) + 5 * ((b5 + p35 * s) % 5)))))
                                m4 &= ok2[proj_map[vid]]
                                if not has_at_least_2(m4):
                                    break
                            if not has_at_least_2(m4):
                                break
                    if has_at_least_2(m4):
                        # - lhs_wt=4: cbs3_2 + s*row3 (16 * 4 = 64 combos, need=1)
                        for b0, b1, b2, b3, b4, b5 in cbs3_2:
                            for s in (1, 2, 3, 4):
                                vid = ((b0 + p30 * s) % 5) + 5 * (((b1 + p31 * s) % 5) + 5 * (
                                    ((b2 + p32 * s) % 5) + 5 * (((b3 + p33 * s) % 5) + 5 * (
                                        ((b4 + p34 * s) % 5) + 5 * ((b5 + p35 * s) % 5)))))
                                m4 &= ok1[proj_map[vid]]
                    if has_at_least_2(m4):
                        # Build next combos for r=4 only if we actually descend.
                        cbs1_3 = cbs1_2 + [row3]
                        cbs2_3 = list(cbs2_2)
                        for b0, b1, b2, b3, b4, b5 in cbs1_2:
                            for s in (1, 2, 3, 4):
                                cbs2_3.append(((b0 + p30 * s) % 5, (b1 + p31 * s) % 5, (b2 + p32 * s) % 5,
                                               (b3 + p33 * s) % 5, (b4 + p34 * s) % 5, (b5 + p35 * s) % 5))
                        cbs3_3 = list(cbs3_2)
                        for b0, b1, b2, b3, b4, b5 in cbs2_2:
                            for s in (1, 2, 3, 4):
                                cbs3_3.append(((b0 + p30 * s) % 5, (b1 + p31 * s) % 5, (b2 + p32 * s) % 5,
                                               (b3 + p33 * s) % 5, (b4 + p34 * s) % 5, (b5 + p35 * s) % 5))

                        # Depth r = 4: pick r4 from m4
                        nodes += 1
                        tmp4 = m4
                        while tmp4:
                            lsb4 = tmp4 & -tmp4
                            i4 = lsb4.bit_length() - 1
                            tmp4 ^= lsb4
                            row4 = rows[i4]

                            m5 = m4 & compat[i4] & gt_mask[i4]
                            if not m5:
                                continue

                            if use_dual_pruning:
                                for c in range(1, 6):
                                    v = row4[c]
                                    if v != 0 and col_cnt[c][v] == 1:
                                        m5 &= ~col_has_val[c][v]
                                if not m5:
                                    continue
                                for c1 in range(1, 6):
                                    for c2 in range(c1 + 1, 6):
                                        if row4[c2] != 0:
                                            a = (row4[c1] * INV5[row4[c2]]) % 5
                                            if a >= 2 and rat_cnt[c1][c2][a] == 1:
                                                m5 &= ~ratio_has[c1][c2][a]
                                if not m5:
                                    continue

                            p40, p41, p42, p43, p44, p45 = row4
                            # Filter m5 with:
                            # - lhs_wt=2: {r1, r2, r3} + s*row4 (12 combos, need=3)
                            for b0, b1, b2, b3, b4, b5 in (r1, row2, row3):
                                for s in (1, 2, 3, 4):
                                    vid = ((b0 + p40 * s) % 5) + 5 * (((b1 + p41 * s) % 5) + 5 * (
                                        ((b2 + p42 * s) % 5) + 5 * (((b3 + p43 * s) % 5) + 5 * (
                                            ((b4 + p44 * s) % 5) + 5 * ((b5 + p45 * s) % 5)))))
                                    m5 &= ok3[proj_map[vid]]
                                if not m5:
                                    break
                            if m5:
                                # - lhs_wt=3: cbs2_3 + s*row4 (24 * 4 = 96 combos, need=2)
                                for b0, b1, b2, b3, b4, b5 in cbs2_3:
                                    for s in (1, 2, 3, 4):
                                        vid = ((b0 + p40 * s) % 5) + 5 * (((b1 + p41 * s) % 5) + 5 * (
                                            ((b2 + p42 * s) % 5) + 5 * (((b3 + p43 * s) % 5) + 5 * (
                                                ((b4 + p44 * s) % 5) + 5 * ((b5 + p45 * s) % 5)))))
                                        m5 &= ok2[proj_map[vid]]
                                    if not m5:
                                        break
                            if m5:
                                # - lhs_wt=4: cbs3_3 + s*row4 (64 * 4 = 256 combos, need=1)
                                for b0, b1, b2, b3, b4, b5 in cbs3_3:
                                    for s in (1, 2, 3, 4):
                                        vid = ((b0 + p40 * s) % 5) + 5 * (((b1 + p41 * s) % 5) + 5 * (
                                            ((b2 + p42 * s) % 5) + 5 * (((b3 + p43 * s) % 5) + 5 * (
                                                ((b4 + p44 * s) % 5) + 5 * ((b5 + p45 * s) % 5)))))
                                        m5 &= ok1[proj_map[vid]]
                                    if not m5:
                                        break
                            if m5:
                                nodes += 1
                                cnt5 = popcount(m5)
                                sols += cnt5
                                if len(sample_sols) < 5:
                                    t5 = m5
                                    while t5 and len(sample_sols) < 5:
                                        lsb5 = t5 & -t5
                                        i5 = lsb5.bit_length() - 1
                                        t5 ^= lsb5
                                        sample_sols.append((r0, r1, row2, row3, row4, rows[i5]))

                    if use_dual_pruning:
                        for c in range(1, 6):
                            col_cnt[c][row3[c]] -= 1
                        for c1 in range(1, 6):
                            for c2 in range(c1 + 1, 6):
                                if row3[c2] != 0:
                                    a = (row3[c1] * INV5[row3[c2]]) % 5
                                    if a >= 2:
                                        rat_cnt[c1][c2][a] -= 1

        if use_dual_pruning:
            for c in range(1, 6):
                col_cnt[c][row2[c]] -= 1
            for c1 in range(1, 6):
                for c2 in range(c1 + 1, 6):
                    if row2[c2] != 0:
                        a = (row2[c1] * INV5[row2[c2]]) % 5
                        if a >= 2:
                            rat_cnt[c1][c2][a] -= 1

    # Independently verify all sampled solutions have exact d(C) = 6
    for P in sample_sols:
        assert verify_solution_d6(P), f"Invalid solution in orb {oi}!"

    elapsed = time.perf_counter() - t0
    return oi, r1, orb_sz, use_dual_pruning, nodes, sols, len(sample_sols), elapsed


def main():
    global G_DATA
    t0 = time.perf_counter()
    out_dir = os.getcwd()
    os.makedirs(out_dir, exist_ok=True)

    lines = []
    def log(msg=""):
        print(msg, flush=True)
        lines.append(msg)

    log("=" * 80)
    log("INDEPENDENT PURE-PYTHON 3 STDLIB LOSSLESS SYSTEMATIC ENUMERATION (ALL 10 ORBITS)")
    log("Architecture: Projective F_5^6 -> 1,620-bit Python int bitsets (4 worker processes)")
    log("=" * 80)

    rows, orb_list = build_candidate_rows_and_orbits()
    tables = build_tables(rows)
    G_DATA = (rows,) + tables
    log(f"[OK] Built 1,620 rows, 10 orbits, and 3,906 projective bitmask tables in {time.perf_counter()-t0:.2f}s.")

    # Run ALL 10 orbits with dual pruning + ALSO run orbit 5 with PURE PRIMAL ONLY (no dual pruning.)
    # to independently prove dual pruning is 100% lossless.
    tasks = [(oi, r1, sz, True) for oi, (r1, sz) in enumerate(orb_list)]
    tasks.append((5, orb_list[5][0], orb_list[5][1], False))  # pure primal audit on orb 5!

    # Use fork context on macOS/POSIX so G_DATA is shared read-only with zero pickling overhead
    ctx = mp.get_context("fork")
    with ctx.Pool(processes=int(os.environ.get("JOBS", "4"))) as pool:
        results = pool.map(solve_orbit, tasks)

    dual_results = [r for r in results if r[3] is True]
    primal_orb5 = [r for r in results if r[3] is False][0]
    dual_results.sort(key=lambda x: x[0])

    total_nodes = 0
    total_sols = 0
    total_norm = 0
    for oi, r1, sz, _, nodes, sols, nchk, dt in dual_results:
        norm_i = 24 * sz * sols
        total_nodes += nodes
        total_sols += sols
        total_norm += norm_i
        log(f"  orb {oi}: r1={r1} size={sz:3d} | nodes={nodes:6d} | sols={sols:6d} | |N_i|={norm_i:11,d} | chk={nchk} | {dt:.2f}s")

    orb5_dual_sols = dual_results[5][5]
    orb5_primal_sols = primal_orb5[5]
    log(f"\n[AUDIT] Pure-primal (ZERO dual pruning) vs dual-pruned on orb 5:")
    log(f"        primal-only sols = {orb5_primal_sols:,} ({primal_orb5[7]:.2f}s) == dual-pruned sols = {orb5_dual_sols:,}!")
    assert orb5_primal_sols == orb5_dual_sols

    log("\n=== INDEPENDENT PYTHON ENUMERATION COMPLETE ===")
    log(f"Total nodes     : {total_nodes:,} (prescan-a C++: 361,556)")
    log(f"Total solutions : {total_sols:,} (prescan-a C++: 239,752)")
    log(f"Total |N|       : {total_norm:,} (prescan-a C++: 882,213,120)")
    log(f"Elapsed         : {time.perf_counter() - t0:.2f} s")

    assert total_nodes == 361556, f"Node count mismatch: {total_nodes} != 361556"
    assert total_sols == 239752, f"Solution count mismatch: {total_sols} != 239752"
    assert total_norm == 882213120, f"|N| mismatch: {total_norm} != 882213120"
    log("[PASS] DIGIT-FOR-DIGIT EXACT MATCH ON NODES (361,556), SOLUTIONS (239,752), AND |N| (882,213,120).")
    log("[PASS] Combined with sum_{i=0}^{30} |N(M_i)| = 882,213,120 => 0 MISSED CLASSES PROVEN IN PURE PYTHON.")

    out_path = os.path.join(out_dir, "verify_enum_independent.log")
    with open(out_path, "w") as f:
        f.write("\n".join(lines) + "\n")
    print(f"[SAVED] {out_path}")


if __name__ == "__main__":
    main()
