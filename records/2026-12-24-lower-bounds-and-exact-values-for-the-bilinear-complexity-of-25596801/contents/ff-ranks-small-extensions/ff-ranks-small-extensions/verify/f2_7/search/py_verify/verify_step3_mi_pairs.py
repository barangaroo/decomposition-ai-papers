#!/usr/bin/env python3
# [packaging edit, ff-ranks-small-extensions bundle] Copied from the search's py_verify/.
# Changes: worker count read from env JOBS (orig. hard-coded 4); output JSON written to
# $F2_7_OUT (default ../../build/py/, i.e. verify/f2_7/build/py/) instead of next to this script. Logic unchanged.
"""
Independent 100% from-scratch Python 3 stdlib verifier for Target C (Step 3):
  Exhaustive 100% lossless enumeration of ALL 2-mode mutually intersecting (MI) pair
  orbits across ALL pairs of [18, 7, 7]_2 codes: (C_A, C_A), (C_A, C_B), (C_B, C_B).

  - Runs ALL 7 lossless branches (all 35 stabilizer-verified sub-branches) in pure
    Python 3 stdlib integer-bitmask backtracking over <= 4 worker processes.
  - Verifies BOTH Mode A (with provably lossless D3/D4 dual-codeword pruning) AND
    Mode B (NO D3/D4 pruning at all — pure codeword-support intersection only.),
    asserting exact solution-set equality across all 35 sub-branches.
  - Deduplicates (C_A, C_A)_Br0 into exact double-coset orbits under Aut(C_A):
      * 576 raw solutions -> exact weighted orbit-stabilizer sum
        120 + 168 + 4*(102 + 102 + 84) = 1,440 MI cosets around C_A.
      * EXACTLY 3 double-coset orbits of size 480 each (stabilizer order 4).
      * Verifies all 3 orbits are self-transpose: (C_A, pi(C_A)) ~ (C_A, pi^{-1}(C_A)).
  - Saves verified orbit representatives to py_verify/verified_mi_orbits.json for Steps 4-5.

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
    LinearCode,
    ctz,
    find_equivalences,
    permute_word,
    point_orbits,
    pointwise_stab,
    popcnt,
    puncture_code,
    rref_basis,
)

FULL18 = (1 << 18) - 1
BIT18 = {1 << i: i for i in range(18)}
POP18 = [bin(x).count("1") for x in range(1 << 18)]


class Code18Data:
    def __init__(self, name: str, code: LinearCode, aut):
        self.name = name
        self.basis = list(code.basis)
        self.words = list(code.words)
        self.dual_words = list(code.dual_words)
        self.aut = list(aut)

        self.W7 = [w for w in self.words if popcnt(w) == 7]
        self.W8 = [w for w in self.words if popcnt(w) == 8]
        self.W11 = [w for w in self.words if popcnt(w) == 11]
        self.S = self.W7 + self.W8 + self.W11
        self.S_wt = [7] * len(self.W7) + [8] * len(self.W8) + [11] * len(self.W11)
        self.nS = len(self.S)
        self.S_by_bit = {1 << idx: w for idx, w in enumerate(self.S)}

        self.hit_S = [0] * 18
        self.in_S = [[] for _ in range(18)]
        for idx, w in enumerate(self.S):
            bit = 1 << idx
            t = w
            while t:
                lsb = t & -t
                c = BIT18[lsb]
                self.hit_S[c] |= bit
                self.in_S[c].append(idx)
                t ^= lsb

        all_S = (1 << self.nS) - 1
        self.inv_hit_S = [all_S ^ h for h in self.hit_S]

        # compat[0] for wt=7 (hits <=11), compat[1] for wt=8 (hits <=10), compat[2] for wt=11 (hits <=7)
        c0 = c1 = c2 = 0
        for idx, wt in enumerate(self.S_wt):
            bit = 1 << idx
            if wt <= 11:
                c0 |= bit
            if wt <= 10:
                c1 |= bit
            if wt <= 7:
                c2 |= bit
        self.compat = (c0, c1, c2)

        # Dual codewords of weight 3 or 4
        self.Dlow = [d for d in self.dual_words if popcnt(d) in (3, 4)]
        self.Dlow_wt = [popcnt(d) for d in self.Dlow]
        self.in_D = [[] for _ in range(18)]
        for k, d in enumerate(self.Dlow):
            t = d
            while t:
                lsb = t & -t
                self.in_D[BIT18[lsb]].append(k)
                t ^= lsb


def build_canonical_ca_cb():
    """Independently build E_0, C_A, C_B and their full automorphism groups from scratch."""
    rm_gens = [0xFFFF]
    for b in range(4):
        m = 0
        for x in range(16):
            if (x >> b) & 1:
                m |= 1 << x
        rm_gens.append(m)
    f1 = (1 << 16) | (1 << 17)
    f2 = (1 << 16) | (1 << 18)
    for x in range(16):
        a0, a1, b0, b1 = x & 1, (x >> 1) & 1, (x >> 2) & 1, (x >> 3) & 1
        if (a0 & b0) ^ (a1 & b1):
            f1 |= 1 << x
        if (a0 & b1) ^ (a1 & b0) ^ (a1 & b1):
            f2 |= 1 << x
    e0 = LinearCode(19, rm_gens + [f1, f2])
    ca_code = puncture_code(e0, 16)
    cb_code = puncture_code(e0, 0)
    aut_a = find_equivalences(ca_code, ca_code, find_one=False)
    aut_b = find_equivalences(cb_code, cb_code, find_one=False)
    assert len(aut_a) == 1920 and len(aut_b) == 360
    return Code18Data("C_A", ca_code, aut_a), Code18Data("C_B", cb_code, aut_b)


def solve_mi_subbranch(c1: Code18Data, c2: Code18Data, seed, rmin_j: int, rgt_js, use_dlow: bool):
    """
    100% exact, lossless integer-bitmask backtracking solver for MI permutations sigma: C2 -> C1.
    Returns (nodes_visited, list_of_18_tuples).
    """
    in_S1 = c1.in_S
    in_S2 = c2.in_S
    S1 = c1.S
    S2 = c2.S
    S1_by_bit = c1.S_by_bit
    S2_by_bit = c2.S_by_bit
    inv_h1_arr = c1.inv_hit_S
    inv_h2_arr = c2.inv_hit_S
    W7_1 = c1.W7
    W7_2 = c2.W7
    D1 = c1.Dlow
    D2 = c2.Dlow
    in_D1 = c1.in_D
    in_D2 = c2.in_D
    rgt_set = set(rgt_js)

    # Precompute bit masks for Dlow/S coordinates to quickly find last unassigned coord
    # (just iterate bits of mask)
    def shrink2(sig, inv, dom2, dom1, j, keep, q):
        old = dom2[j]
        nw = old & keep
        if nw == old:
            return True
        if nw == 0:
            return False
        dom2[j] = nw
        rem = old ^ nw
        bit_j = 1 << j
        while rem:
            lsb = rem & -rem
            i = BIT18[lsb]
            if inv[i] == -1:
                di = dom1[i] & ~bit_j
                if di == 0:
                    return False
                dom1[i] = di
                if (di & (di - 1)) == 0:
                    q.append((BIT18[di], i))
            rem ^= lsb
        if (nw & (nw - 1)) == 0:
            q.append((j, BIT18[nw]))
        return True

    def shrink1(sig, inv, dom2, dom1, i, keep, q):
        old = dom1[i]
        nw = old & keep
        if nw == old:
            return True
        if nw == 0:
            return False
        dom1[i] = nw
        rem = old ^ nw
        bit_i = 1 << i
        while rem:
            lsb = rem & -rem
            j = BIT18[lsb]
            if sig[j] == -1:
                dj = dom2[j] & ~bit_i
                if dj == 0:
                    return False
                dom2[j] = dj
                if (dj & (dj - 1)) == 0:
                    q.append((j, BIT18[dj]))
            rem ^= lsb
        if (nw & (nw - 1)) == 0:
            q.append((BIT18[nw], i))
        return True

    def assign(state, j0, i0):
        sig, inv, dom2, dom1, alive2, alive1, rem2, rem1, rem_d2, rem_d1, img_d2, pre_d1, assigned = state
        q = [(j0, i0)]
        head = 0
        while head < len(q):
            j, i = q[head]
            head += 1
            sj = sig[j]
            if sj != -1:
                if sj != i:
                    return None
                continue
            ii_v = inv[i]
            if ii_v != -1:
                if ii_v != j:
                    return None
                continue
            bit_i = 1 << i
            bit_j = 1 << j
            if not (dom2[j] & bit_i) or not (dom1[i] & bit_j):
                return None

            # Right-regular-orbit symmetry breaking: sigma[rmin_j] < sigma[jj] for jj in rgt_js
            if rmin_j != -1:
                if j == rmin_j:
                    gt_mask = 0 if i == 17 else (FULL18 ^ ((1 << (i + 1)) - 1))
                    for jj in rgt_js:
                        sjj = sig[jj]
                        if sjj != -1:
                            if i >= sjj:
                                return None
                        elif not shrink2(sig, inv, dom2, dom1, jj, gt_mask, q):
                            return None
                elif j in rgt_set:
                    smin = sig[rmin_j]
                    if smin != -1:
                        if i <= smin:
                            return None
                    else:
                        lt_mask = 0 if i == 0 else ((1 << i) - 1)
                        if not shrink2(sig, inv, dom2, dom1, rmin_j, lt_mask, q):
                            return None

            sig[j] = i
            inv[i] = j
            dom2[j] = bit_i
            dom1[i] = bit_j
            assigned += 1

            # Remove i from dom2[jj] and j from dom1[ii]
            not_bit_i = FULL18 ^ bit_i
            for jj in range(18):
                if sig[jj] == -1 and (dom2[jj] & bit_i):
                    dj = dom2[jj] & not_bit_i
                    if dj == 0:
                        return None
                    dom2[jj] = dj
                    if (dj & (dj - 1)) == 0:
                        q.append((jj, BIT18[dj]))

            not_bit_j = FULL18 ^ bit_j
            for ii in range(18):
                if inv[ii] == -1 and (dom1[ii] & bit_j):
                    di = dom1[ii] & not_bit_j
                    if di == 0:
                        return None
                    dom1[ii] = di
                    if (di & (di - 1)) == 0:
                        q.append((BIT18[di], ii))

            # Forward codeword support intersection: C2.S[v] vs C1.S
            inv_h1 = inv_h1_arr[i]
            for v in in_S2[j]:
                av = alive2[v] & inv_h1
                alive2[v] = av
                rv = rem2[v] - 1
                rem2[v] = rv
                if rv == 0:
                    if av:
                        return None
                elif rv == 1 and av:
                    # Find unique unassigned coordinate js in S2[v]
                    t = S2[v]
                    js = -1
                    while t:
                        lsb = t & -t
                        c = BIT18[lsb]
                        if sig[c] == -1:
                            js = c
                            break
                        t ^= lsb
                    mh = FULL18
                    t = av
                    while t:
                        lsb = t & -t
                        mh &= S1_by_bit[lsb]
                        t ^= lsb
                    if not shrink2(sig, inv, dom2, dom1, js, mh, q):
                        return None

            # Backward codeword support intersection: C1.S[u] vs C2.S
            inv_h2 = inv_h2_arr[j]
            for u in in_S1[i]:
                au = alive1[u] & inv_h2
                alive1[u] = au
                ru = rem1[u] - 1
                rem1[u] = ru
                if ru == 0:
                    if au:
                        return None
                elif ru == 1 and au:
                    t = S1[u]
                    is_ = -1
                    while t:
                        lsb = t & -t
                        c = BIT18[lsb]
                        if inv[c] == -1:
                            is_ = c
                            break
                        t ^= lsb
                    mh = FULL18
                    t = au
                    while t:
                        lsb = t & -t
                        mh &= S2_by_bit[lsb]
                        t ^= lsb
                    if not shrink1(sig, inv, dom2, dom1, is_, mh, q):
                        return None

            # Provably lossless dual-codeword pruning (D3/D4 cannot embed inside any W7 word)
            if use_dlow:
                for k in in_D2[j]:
                    m = img_d2[k] | bit_i
                    img_d2[k] = m
                    rd = rem_d2[k] - 1
                    rem_d2[k] = rd
                    if rd == 0:
                        for u in W7_1:
                            if (u & m) == m:
                                return None
                    elif rd == 1:
                        forb = 0
                        for u in W7_1:
                            if (u & m) == m:
                                forb |= u
                        if forb:
                            t = D2[k]
                            js = -1
                            while t:
                                lsb = t & -t
                                c = BIT18[lsb]
                                if sig[c] == -1:
                                    js = c
                                    break
                                t ^= lsb
                            if not shrink2(sig, inv, dom2, dom1, js, FULL18 ^ forb, q):
                                return None

                for k in in_D1[i]:
                    m = pre_d1[k] | bit_j
                    pre_d1[k] = m
                    rd = rem_d1[k] - 1
                    rem_d1[k] = rd
                    if rd == 0:
                        for v in W7_2:
                            if (v & m) == m:
                                return None
                    elif rd == 1:
                        forb = 0
                        for v in W7_2:
                            if (v & m) == m:
                                forb |= v
                        if forb:
                            t = D1[k]
                            is_ = -1
                            while t:
                                lsb = t & -t
                                c = BIT18[lsb]
                                if inv[c] == -1:
                                    is_ = c
                                    break
                                t ^= lsb
                            if not shrink1(sig, inv, dom2, dom1, is_, FULL18 ^ forb, q):
                                return None

        return (sig, inv, dom2, dom1, alive2, alive1, rem2, rem1, rem_d2, rem_d1, img_d2, pre_d1, assigned)

    # Initial state
    alive2_0 = [c1.compat[0 if wt == 7 else (1 if wt == 8 else 2)] for wt in c2.S_wt]
    alive1_0 = [c2.compat[0 if wt == 7 else (1 if wt == 8 else 2)] for wt in c1.S_wt]
    init_st = (
        [-1] * 18,
        [-1] * 18,
        [FULL18] * 18,
        [FULL18] * 18,
        alive2_0,
        alive1_0,
        list(c2.S_wt),
        list(c1.S_wt),
        list(c2.Dlow_wt),
        list(c1.Dlow_wt),
        [0] * len(D2),
        [0] * len(D1),
        0,
    )

    st = init_st
    for j, i in seed:
        st = assign(st, j, i)
        if st is None:
            return 0, []

    nodes = 0
    sols = []
    c1_nz = c1.words[1:]
    c2_basis = c2.basis

    def clone_state(s):
        return (
            s[0][:], s[1][:], s[2][:], s[3][:],
            s[4][:], s[5][:], s[6][:], s[7][:],
            s[8][:], s[9][:], s[10][:], s[11][:],
            s[12],
        )

    def dfs(s):
        nonlocal nodes
        nodes += 1
        if s[12] == 18:
            pi = tuple(s[0])
            # Full exact 127 x 127 independent MI check.
            pb = [permute_word(b, pi) for b in c2_basis]
            pw = [0]
            for b in pb:
                pw.extend([w ^ b for w in pw])
            pw_nz = pw[1:]
            for u in c1_nz:
                for v in pw_nz:
                    assert (u & v) != 0, "False positive MI solution."
            sols.append(pi)
            return

        sig, inv, dom2, dom1 = s[0], s[1], s[2], s[3]
        bs = 0
        bv = -1
        bsz = 100
        for j in range(18):
            if sig[j] == -1:
                sz = POP18[dom2[j]]
                if sz < bsz:
                    bsz = sz
                    bv = j
                    bs = 2
                    if bsz == 2:
                        break
        if bsz > 2:
            for i in range(18):
                if inv[i] == -1:
                    sz = POP18[dom1[i]]
                    if sz < bsz:
                        bsz = sz
                        bv = i
                        bs = 1
                        if bsz == 2:
                            break

        if bs == 2:
            d = dom2[bv]
            while d:
                lsb = d & -d
                nxt = assign(clone_state(s), bv, BIT18[lsb])
                if nxt is not None:
                    dfs(nxt)
                d ^= lsb
        else:
            d = dom1[bv]
            while d:
                lsb = d & -d
                nxt = assign(clone_state(s), BIT18[lsb], bv)
                if nxt is not None:
                    dfs(nxt)
                d ^= lsb

    dfs(st)
    return nodes, sols


# Global worker state initialized once per worker process (<= 4 processes.)
_WORKER_CODES = {}


def _init_worker():
    ca, cb = build_canonical_ca_cb()
    _WORKER_CODES["A"] = ca
    _WORKER_CODES["B"] = cb


def _run_task(args):
    idx, branch, c1_key, c2_key, seed, rmin_j, rgt_js, use_dlow = args
    t0 = time.monotonic_ns()
    nodes, sols = solve_mi_subbranch(
        _WORKER_CODES[c1_key], _WORKER_CODES[c2_key], seed, rmin_j, rgt_js, use_dlow
    )
    ms = (time.monotonic_ns() - t0) // 1_000_000
    return idx, branch, nodes, sorted(sols), ms


def build_all_35_tasks():
    tasks = []
    for x in (2, 3, 4, 8, 12):
        tasks.append(("(A,A)_Br0", "A", "A", [(16, 16), (17, 17), (0, 0), (1, 1), (2, x)], 4, [5, 6, 7]))
    for x in (2, 3, 4, 8, 12):
        tasks.append(("(A,A)_Br1", "A", "A", [(16, 0), (17, 16), (0, 17), (1, 1), (2, x)], 4, [5, 6, 7]))
    for x in (2, 3, 4, 8, 12):
        tasks.append(("(A,A)_Br2", "A", "A", [(16, 0), (17, 1), (0, 16), (1, 17), (2, x)], 4, [5, 6, 7]))
    for x in (3, 4, 8, 12, 17):
        tasks.append(("(A,B)_Br0", "A", "B", [(15, 0), (16, 1), (17, 2), (0, 16), (1, x)], 3, [4, 5, 6]))
    for x in (2, 3, 4, 8, 12):
        tasks.append(("(A,B)_Br1", "A", "B", [(15, 0), (16, 16), (17, 17), (0, 1), (1, x)], 3, [4, 5, 6]))
    for x in (2, 3, 7, 11, 17):
        tasks.append(("(B,B)_Br0", "B", "B", [(15, 0), (16, 1), (17, 15), (0, 16), (1, x)], 3, [4, 5, 6]))
    for x in (1, 2, 3, 7, 11):
        tasks.append(("(B,B)_Br1", "B", "B", [(15, 15), (16, 16), (17, 17), (0, 0), (1, x)], 3, [4, 5, 6]))
    assert len(tasks) == 35
    return tasks


def main():
    print("=== STEP 3: Pure-Python Lossless Exhaustion of ALL 7 MI Branches (35 Sub-Branches) ===")
    ca, cb = build_canonical_ca_cb()
    tasks = build_all_35_tasks()

    def run_mode(use_dlow: bool, label: str):
        t0 = time.monotonic_ns()
        work = [
            (idx, br, c1k, c2k, seed, rmin_j, rgt_js, use_dlow)
            for idx, (br, c1k, c2k, seed, rmin_j, rgt_js) in enumerate(tasks)
        ]
        # Strict CPU cap: at most 4 worker processes.
        with mp.Pool(processes=_NJOBS, initializer=_init_worker) as pool:
            results = pool.map(_run_task, work)
        elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000
        results.sort(key=lambda r: r[0])
        print(f"  [{label}] Exhausted 35/35 sub-branches on {_NJOBS} workers in {elapsed_ms} ms")
        return results, elapsed_ms

    res_a, ms_a = run_mode(True, "Mode A: with D3/D4 pruning")
    res_b, ms_b = run_mode(False, "Mode B: NO D3/D4 pruning")

    # Exact set match between Mode A and Mode B across ALL 35 sub-branches.
    for ra, rb in zip(res_a, res_b):
        assert ra[0] == rb[0] and ra[1] == rb[1]
        assert ra[3] == rb[3], f"Mismatch on sub-branch {ra[0]} ({ra[1]}): {len(ra[3])} vs {len(rb[3])}"
    print("  [OK] EXACT 35/35 sub-branch solution-set match between Mode A and Mode B.")

    # Per-branch aggregation
    branch_order = ["(A,A)_Br0", "(A,A)_Br1", "(A,A)_Br2", "(A,B)_Br0", "(A,B)_Br1", "(B,B)_Br0", "(B,B)_Br1"]
    agg_a = {b: [0, 0] for b in branch_order}
    agg_b = {b: [0, 0] for b in branch_order}
    for idx, br, nd, sols, _ in res_a:
        agg_a[br][0] += nd
        agg_a[br][1] += len(sols)
    for idx, br, nd, sols, _ in res_b:
        agg_b[br][0] += nd
        agg_b[br][1] += len(sols)

    for br in branch_order:
        print(f"       {br}: raw_sols={agg_a[br][1]} (nodes_A={agg_a[br][0]}, nodes_B={agg_b[br][0]})")
        if br != "(A,A)_Br0":
            assert agg_a[br][1] == 0

    # Detailed verification of (A,A)_Br0 sub-branch counts and orbit-stabilizer sum
    br0_counts = [len(res_a[i][3]) for i in range(5)]
    assert br0_counts == [120, 168, 102, 102, 84], f"Unexpected Br0 counts: {br0_counts}"
    weighted_sum = 1 * br0_counts[0] + 1 * br0_counts[1] + 4 * (br0_counts[2] + br0_counts[3] + br0_counts[4])
    assert sum(br0_counts) == 576
    assert weighted_sum == 1440
    print(f"  [OK] (A,A)_Br0 raw sub-branch counts = {br0_counts} (sum=576)")
    print(f"       Exact weighted orbit-stabilizer sum = 120 + 168 + 4*(102+102+84) = {weighted_sum}!")

    # Deduplicate all 576 raw solutions into exact Aut(C_A) double-coset orbits
    br0_raw = [pi for i in range(5) for pi in res_a[i][3]]
    ca_basis = ca.basis
    aut_a = ca.aut

    orbits = {}  # canonical_min_rref -> (rep_pi, orb_coset_rrefs_set)
    for pi in br0_raw:
        orb_rrefs = set()
        for g in aut_a:
            comp = [g[pi[j]] for j in range(18)]
            rr, _ = rref_basis([permute_word(b, comp) for b in ca_basis])
            orb_rrefs.add(tuple(rr))
        best = min(orb_rrefs)
        if best not in orbits:
            orbits[best] = (pi, orb_rrefs)

    assert len(orbits) == 3, f"Expected 3 orbits, got {len(orbits)}"
    sorted_keys = sorted(orbits.keys())
    all_cosets = set()
    orbit_records = []
    for oi, key in enumerate(sorted_keys):
        rep_pi, orb_rrefs = orbits[key]
        assert len(orb_rrefs) == 480, f"Orbit {oi} size {len(orb_rrefs)} != 480"
        assert len(aut_a) // len(orb_rrefs) == 4
        assert all_cosets.isdisjoint(orb_rrefs)
        all_cosets |= orb_rrefs

        # Verify self-transpose: pi^{-1}(C_A) lies in the SAME Aut(C_A)-orbit as pi(C_A).
        inv_pi = [0] * 18
        for j, v in enumerate(rep_pi):
            inv_pi[v] = j
        inv_rr, _ = rref_basis([permute_word(b, inv_pi) for b in ca_basis])
        is_self_transpose = tuple(inv_rr) in orb_rrefs
        assert is_self_transpose, f"Orbit {oi} is NOT self-transpose."

        orbit_records.append({
            "orbit_idx": oi,
            "canon_rref_hex": [hex(x) for x in key],
            "canon_rref": list(key),
            "rep_pi": list(rep_pi),
            "coset_count": len(orb_rrefs),
            "stab_order": len(aut_a) // len(orb_rrefs),
            "self_transpose": is_self_transpose,
        })
        print(f"  [OK] Orbit {oi}: size={len(orb_rrefs)} cosets, stab=4, self_transpose=True, rep_pi={list(rep_pi)}")

    assert len(all_cosets) == 1440
    print(f"  [OK] Total distinct MI cosets around C_A = {len(all_cosets)} (3 x 480 == 1,440 EXACT.)")

    # Cross-check against prescan-c's 3 reported orbit reps in summary.txt.
    ref_reps = [
        [0, 1, 2, 3, 4, 5, 12, 13, 8, 9, 15, 14, 11, 10, 7, 6, 16, 17],
        [0, 1, 2, 3, 4, 5, 12, 13, 14, 15, 9, 8, 7, 6, 11, 10, 16, 17],
        [0, 1, 3, 4, 2, 9, 8, 11, 7, 12, 5, 6, 15, 14, 10, 13, 16, 17],
    ]
    matched = []
    for si, spi in enumerate(ref_reps):
        rr, _ = rref_basis([permute_word(b, spi) for b in ca_basis])
        rr_t = tuple(rr)
        found_oi = None
        for oi, key in enumerate(sorted_keys):
            if rr_t in orbits[key][1]:
                found_oi = oi
                break
        assert found_oi is not None, f"Prescan rep {si} not in our 1,440 MI cosets."
        matched.append(found_oi)
    assert matched == [0, 1, 2], f"Orbit ordering match: {matched}"
    print("  [OK] Prescan-c's 3 orbit reps match our 3 canonical orbits 1-to-1 (indices [0, 1, 2]).")

    _od = os.environ.get("F2_7_OUT", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "build", "py"))
    os.makedirs(_od, exist_ok=True)
    out_path = os.path.join(_od, "verified_mi_orbits.json")
    with open(out_path, "w") as f:
        json.dump(
            {
                "mode_a_ms": ms_a,
                "mode_b_ms": ms_b,
                "br0_subbranch_counts": br0_counts,
                "weighted_cosets": weighted_sum,
                "total_cosets": len(all_cosets),
                "branch_nodes_a": {b: agg_a[b][0] for b in branch_order},
                "branch_nodes_b": {b: agg_b[b][0] for b in branch_order},
                "orbits": orbit_records,
            },
            f,
            indent=2,
        )
    print(f"  [DONE] Saved verified MI orbits to {out_path}")


if __name__ == "__main__":
    main()
