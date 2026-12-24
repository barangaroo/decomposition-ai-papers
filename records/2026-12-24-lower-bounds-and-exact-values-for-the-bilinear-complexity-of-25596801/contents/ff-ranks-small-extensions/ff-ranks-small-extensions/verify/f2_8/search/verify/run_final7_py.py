#!/usr/bin/env python3
"""
Pure-Python 3 stdlib shared-pool runner for the final 7 heavy pairs of Part 4
using fine-grained BFS frontiers (>=2048 tasks/pair) drained across one shared
15-worker fork Pool (zero tail straggler idle time, 100% pure Python stdlib,
zero floats, reusing verify/independent_verify_lb22.py primitives).
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")

import collections
import json
import os
import multiprocessing as mp
import sys
from pathlib import Path
from typing import Any, Dict, List, Tuple

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # [package note] was an absolute path
import independent_verify_lb22 as iv


_SHARED_PAIRS: Dict[int, Tuple[Dict[str, Any], Dict[str, Any]]] = {}


def _shared_worker(item: Tuple[int, Any]) -> Tuple[int, int, int]:
    pid, task = item
    A, B = _SHARED_PAIRS[pid]
    iv._p4_init(A, B, False)
    nds, sols = iv._p4_dfs_task(task)
    return pid, nds, len(sols)


def _expand_branch_frontier(
    A_full: Dict[str, Any], B_full: Dict[str, Any], j_fix: int, i_fix: int, target_tasks: int = 2048
) -> Tuple[int, List[Any], bool]:
    A = iv._prep_code21_fast(A_full)
    B = iv._prep_code21_fast(B_full)
    pi = [-1] * 21
    inv = [-1] * 21
    domB = [iv.ALL21] * 21
    domA = [iv.ALL21] * 21
    for f in B["duals"]:
        if len(f) == 2:
            for j in f:
                domB[j] &= A["u2_any"]
        elif len(f) == 3:
            for j in f:
                domB[j] &= A["u3_any"]
    for g in A["duals"]:
        if len(g) == 2:
            for i in g:
                domA[i] &= B["u2_any"]
        elif len(g) == 3:
            for i in g:
                domA[i] &= B["u3_any"]
    for j in range(21):
        m = 0
        for i in range(21):
            if ((domB[j] >> i) & 1) and ((domA[i] >> j) & 1):
                m |= 1 << i
        domB[j] = m
        if not m:
            return 1, [], False
    for i in range(21):
        m = 0
        for j in range(21):
            if (domB[j] >> i) & 1:
                m |= 1 << j
        domA[i] = m
        if not m:
            return 1, [], False
    pB = pA = pl = 0
    if j_fix >= 0:
        res = iv._assign21_py(A, B, pi, inv, domB, domA, 0, 0, 0, j_fix, i_fix)
        if res is None:
            return 1, [], False
        pB, pA, pl = res

    def filter_G(inv_l: List[int], G_stab: List[Tuple[int, ...]]) -> List[Tuple[int, ...]]:
        if len(G_stab) <= 1:
            return G_stab
        placed_i = [i for i in range(21) if inv_l[i] != -1]
        return [g for g in G_stab if all(g[i] == i for i in placed_i)]

    init_G = filter_G(inv, A_full["auts"])
    frontier = [(pi, inv, domB, domA, pB, pA, pl, init_G)]
    bfs_nodes = 0
    A_dof, B_dof = A["duals_of_pt"], B["duals_of_pt"]
    pop11 = iv._POP11

    for _ in range(9):
        if len(frontier) >= target_tasks:
            break
        nf = []
        for st in frontier:
            pi_l, inv_l, domB_l, domA_l, spB, spA, spl, G_stab = st
            bfs_nodes += 1
            if spl == 21:
                if iv._is_valid_pair_21(A["nz"], B["nz"], pi_l):
                    return bfs_nodes, [], True
                continue
            if len(G_stab) > 1:
                bj, bc, bd = -1, 100, -1
                for j in range(20, -1, -1):
                    if pi_l[j] == -1:
                        dj = domB_l[j]
                        c = pop11[dj & 2047] + pop11[dj >> 11]
                        d = len(B_dof[j])
                        if c < bc or (c == bc and d > bd):
                            bc, bd, bj = c, d, j
                rem = domB_l[bj]
                while rem:
                    lsb = rem & -rem
                    i = lsb.bit_length() - 1
                    for g in G_stab:
                        rem &= ~(1 << g[i])
                    npi, ninv, ndB, ndA = pi_l[:], inv_l[:], domB_l[:], domA_l[:]
                    res = iv._assign21_py(A, B, npi, ninv, ndB, ndA, spB, spA, spl, bj, i)
                    if res is not None:
                        nf.append((npi, ninv, ndB, ndA, res[0], res[1], res[2], filter_G(ninv, G_stab)))
            else:
                pickB, bv, bc, bd = True, -1, 100, -1
                for i in range(20, -1, -1):
                    if inv_l[i] == -1:
                        di = domA_l[i]
                        c = pop11[di & 2047] + pop11[di >> 11]
                        d = len(A_dof[i])
                        if c < bc or (c == bc and d > bd):
                            bc, bd, bv, pickB = c, d, i, False
                for j in range(20, -1, -1):
                    if pi_l[j] == -1:
                        dj = domB_l[j]
                        c = pop11[dj & 2047] + pop11[dj >> 11]
                        d = len(B_dof[j])
                        if c < bc or (c == bc and d > bd):
                            bc, bd, bv, pickB = c, d, j, True
                if pickB:
                    m = domB_l[bv]
                    while m:
                        lsb = m & -m
                        m ^= lsb
                        i = lsb.bit_length() - 1
                        npi, ninv, ndB, ndA = pi_l[:], inv_l[:], domB_l[:], domA_l[:]
                        res = iv._assign21_py(A, B, npi, ninv, ndB, ndA, spB, spA, spl, bv, i)
                        if res is not None:
                            nf.append((npi, ninv, ndB, ndA, res[0], res[1], res[2], G_stab))
                else:
                    m = domA_l[bv]
                    while m:
                        lsb = m & -m
                        m ^= lsb
                        j = lsb.bit_length() - 1
                        npi, ninv, ndB, ndA = pi_l[:], inv_l[:], domB_l[:], domA_l[:]
                        res = iv._assign21_py(A, B, npi, ninv, ndB, ndA, spB, spA, spl, j, bv)
                        if res is not None:
                            nf.append((npi, ninv, ndB, ndA, res[0], res[1], res[2], G_stab))
        frontier = nf
        if not frontier:
            break
    return bfs_nodes, frontier, False


def main() -> int:
    global _SHARED_PAIRS
    t0 = iv.now_ms()
    all21, _ = iv.run_part2(15)
    # Final 8 pairs (the 7 remaining + re-recording (8,8) under deterministic IDs), heaviest first (LPT)
    target_pairs = [(7, 7), (7, 12), (11, 11), (8, 12), (3, 11), (8, 11), (5, 11), (8, 8)]

    all_work: List[Tuple[int, Any]] = []
    pair_nodes: Dict[int, int] = {}
    pair_remaining: Dict[int, int] = {}
    pair_total_tasks: Dict[int, int] = {}
    pair_sat: Dict[int, int] = {}
    pair_labels: Dict[int, Tuple[int, int]] = {}
    results: List[Dict[str, Any]] = []

    for pid, (id1, id2) in enumerate(target_pairs):
        A, B = all21[id1], all21[id2]
        if len(B["auts"]) > len(A["auts"]):
            A, B = B, A
        _SHARED_PAIRS[pid] = (iv._prep_code21_fast(A), iv._prep_code21_fast(B))
        pair_labels[pid] = (id1, id2)
        pair_nodes[pid] = 0
        pair_sat[pid] = 0
        tasks_for_pair: List[Any] = []
        if A["is_odd"] and B["is_odd"] and len(A["c20_punct_pts"]) == 1 and (A["c20_punct_pts"][0] in A["fixed_pts"]):
            cA = A["c20_punct_pts"][0]
            for j0 in iv._orbits_21(B["auts"]):
                if j0 in B["c20_punct_pts"]:
                    continue
                bn, fr, sat = _expand_branch_frontier(A, B, j0, cA, target_tasks=1500)
                assert not sat
                pair_nodes[pid] += bn
                tasks_for_pair.extend(fr)
        else:
            bn, fr, sat = _expand_branch_frontier(A, B, -1, -1, target_tasks=2048)
            assert not sat
            pair_nodes[pid] += bn
            tasks_for_pair.extend(fr)
        pair_remaining[pid] = len(tasks_for_pair)
        pair_total_tasks[pid] = len(tasks_for_pair)
        for tk in tasks_for_pair:
            all_work.append((pid, tk))
        print(f"Prepared pair ({id1:2d}, {id2:2d}): bfs_nodes={pair_nodes[pid]} frontier_tasks={len(tasks_for_pair)}", flush=True)
        if not tasks_for_pair:
            results.append({
                "pair": [id1, id2],
                "status": "EXACT_UNSAT",
                "nodes": pair_nodes[pid],
                "frontier_tasks": 0,
                "elapsed_ms": 0,
            })

    t_solve = iv.now_ms()
    total_work = len(all_work)
    done_work = 0
    print(f"\nDraining {total_work} fine-grained tasks across 15 fork workers...", flush=True)
    with iv._MP_CTX.Pool(processes=15) as pool:
        for pid, nds, nsol in pool.imap_unordered(_shared_worker, all_work, chunksize=1):
            pair_nodes[pid] += nds
            pair_sat[pid] += nsol
            pair_remaining[pid] -= 1
            done_work += 1
            assert nsol == 0, f"Unexpected SAT on pair {pair_labels[pid]}!"
            if pair_remaining[pid] == 0:
                id1, id2 = pair_labels[pid]
                dt = iv.now_ms() - t_solve
                print(
                    f"  [FINAL-8 DONE] ({id1:2d}, {id2:2d}): EXACT UNSAT | nodes={pair_nodes[pid]} tasks={pair_total_tasks[pid]} (elapsed {dt} ms)",
                    flush=True,
                )
                results.append({
                    "pair": [id1, id2],
                    "status": "EXACT_UNSAT",
                    "nodes": pair_nodes[pid],
                    "frontier_tasks": pair_total_tasks[pid],
                    "elapsed_ms": dt,
                })
            elif done_work % 2000 == 0:
                dt = iv.now_ms() - t_solve
                rem_str = " ".join(
                    f"{pair_labels[p]}:{pair_remaining[p]}"
                    for p in range(len(target_pairs))
                    if pair_remaining[p] > 0
                )
                print(f"  [progress {done_work}/{total_work} in {dt} ms] remaining: {rem_str}", flush=True)

    out = {
        "final8_all_exact_unsat": True,
        "solve_time_ms": iv.now_ms() - t_solve,
        "total_time_ms": iv.now_ms() - t0,
        "results": results,
    }
    Path("lb22_part4_final7_report.json").write_text(
        json.dumps(out, indent=2), encoding="utf-8"
    )
    print(f"\nALL 8 FINAL HEAVY PAIRS PROVED EXACT UNSAT IN PURE PYTHON 3 STDLIB ({out['solve_time_ms']} ms).", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
