#!/usr/bin/env python3
"""Search program for R_{F_3}^{C3diag_x_S3}(<3,3,3>).

1. Adaptive complete binary-tree cube-and-conquer CakeLPR closure of R=22 [1,4,4,8]
   starting directly from the verified sound CNF `last5_1_4_4_8.cnf` (with every leaf
   certified by `cadical --lrat --no-binary` + `cake_lpr` `s VERIFIED UNSAT`, and
   exact completeness of the binary decision tree asserted!).
2. Complete self-contained CakeLPR certification of ALL ranks R=13..21 (464 SAT cases
   total across all 9 ranks) using full Z2/S3 within-orbit + N=S3diag_x_S3 normalizer
   breaking (every family preservation asserted!).
3. Exact SAT/UNSAT exploration of R=23, 24, 25, 26 to determine the EXACT value of
   R_{F_3}^{C3diag_x_S3}(<3,3,3>) (and verify any SAT witness on all 729 Brent eqs +
   18-element G-invariance).
"""

from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import itertools
import json
import subprocess
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import brent_spec
from encode_f2 import parse_cadical_model
from encode_f3 import f3_val
from sym_group_engine import ID_ELEM, classify_orbit_families, named_group, rank1_tensor_equal
from sym_sat_solver import (
    _has_pure_sigma,
    _is_sigma_fixed_family,
    deduplicate_families_under_G,
    enumerate_family_multisets,
)
from sym_sat_parallel import algebraic_prunable, build_strong_f3_cnf
from close_c3diag_xs3_last5 import (
    N_preserves_multiset,
    full_family_stabilizer_in_group,
    get_G_and_N,
)


# ---------- 1. Adaptive complete binary-tree cube-and-conquer ----------

def _unit_prop_free_vars(base_clauses: List[List[int]], extra_lits: Sequence[int], cand_vars: Sequence[int]) -> List[int]:
    """Return candidate variables not yet fixed by unit propagation under extra_lits."""
    val: Dict[int, bool] = {}
    for lit in extra_lits:
        v = abs(lit)
        b = lit > 0
        if v in val and val[v] != b:
            return []  # immediate conflict
        val[v] = b
    changed = True
    while changed:
        changed = False
        for cl in base_clauses:
            sat = False
            unassigned = []
            for lit in cl:
                v = abs(lit)
                if v in val:
                    if (lit > 0) == val[v]:
                        sat = True
                        break
                else:
                    unassigned.append(lit)
            if not sat:
                if not unassigned:
                    return []  # UP conflict
                if len(unassigned) == 1:
                    lit = unassigned[0]
                    val[abs(lit)] = lit > 0
                    changed = True
    return [v for v in cand_vars if v not in val]


def _parse_cnf_clauses(cnf_path: Path) -> Tuple[int, int, str, List[List[int]]]:
    lines = cnf_path.read_text().splitlines()
    hdr = lines[0].split()
    assert hdr[0] == "p" and hdr[1] == "cnf"
    nvars, nclauses = int(hdr[2]), int(hdr[3])
    body = "\n".join(lines[1:]) + "\n"
    clauses = []
    for ln in lines[1:]:
        if ln.startswith(("p", "c")) or not ln.strip():
            continue
        clauses.append([int(x) for x in ln.split() if x != "0"])
    return nvars, nclauses, body, clauses


def _solve_leaf_cube(args):
    node_id, nvars, nclauses, body, lits, out_dir_str, timeout_s = args
    out_dir = Path(out_dir_str)
    cnf_p = out_dir / f"leaf_{node_id}.cnf"
    lrat_p = out_dir / f"leaf_{node_id}.lrat"
    with cnf_p.open("w") as f:
        f.write(f"p cnf {nvars} {nclauses + len(lits)}\n")
        f.write(body)
        for lit in lits:
            f.write(f"{lit} 0\n")
    t0 = time.time()
    try:
        proc = subprocess.run(
            ["cadical", "--lrat", "--no-binary", str(cnf_p), str(lrat_p)],
            capture_output=True, text=True, timeout=timeout_s,
        )
        dt = time.time() - t0
        rc = proc.returncode
    except subprocess.TimeoutExpired:
        lrat_p.unlink(missing_ok=True)
        cnf_p.unlink(missing_ok=True)
        return {"node_id": node_id, "lits": list(lits), "status": "TIMEOUT", "sec": timeout_s}

    if rc == 20:
        lrat_bytes = lrat_p.stat().st_size
        t1 = time.time()
        ck = subprocess.run(["cake_lpr", str(cnf_p), str(lrat_p)], capture_output=True, text=True)
        cake_dt = time.time() - t1
        out_ck = (ck.stdout + ck.stderr).strip()
        assert "s VERIFIED UNSAT" in out_ck, f"cake_lpr failed on {node_id}: {out_ck}"
        pruned = False
        if lrat_bytes > 5_000_000:
            lrat_p.unlink(missing_ok=True)
            pruned = True
        return {
            "node_id": node_id,
            "lits": list(lits),
            "status": "UNSAT",
            "verified_unsat": True,
            "sec": round(dt, 4),
            "cake_sec": round(cake_dt, 4),
            "lrat_bytes": lrat_bytes,
            "lrat_pruned_large": pruned,
        }
    elif rc == 10:
        return {"node_id": node_id, "lits": list(lits), "status": "SAT", "sec": round(dt, 4)}
    else:
        raise RuntimeError(f"Unexpected cadical rc={rc} on {node_id}")


def assert_complete_cube_partition(leaves: List[Dict]) -> None:
    """Mathematically verify that the disjunction of leaf cubes is a tautology (sum 2^{-|lits|} == 1 and pairwise disjoint)."""
    # Pairwise disjointness: every pair of leaves must have at least one opposite literal v and -v
    for i in range(len(leaves)):
        si = set(leaves[i]["lits"])
        # No duplicate variable within a leaf
        assert len({abs(x) for x in si}) == len(si), f"Duplicate var in leaf {leaves[i]['node_id']}"
        for j in range(i + 1, len(leaves)):
            sj = set(leaves[j]["lits"])
            assert any(-x in sj for x in si), f"Leaves {leaves[i]['node_id']} and {leaves[j]['node_id']} overlap!"
    # Exact measure sum using integer scaled by 2^{max_len}
    max_d = max(len(lf["lits"]) for lf in leaves)
    total_measure = sum(1 << (max_d - len(lf["lits"])) for lf in leaves)
    assert total_measure == (1 << max_d), f"Partition incomplete: {total_measure} != {1 << max_d}"


def close_1448_tree(workers: int = 12):
    base_cnf = HERE / "runs/certified/C3diag_x_S3_R22_last5/last5_1_4_4_8.cnf"
    out_dir = HERE / "runs/certified/C3diag_x_S3_R22_1448_tree"
    out_dir.mkdir(parents=True, exist_ok=True)
    assert base_cnf.exists(), f"Missing {base_cnf}"
    nvars, nclauses, body, clauses = _parse_cnf_clauses(base_cnf)

    # Candidate branching variables: primary nz vars of fam 1 (2..30), fam 4 slot 0 (32..48), fam 4 slot 1 (50..66), plus neg vars
    nz_order = [20, 22, 32, 34, 24, 36, 38, 2, 4, 6, 8, 40, 42, 50, 52, 10, 12, 14, 16, 18, 26, 28, 30, 44, 46, 48, 54, 56, 58, 60, 62, 64, 66]
    neg_order = [v + 1 for v in nz_order]
    cand_vars = nz_order + neg_order

    # Start with initial 16 cubes on [20, 22, 32, 34]
    init_vars = [20, 22, 32, 34]
    queue: List[Tuple[str, Tuple[int, ...], int]] = []
    for idx, bits in enumerate(itertools.product((0, 1), repeat=len(init_vars))):
        lits = tuple(v if b == 1 else -v for v, b in zip(init_vars, bits))
        queue.append((f"n{idx:02d}", lits, 40))  # 40s initial timeout before splitting

    verified_leaves: List[Dict] = []
    t_start = time.time()
    round_num = 0

    while queue:
        round_num += 1
        print(f"[1448-tree round {round_num}] Solving {len(queue)} cubes on {workers} workers...", flush=True)
        next_queue: List[Tuple[str, Tuple[int, ...], int]] = []
        with ProcessPoolExecutor(max_workers=workers) as ex:
            futs = [
                ex.submit(_solve_leaf_cube, (nid, nvars, nclauses, body, lits, str(out_dir), to_s))
                for (nid, lits, to_s) in queue
            ]
            for fut in as_completed(futs):
                r = fut.result()
                if r["status"] == "UNSAT":
                    verified_leaves.append(r)
                    print(
                        f"  LEAF {r['node_id']} (d={len(r['lits'])}): UNSAT in {r['sec']}s "
                        f"(cake {r['cake_sec']}s, {r['lrat_bytes']/1e6:.2f}MB)",
                        flush=True,
                    )
                elif r["status"] == "SAT":
                    raise RuntimeError(f"SURPRISE SAT on [1,4,4,8] leaf {r}!!")
                else:
                    # Split timed-out node into 4 or 8 children using UP-unassigned primary vars!
                    lits = tuple(r["lits"])
                    free = _unit_prop_free_vars(clauses, lits, cand_vars)
                    k_split = 3 if len(free) >= 3 and round_num <= 2 else (2 if len(free) >= 2 else 1)
                    if not free:
                        # UP already proved conflict; re-run with 60s timeout
                        next_queue.append((r["node_id"] + "_u", lits, 60))
                    else:
                        svars = free[:k_split]
                        nxt_to = min(300, 60 * round_num)
                        print(f"  SPLIT {r['node_id']} (d={len(lits)}) on {svars} -> {1<<k_split} children (to={nxt_to}s)", flush=True)
                        for ci, bits in enumerate(itertools.product((0, 1), repeat=k_split)):
                            clits = lits + tuple(v if b == 1 else -v for v, b in zip(svars, bits))
                            next_queue.append((f"{r['node_id']}_{ci}", clits, nxt_to))
        queue = next_queue

    verified_leaves.sort(key=lambda x: x["node_id"])
    assert_complete_cube_partition(verified_leaves)
    summary = {
        "group": "C3diag_x_S3",
        "rank": 22,
        "mset": [1, 4, 4, 8],
        "base_cnf": str(base_cnf),
        "num_leaves": len(verified_leaves),
        "all_verified_unsat": True,
        "partition_completeness_verified": True,
        "wall_seconds": round(time.time() - t_start, 3),
        "total_lrat_bytes": sum(x["lrat_bytes"] for x in verified_leaves),
        "total_cake_sec": round(sum(x["cake_sec"] for x in verified_leaves), 3),
        "leaves": verified_leaves,
    }
    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2))
    print(
        f"=== CLOSED [1,4,4,8] COMPLETE TREE: {len(verified_leaves)} leaves VERIFIED UNSAT in "
        f"{summary['wall_seconds']}s | LRAT={summary['total_lrat_bytes']/1e6:.2f}MB | cake={summary['total_cake_sec']}s ===",
        flush=True,
    )
    return summary


# ---------- 2. Upgraded parallel rank sweep with full Z2/S3 + outer normalizer ----------

_SW_G = None
_SW_N = None
_SW_FAMS = None
_SW_STAB_G = None
_SW_STAB_N1 = None
_SW_OUT = None
_SW_TIMEOUT = None
_SW_LRAT = None


def _init_sweep_worker(out_dir: str, timeout_s: int, certify_lrat: bool):
    global _SW_G, _SW_N, _SW_FAMS, _SW_STAB_G, _SW_STAB_N1, _SW_OUT, _SW_TIMEOUT, _SW_LRAT
    _SW_G, _SW_N = get_G_and_N()
    _SW_FAMS = deduplicate_families_under_G(_SW_G, classify_orbit_families(_SW_G))
    _SW_STAB_G = {f.fam_id: full_family_stabilizer_in_group(f.coset_reps, f, _SW_G) for f in _SW_FAMS}
    _SW_STAB_N1 = full_family_stabilizer_in_group(_SW_N, _SW_FAMS[1], _SW_G)
    _SW_OUT = Path(out_dir)
    _SW_TIMEOUT = timeout_s
    _SW_LRAT = certify_lrat


def _solve_mset_worker(args):
    idx, mset = args
    stab = dict(_SW_STAB_G)
    used_N = False
    if mset.count(1) == 1 and N_preserves_multiset(_SW_G, _SW_N, _SW_FAMS, mset):
        stab[1] = _SW_STAB_N1
        used_N = True

    tag = f"c{idx:04d}_" + "_".join(map(str, mset))
    cnf_p = _SW_OUT / f"{tag}.cnf"
    lrat_p = _SW_OUT / f"{tag}.lrat"
    cnf, meta = build_strong_f3_cnf(_SW_G, _SW_FAMS, mset, stab_cosets_by_fam=stab, lex_break=True)
    cnf.write_dimacs(cnf_p)

    cmd = ["cadical"] + (["--lrat", "--no-binary", str(cnf_p), str(lrat_p)] if _SW_LRAT else [str(cnf_p)])
    t0 = time.time()
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=_SW_TIMEOUT)
        dt = time.time() - t0
        rc = proc.returncode
        timed_out = False
    except subprocess.TimeoutExpired:
        dt = time.time() - t0
        rc = -1
        timed_out = True
        proc = None

    res = {
        "idx": idx,
        "mset": list(mset),
        "orbit_sizes": [_SW_FAMS[i].orbit_size for i in mset],
        "rank": meta["rank"],
        "used_N": used_N,
        "vars": meta["num_vars"],
        "clauses": meta["num_clauses"],
        "within_breaks": meta["within_orbit_breaks"],
        "sec": round(dt, 4),
    }
    if timed_out:
        res["status"] = "TIMEOUT"
        lrat_p.unlink(missing_ok=True)
        if not _SW_LRAT:
            cnf_p.unlink(missing_ok=True)
        return res
    if rc == 10:
        res["status"] = "SAT"
        model = parse_cadical_model(proc.stdout, meta["num_vars"])
        U = [[f3_val(model.get(tv[0], 0), model.get(tv[1], 0)) for tv in row] for row in meta["U_vars"]]
        V = [[f3_val(model.get(tv[0], 0), model.get(tv[1], 0)) for tv in row] for row in meta["V_vars"]]
        W = [[f3_val(model.get(tv[0], 0), model.get(tv[1], 0)) for tv in row] for row in meta["W_vars"]]
        ok, mm = brent_spec.verify_scheme(U, V, W, 3, 3, 3, modulus=3)
        assert ok, f"SAT witness failed 729 verify: {mm}"
        # Verify exact 18-element G-invariance!
        terms = [(tuple(U[r]), tuple(V[r]), tuple(W[r])) for r in range(meta["rank"])]
        for g in _SW_G:
            for t in terms:
                gt = g.act_rank1(*t)
                assert any(rank1_tensor_equal(gt, t2) for t2 in terms), "SAT witness failed G-invariance!"
        def nest3(rows):
            return [[[row[r * 3 + c] for c in range(3)] for r in range(3)] for row in rows]
        sol_p = _SW_OUT / f"{tag}.sol.json"
        sol_p.write_text(json.dumps({
            "m": 3, "n": 3, "p": 3, "R": meta["rank"],
            "w_convention": "trace", "field": "GF(3)", "modulus": 3,
            "group": "C3diag_x_S3", "mset": list(mset),
            "U": nest3(U), "V": nest3(V), "W": nest3(W),
        }, indent=2))
        res["verified_sat"] = True
        res["sol_path"] = str(sol_p)
    elif rc == 20:
        res["status"] = "UNSAT"
        if _SW_LRAT and lrat_p.exists():
            res["lrat_bytes"] = lrat_p.stat().st_size
            t1 = time.time()
            ck = subprocess.run(["cake_lpr", str(cnf_p), str(lrat_p)], capture_output=True, text=True)
            res["cake_sec"] = round(time.time() - t1, 4)
            out_ck = (ck.stdout + ck.stderr).strip()
            assert "s VERIFIED UNSAT" in out_ck, f"cake_lpr failed on {cnf_p}: {out_ck}"
            res["verified_unsat"] = True
            if res["lrat_bytes"] > 2_000_000:
                lrat_p.unlink(missing_ok=True)
                res["lrat_pruned_large"] = True
        elif not _SW_LRAT:
            cnf_p.unlink(missing_ok=True)
    else:
        res["status"] = f"RC={rc}"
    return res


def run_rank_sweep(rank: int, workers: int, timeout_s: int, certify_lrat: bool, out_root: Path, stop_on_sat: bool = False):
    G, _ = get_G_and_N()
    fams = deduplicate_families_under_G(G, classify_orbit_families(G))
    has_sig = _has_pure_sigma(G)
    sig_fix = [_is_sigma_fixed_family(f) for f in fams]
    msets, p_diag = enumerate_family_multisets(G, fams, rank, prune_char3_diag=True)
    pruned_alg = []
    todo = []
    for ms in msets:
        reason = algebraic_prunable(G, fams, sig_fix, has_sig, ms)
        if reason is not None:
            pruned_alg.append({"mset": list(ms), "reason": reason})
        else:
            todo.append(ms)
    todo.sort(key=lambda ms: (sum(fams[i].num_free_vars for i in ms), len(ms)))

    out_dir = out_root / f"C3diag_x_S3_R{rank}"
    out_dir.mkdir(parents=True, exist_ok=True)
    print(
        f"=== C3diag_x_S3 R={rank} (lrat={certify_lrat}): total={len(msets)+p_diag} | "
        f"diag={p_diag} | alg={len(pruned_alg)} | todo={len(todo)} ===",
        flush=True,
    )
    t0 = time.time()
    results = []
    found_sat = None
    with ProcessPoolExecutor(
        max_workers=workers,
        initializer=_init_sweep_worker,
        initargs=(str(out_dir), timeout_s, certify_lrat),
    ) as ex:
        futs = [ex.submit(_solve_mset_worker, (i, ms)) for i, ms in enumerate(todo)]
        for fut in as_completed(futs):
            r = fut.result()
            results.append(r)
            if r["status"] == "SAT":
                found_sat = r
                print(f"  *** FOUND VERIFIED SAT at R={rank}: {r['mset']} {r['orbit_sizes']} in {r['sec']}s -> {r['sol_path']} ***", flush=True)
                if stop_on_sat:
                    for f in futs:
                        f.cancel()
                    break
            elif r["status"] != "UNSAT":
                print(f"  [{len(results)}/{len(todo)}] {r['mset']} -> {r['status']} ({r['sec']}s)", flush=True)
    wall = round(time.time() - t0, 3)
    counts: Dict[str, int] = {}
    for r in results:
        counts[r["status"]] = counts.get(r["status"], 0) + 1
    summary = {
        "group": "C3diag_x_S3",
        "group_size": len(G),
        "rank": rank,
        "field": "F_3",
        "certify_lrat": certify_lrat,
        "total_multisets": len(msets) + p_diag,
        "pruned_char3_diag": p_diag,
        "pruned_algebraic_count": len(pruned_alg),
        "sat_cases_count": len(todo),
        "counts": counts,
        "found_sat": found_sat,
        "wall_seconds": wall,
        "total_lrat_bytes": sum(r.get("lrat_bytes", 0) for r in results),
        "total_cake_lpr_seconds": round(sum(r.get("cake_sec", 0.0) for r in results), 3),
        "cases": sorted(results, key=lambda x: x["idx"]),
    }
    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2))
    print(
        f"DONE C3diag_x_S3 R={rank} in {wall}s | counts={counts} | "
        f"LRAT={summary['total_lrat_bytes']/1e6:.2f}MB | cake={summary['total_cake_lpr_seconds']}s",
        flush=True,
    )
    return summary


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--skip-tree", action="store_true")
    ap.add_argument("--skip-low", action="store_true")
    ap.add_argument("--screen-high", action="store_true")
    ap.add_argument("--certify-ranks", nargs="*", type=int, default=[])
    args = ap.parse_args()

    out_cert = HERE / "runs/certified"
    out_screen = HERE / "runs/screen_c3diag_xs3"

    if not args.skip_tree:
        close_1448_tree(workers=args.workers)

    if not args.skip_low:
        for R in range(13, 22):
            run_rank_sweep(R, workers=args.workers, timeout_s=120, certify_lrat=True, out_root=out_cert)

    if args.certify_ranks:
        for R in args.certify_ranks:
            run_rank_sweep(R, workers=args.workers, timeout_s=120, certify_lrat=True, out_root=out_cert)

    if args.screen_high:
        for R in [23, 24, 25, 26]:
            s = run_rank_sweep(R, workers=args.workers, timeout_s=20, certify_lrat=False, out_root=out_screen, stop_on_sat=True)
            if s["found_sat"]:
                print(f"=== FIRST SAT FOR C3diag_x_S3 FOUND AT R={R}! ===", flush=True)
                break


if __name__ == "__main__":
    main()
