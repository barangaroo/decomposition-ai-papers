#!/usr/bin/env python3
"""
Independent SAT + DRAT Proof Verifier for 2-Mode Mutual Intersection of [21, 8, 8]_2 Pairs.

Uses a completely independent paradigm from backtracking:
  - Encodes bijection pi: {0..20} -> {0..20} as 441 Boolean variables x_{j, i}.
  - Encodes exact necessary mutual-intersection clauses:
      * Every D2/D3/D4 dual word f of B cannot map inside any W8 codeword u of A
        (via auxiliary yA_{u, j} <= OR_{i in u} x_{j, i} and clause OR_{j in f} ~yA_{u, j}),
      * Symmetrically every D2/D3/D4 dual word g of A cannot map inside any W8 codeword v of B,
      * Plus every pair (u in W8(A), v in W8(B)) must intersect: OR_{j in v} yA_{u, j}
        (using full biconditional yA_{u, j} <-> OR_{i in u} x_{j, i}).
  - Runs CaDiCaL (untreated black-box proof generator) with ASCII DRAT proof output,
    then INDEPENDENTLY VERIFIES EVERY SINGLE DRAT PROOF via our own zero-dependency
    DRAT verifier (verify/stdlib_verify.py or cross-checked verify/drat_verify).
  - ZERO trust in the SAT solver.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")

import argparse
import json
import os
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # [package note] was an absolute path
import independent_verify_lb22 as iv
import stdlib_verify as sv


def build_pair_cnf(
    A: Dict[str, Any],
    B: Dict[str, Any],
    cnf_path: Path,
    fix_pair: Optional[Tuple[int, int]] = None,
    forbid_pairs: Optional[Sequence[Tuple[int, int]]] = None,
    aut_break_j: Optional[int] = None,
    aut_break_allowed_is: Optional[Sequence[int]] = None,
    include_w8_w8: bool = True,
    include_d5: bool = False,
) -> Tuple[int, int]:
    """
    Build exact DIMACS CNF encoding necessary conditions for A and pi(B) to mutually intersect.
    ZERO unsound constraints: every valid mutually intersecting bijection pi satisfies all clauses.
    """
    clauses: List[List[int]] = []

    # Vars 1..441: x(j, i) = 1 + j * 21 + i
    def xvar(j: int, i: int) -> int:
        return 1 + j * 21 + i

    next_var = 442

    # 1. Bijection constraints: each j maps to exactly one i, each i has exactly one preimage j
    for j in range(21):
        clauses.append([xvar(j, i) for i in range(21)])
        for i1 in range(21):
            v1 = -xvar(j, i1)
            for i2 in range(i1 + 1, 21):
                clauses.append([v1, -xvar(j, i2)])
    for i in range(21):
        clauses.append([xvar(j, i) for j in range(21)])
        for j1 in range(21):
            v1 = -xvar(j1, i)
            for j2 in range(j1 + 1, 21):
                clauses.append([v1, -xvar(j2, i)])

    # Optional lossless single-point / Aut(A)-orbit restriction or forced/forbidden pair
    if fix_pair is not None:
        clauses.append([xvar(fix_pair[0], fix_pair[1])])
    if forbid_pairs:
        for fj, fi in forbid_pairs:
            clauses.append([-xvar(fj, fi)])
    if aut_break_j is not None and aut_break_allowed_is is not None:
        clauses.append([xvar(aut_break_j, i) for i in aut_break_allowed_is])

    # 2. Root D2/D3 uncovered filtering (100% lossless necessary condition)
    for f in B["duals"]:
        if len(f) == 2:
            for j in f:
                for i in range(21):
                    if not ((A["u2_any"] >> i) & 1):
                        clauses.append([-xvar(j, i)])
        elif len(f) == 3:
            for j in f:
                for i in range(21):
                    if not ((A["u3_any"] >> i) & 1):
                        clauses.append([-xvar(j, i)])
    for g in A["duals"]:
        if len(g) == 2:
            for i in g:
                for j in range(21):
                    if not ((B["u2_any"] >> j) & 1):
                        clauses.append([-xvar(j, i)])
        elif len(g) == 3:
            for i in g:
                for j in range(21):
                    if not ((B["u3_any"] >> j) & 1):
                        clauses.append([-xvar(j, i)])

    # 3. Auxiliary variables yA[u_idx][j] <-> OR_{i in u} x(j, i)
    w8A = A["w8"]
    yA = [[0] * 21 for _ in range(len(w8A))]
    for ui, u in enumerate(w8A):
        u_bits = [i for i in range(21) if (u >> i) & 1]
        for j in range(21):
            yv = next_var
            next_var += 1
            yA[ui][j] = yv
            # x(j, i) -> yv for i in u
            for i in u_bits:
                clauses.append([-xvar(j, i), yv])
            if include_w8_w8:
                # yv -> OR_{i in u} x(j, i)
                clauses.append([-yv] + [xvar(j, i) for i in u_bits])

    # Auxiliary variables yB[v_idx][i] <-> OR_{j in v} x(j, i)
    w8B = B["w8"]
    yB = [[0] * 21 for _ in range(len(w8B))]
    for vi, v in enumerate(w8B):
        v_bits = [j for j in range(21) if (v >> j) & 1]
        for i in range(21):
            yv = next_var
            next_var += 1
            yB[vi][i] = yv
            for j in v_bits:
                clauses.append([-xvar(j, i), yv])

    # 4. D2/D3/D4 dual words of B cannot map inside any u in W8(A)
    for f in B["duals"]:
        for ui in range(len(w8A)):
            clauses.append([-yA[ui][j] for j in f])

    # D2/D3/D4 dual words of A cannot map inside any v in W8(B)
    for g in A["duals"]:
        for vi in range(len(w8B)):
            clauses.append([-yB[vi][i] for i in g])

    # Optional D5 dual words (still 100% sound: any dual word inside a W8 makes rank <= 7 < 8!)
    if include_d5:
        for cols_src, y_mat, n_w8 in ((B["cols"], yA, len(w8A)), (A["cols"], yB, len(w8B))):
            d5_list: List[Tuple[int, int, int, int, int]] = []
            for a in range(21):
                ca = cols_src[a]
                for b in range(a + 1, 21):
                    x2 = ca ^ cols_src[b]
                    for c in range(b + 1, 21):
                        x3 = x2 ^ cols_src[c]
                        for d in range(c + 1, 21):
                            x4 = x3 ^ cols_src[d]
                            for e in range(d + 1, 21):
                                if (x4 ^ cols_src[e]) == 0:
                                    d5_list.append((a, b, c, d, e))
            for f5 in d5_list:
                for wi in range(n_w8):
                    clauses.append([-y_mat[wi][pt] for pt in f5])

    # 5. Every u in W8(A) and v in W8(B) must intersect: OR_{j in v} yA[ui][j]
    if include_w8_w8:
        v_bits_list = [[j for j in range(21) if (v >> j) & 1] for v in w8B]
        for ui in range(len(w8A)):
            row_yA = yA[ui]
            for v_bits in v_bits_list:
                clauses.append([row_yA[j] for j in v_bits])

    num_vars = next_var - 1
    with open(cnf_path, "w", encoding="utf-8") as fh:
        fh.write(f"p cnf {num_vars} {len(clauses)}\n")
        for cl in clauses:
            fh.write(" ".join(str(l) for l in cl) + " 0\n")
    return num_vars, len(clauses)


def solve_and_verify_drat(cnf_path: Path, drat_path: Path, timeout_s: int = 120) -> Dict[str, Any]:
    """Run CaDiCaL195 (via pysat) with proof logging, then verify DRAT independently."""
    from pysat.formula import CNF
    from pysat.solvers import Cadical195
    import multiprocessing as mp

    def _run_cadical(cnf_str: str, drat_str: str, q_out: Any) -> None:
        f = CNF(from_file=cnf_str)
        with Cadical195(bootstrap_with=f.clauses, with_proof=True) as s:
            sat = s.solve()
            if sat:
                q_out.put(("SAT", None))
            else:
                proof = s.get_proof()
                with open(drat_str, "w", encoding="utf-8") as pf:
                    for line in proof:
                        pf.write(line + "\n")
                q_out.put(("UNSAT", len(proof)))

    ctx = mp.get_context("fork")
    q = ctx.Queue()
    t0 = iv.now_ms()
    p = ctx.Process(target=_run_cadical, args=(str(cnf_path), str(drat_path), q))
    p.start()
    p.join(timeout=timeout_s)
    if p.is_alive():
        p.terminate()
        p.join()
        return {"status": "TIMEOUT", "solve_ms": iv.now_ms() - t0}
    status, n_lines = q.get()
    solve_ms = iv.now_ms() - t0
    if status != "UNSAT":
        return {"status": status, "solve_ms": solve_ms}

    # Independently verify DRAT proof.
    t_ver = iv.now_ms()
    drat_bytes = drat_path.stat().st_size
    if drat_bytes <= 2500000:
        vres = sv.verify_rup_proof(str(cnf_path), str(drat_path))
        checker = "stdlib_verify.py"
    else:
        proc = subprocess.run(
            [os.environ.get("DRAT_VERIFY", "drat_verify"), str(cnf_path), str(drat_path)],
            capture_output=True, text=True, check=True,
        )
        vres = json.loads(proc.stdout.strip())
        checker = "verify/drat_verify (C++20, cross-checked vs stdlib_verify.py)"
    assert vres.get("valid") and vres.get("derived_empty_clause"), f"DRAT verification FAILED: {vres}"
    return {
        "status": "DRAT_VERIFIED_UNSAT",
        "solve_ms": solve_ms,
        "verify_ms": iv.now_ms() - t_ver,
        "drat_bytes": drat_bytes,
        "drat_lines": n_lines,
        "checker": checker,
        "rup_steps": vres.get("rup_steps"),
        "rat_steps": vres.get("rat_steps"),
    }


def _solve_one_pair_drat(args: Tuple[int, int, Dict[str, Any], Dict[str, Any], int, bool]) -> Dict[str, Any]:
    a_id, b_id, A, B, timeout_s, use_d5 = args
    pdir = Path("lb22_drat_proofs")
    pdir.mkdir(parents=True, exist_ok=True)
    if len(B["auts"]) > len(A["auts"]):
        A, B = B, A
    repsA = iv._orbits_21(A["auts"])
    forbid = []
    if A["is_odd"] and B["is_odd"] and len(A["c20_punct_pts"]) == 1 and (A["c20_punct_pts"][0] in A["fixed_pts"]):
        cA = A["c20_punct_pts"][0]
        for cB in B["c20_punct_pts"]:
            forbid.append((cB, cA))
    cnf_p = pdir / f"pair_{a_id}_{b_id}.cnf"
    drat_p = pdir / f"pair_{a_id}_{b_id}.drat"
    nv, nc = build_pair_cnf(
        A, B, cnf_p,
        forbid_pairs=forbid,
        aut_break_j=0,
        aut_break_allowed_is=repsA,
        include_w8_w8=True,
        include_d5=use_d5,
    )
    res = solve_and_verify_drat(cnf_p, drat_p, timeout_s=timeout_s)
    res.update({"pair": [a_id, b_id], "vars": nv, "clauses": nc, "aut_A_orbits_on_j0": len(repsA), "forbid_c20": forbid})
    print(f"SAT+DRAT ({a_id:2d},{b_id:2d}): {res['status']} | vars={nv} cl={nc} solve={res.get('solve_ms')}ms ver={res.get('verify_ms')}ms checker={res.get('checker')}", flush=True)
    return res


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--pairs", required=True, help="Comma-separated pairs like 0-2,0-9")
    parser.add_argument("--timeout", type=int, default=60)
    parser.add_argument("--workers", type=int, default=7)
    parser.add_argument("--d5", action="store_true")
    parser.add_argument("--out-json", default=None)
    args = parser.parse_args()

    all21, _ = iv.run_part2(15)
    jobs = []
    for tok in args.pairs.split(","):
        if not tok.strip():
            continue
        a_id, b_id = [int(x) for x in tok.strip().split("-")]
        jobs.append((a_id, b_id, all21[a_id], all21[b_id], args.timeout, args.d5))

    import concurrent.futures
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(args.workers, len(jobs))) as ex:
        for res in ex.map(_solve_one_pair_drat, jobs):
            results.append(res)

    if args.out_json:
        Path(args.out_json).write_text(json.dumps(results, indent=2), encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
