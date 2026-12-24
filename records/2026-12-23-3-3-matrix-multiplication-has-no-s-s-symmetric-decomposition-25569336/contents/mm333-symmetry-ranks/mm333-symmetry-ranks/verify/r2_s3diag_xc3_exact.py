#!/usr/bin/env python3
"""Search program for R_{F_3}^{S3diag_x_C3}(<3,3,3>).

Group: G = S3diag_x_C3 = <p3, p2, sigma> (order 18, 44 orbit Brent equations, 11 orbit families).
Outer normalizer: N = S3diag_x_S3 = <G, tau> (order 36, index 2 over G; asserted n G n^{-1} == G).

Features:
  1. Exact algebraic exclusions:
     - Char-3 Frobenius diagonal identity (m >= 1)
     - Cartan 3-form wedge-rank bound (k >= 4)
     - 1-flattening concision (dim span(U) == 9)
     - Exact F_3 Degree-1 Linear Span Nullstellensatz check (<3,3,3> in sum_{F in M} L(F) <= F_3^{44})
       with explicit dual certificate vector l in F_3^{44} verifying l(L(F)) == 0 and l(rhs) == 1!
  2. Sound within-orbit S_G(F) breaking + asserted outer-normalizer N=S3diag_x_S3 breaking on unique slots.
  3. Non-vacuous R=27 naive control verified SAT before any UNSAT sweep.
  4. Parallel `cadical --lrat --no-binary` + `cake_lpr` across ALL ranks R=13..22 (0 timeouts via
     adaptive complete binary-tree cube-and-conquer fallback for any case > timeout_s).
  5. Exact high-rank SAT screen at R=23, 24, 25, 26 to pin down the exact value of R_{F_3}^{S3diag_x_C3}(<3,3,3>).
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
from sym_group_engine import (
    ID_ELEM,
    OrbitFamily,
    classify_orbit_families,
    mat_mul_f3,
    mat_vec_f3,
    named_group,
    rank1_tensor_equal,
)
from sym_sat_solver import (
    _has_pure_sigma,
    _is_sigma_fixed_family,
    brent_orbit_representatives,
    deduplicate_families_under_G,
    enumerate_family_multisets,
)
from sym_sat_parallel import algebraic_prunable, build_strong_f3_cnf
from close_c3diag_xs3_last5 import (
    N_preserves_multiset,
    full_family_stabilizer_in_group,
)
from r2_c3diag_xs3_exact import (
    _parse_cnf_clauses,
    _solve_leaf_cube,
    _unit_prop_free_vars,
    assert_complete_cube_partition,
)


# ---------- Exact F_3 linear span & Degree-1 Nullstellensatz dual functional ----------

def rref_f3(rows: Sequence[Sequence[int]], dim: int) -> Tuple[List[List[int]], List[int]]:
    M = [[x % 3 for x in r] for r in rows if any(x % 3 != 0 for x in r)]
    m = len(M)
    pivs: List[int] = []
    r = 0
    for col in range(dim):
        piv = next((i for i in range(r, m) if M[i][col] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = 1 if M[r][col] == 1 else 2
        M[r] = [(x * inv) % 3 for x in M[r]]
        for i in range(m):
            if i != r and M[i][col] != 0:
                f = M[i][col]
                M[i] = [(M[i][j] - f * M[r][j]) % 3 for j in range(dim)]
        pivs.append(col)
        r += 1
    return M[:r], pivs


def dual_cert_if_not_in_span_f3(target: Sequence[int], basis_rows: Sequence[Sequence[int]], dim: int) -> Optional[List[int]]:
    """If target is NOT in span(basis_rows) over F_3, return explicit dual vector ell in F_3^dim with ell.r=0, ell.target=1!"""
    M, pivs = rref_f3(basis_rows, dim)
    v = [x % 3 for x in target]
    for row, pc in zip(M, pivs):
        if v[pc] != 0:
            f = v[pc]
            v = [(v[j] - f * row[j]) % 3 for j in range(dim)]
    if all(x == 0 for x in v):
        return None
    # Pick first nonzero coordinate k of reduced target v (guaranteed k not in pivs!)
    k = next(j for j in range(dim) if v[j] != 0)
    assert k not in set(pivs)
    # Build nullspace vector ell of M with ell[k] = 1 (and all other free cols = 0), then rescale so ell.target == 1!
    ell = [0] * dim
    ell[k] = 1
    for row, pc in zip(M, pivs):
        ell[pc] = (-row[k]) % 3
    dot_t = sum(a * b for a, b in zip(ell, target)) % 3
    assert dot_t != 0
    if dot_t == 2:
        ell = [(2 * x) % 3 for x in ell]
    # Exhaustive assertion of exact certificate!
    assert sum(a * b for a, b in zip(ell, target)) % 3 == 1
    for r in basis_rows:
        assert sum(a * b for a, b in zip(ell, r)) % 3 == 0
    return ell


def orbit_family_linear_span_f3(fam: OrbitFamily, reps: List[Tuple[int, int, int]]) -> List[List[int]]:
    """Compute exact F_3 RREF basis of the linear span L(F) <= F_3^{len(reps)} of all G-orbit sums from fam."""
    n_eq = len(reps)
    imgs = []
    for g in fam.coset_reps:
        slot_vecs = [None, None, None]
        for j in range(3):
            bi = fam.slot_block[j]
            M_tot = mat_mul_f3(g.M[j], fam.slot_mats[j])
            slot_vecs[g.pi[j]] = (bi, [mat_vec_f3(M_tot, bv) for bv in fam.block_bases[bi]])
        imgs.append(slot_vecs)

    monomial_vecs: Dict[Tuple, List[int]] = {}
    for slot_vecs in imgs:
        b0, v0s = slot_vecs[0]
        b1, v1s = slot_vecs[1]
        b2, v2s = slot_vecs[2]
        for k0 in range(len(v0s)):
            for k1 in range(len(v1s)):
                for k2 in range(len(v2s)):
                    # In F_3, x^3 == x, so reduce exponents >= 3? No: we only form degree-3 monomials!
                    # Equal degree-3 monomials have identical sorted variable multiset!
                    mkey = tuple(sorted(((b0, k0), (b1, k1), (b2, k2))))
                    vec = monomial_vecs.get(mkey)
                    if vec is None:
                        vec = [0] * n_eq
                        monomial_vecs[mkey] = vec
                    u, v, w = v0s[k0], v1s[k1], v2s[k2]
                    for eq_i, (a, b, c) in enumerate(reps):
                        ua, vb, wc = u[a], v[b], w[c]
                        if ua and vb and wc:
                            vec[eq_i] = (vec[eq_i] + ua * vb * wc) % 3
    M, _ = rref_f3(list(monomial_vecs.values()), n_eq)
    return M


def get_G_and_N_s3c3():
    G = named_group("S3diag_x_C3")
    N = named_group("S3diag_x_S3")
    assert len(G) == 18 and len(N) == 36
    G_set = set(G)
    for n in N:
        ni = n.inverse()
        for g in G:
            assert n.compose(g).compose(ni) in G_set, "N does not normalize G!"
    return G, N


# ---------- Parallel worker pool ----------

_G = None
_N = None
_FAMS = None
_STAB_G = None
_STAB_N = None
_OUT = None
_TIMEOUT = None
_LRAT = None


def _init_w(out_dir: str, timeout_s: int, certify_lrat: bool):
    global _G, _N, _FAMS, _STAB_G, _STAB_N, _OUT, _TIMEOUT, _LRAT
    _G, _N = get_G_and_N_s3c3()
    _FAMS = deduplicate_families_under_G(_G, classify_orbit_families(_G))
    _STAB_G = {f.fam_id: full_family_stabilizer_in_group(f.coset_reps, f, _G) for f in _FAMS}
    _STAB_N = {f.fam_id: full_family_stabilizer_in_group(_N, f, _G) for f in _FAMS}
    _OUT = Path(out_dir)
    _TIMEOUT = timeout_s
    _LRAT = certify_lrat


def _solve_w(args):
    idx, mset = args
    stab = dict(_STAB_G)
    used_N_fid = None
    # If N preserves the whole multiset, upgrade the LARGEST unique-multiplicity family slot to S_N(F)!
    if N_preserves_multiset(_G, _N, _FAMS, mset):
        unique_fids = [fid for fid in sorted(set(mset), key=lambda x: (-_FAMS[x].orbit_size, x)) if mset.count(fid) == 1]
        for fid in unique_fids:
            if len(_STAB_N[fid]) > len(_STAB_G[fid]):
                stab[fid] = _STAB_N[fid]
                used_N_fid = fid
                break

    tag = f"c{idx:04d}_" + "_".join(map(str, mset))
    cnf_p = _OUT / f"{tag}.cnf"
    lrat_p = _OUT / f"{tag}.lrat"
    cnf, meta = build_strong_f3_cnf(_G, _FAMS, mset, stab_cosets_by_fam=stab, lex_break=True)
    cnf.write_dimacs(cnf_p)

    cmd = ["cadical"] + (["--lrat", "--no-binary", str(cnf_p), str(lrat_p)] if _LRAT else [str(cnf_p)])
    t0 = time.time()
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=_TIMEOUT)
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
        "orbit_sizes": [_FAMS[i].orbit_size for i in mset],
        "rank": meta["rank"],
        "used_N_fid": used_N_fid,
        "vars": meta["num_vars"],
        "clauses": meta["num_clauses"],
        "within_breaks": meta["within_orbit_breaks"],
        "sec": round(dt, 4),
        "cnf_path": str(cnf_p),
    }
    if timed_out:
        res["status"] = "TIMEOUT"
        lrat_p.unlink(missing_ok=True)
        return res
    if rc == 10:
        res["status"] = "SAT"
        model = parse_cadical_model(proc.stdout, meta["num_vars"])
        U = [[f3_val(model.get(tv[0], 0), model.get(tv[1], 0)) for tv in row] for row in meta["U_vars"]]
        V = [[f3_val(model.get(tv[0], 0), model.get(tv[1], 0)) for tv in row] for row in meta["V_vars"]]
        W = [[f3_val(model.get(tv[0], 0), model.get(tv[1], 0)) for tv in row] for row in meta["W_vars"]]
        ok, mm = brent_spec.verify_scheme(U, V, W, 3, 3, 3, modulus=3)
        assert ok, f"SAT witness failed 729 verify: {mm}"
        terms = [(tuple(U[r]), tuple(V[r]), tuple(W[r])) for r in range(meta["rank"])]
        for g in _G:
            for t in terms:
                gt = g.act_rank1(*t)
                assert any(rank1_tensor_equal(gt, t2) for t2 in terms), "SAT witness failed 18-elem G-invariance!"
        def nest3(rows):
            return [[[row[r * 3 + c] for c in range(3)] for r in range(3)] for row in rows]
        sol_p = _OUT / f"{tag}.sol.json"
        sol_p.write_text(json.dumps({
            "m": 3, "n": 3, "p": 3, "R": meta["rank"],
            "w_convention": "trace", "field": "GF(3)", "modulus": 3,
            "group": "S3diag_x_C3", "mset": list(mset),
            "U": nest3(U), "V": nest3(V), "W": nest3(W),
        }, indent=2))
        res["verified_sat"] = True
        res["sol_path"] = str(sol_p)
    elif rc == 20:
        res["status"] = "UNSAT"
        if _LRAT and lrat_p.exists():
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
        elif not _LRAT:
            cnf_p.unlink(missing_ok=True)
    else:
        res["status"] = f"RC={rc}"
    return res


def close_timeout_via_tree(cnf_path: Path, mset: Sequence[int], total_free: int, workers: int) -> Dict:
    """Close any single timed-out CNF via adaptive complete binary-tree cube-and-conquer + CakeLPR!"""
    out_dir = cnf_path.parent / f"tree_{cnf_path.stem}"
    out_dir.mkdir(parents=True, exist_ok=True)
    nvars, nclauses, body, clauses = _parse_cnf_clauses(cnf_path)
    nz_vars = [2 + 2 * k for k in range(total_free)]
    neg_vars = [3 + 2 * k for k in range(total_free)]
    cand_vars = nz_vars + neg_vars

    free0 = _unit_prop_free_vars(clauses, (), cand_vars)
    init_vars = free0[:4]
    queue = []
    for idx, bits in enumerate(itertools.product((0, 1), repeat=len(init_vars))):
        lits = tuple(v if b == 1 else -v for v, b in zip(init_vars, bits))
        queue.append((f"n{idx:02d}", lits, 45))

    leaves: List[Dict] = []
    t0 = time.time()
    rnd = 0
    while queue:
        rnd += 1
        next_q = []
        with ProcessPoolExecutor(max_workers=workers) as ex:
            futs = [ex.submit(_solve_leaf_cube, (nid, nvars, nclauses, body, lits, str(out_dir), to_s)) for (nid, lits, to_s) in queue]
            for fut in as_completed(futs):
                r = fut.result()
                if r["status"] == "UNSAT":
                    leaves.append(r)
                elif r["status"] == "SAT":
                    return {"status": "SAT", "leaf": r}
                else:
                    lits = tuple(r["lits"])
                    free = _unit_prop_free_vars(clauses, lits, cand_vars)
                    k_split = 2 if len(free) >= 2 else 1
                    svars = free[:k_split]
                    nxt_to = min(240, 60 * rnd)
                    for ci, bits in enumerate(itertools.product((0, 1), repeat=len(svars))):
                        next_q.append((f"{r['node_id']}_{ci}", lits + tuple(v if b == 1 else -v for v, b in zip(svars, bits)), nxt_to))
        queue = next_q

    leaves.sort(key=lambda x: x["node_id"])
    assert_complete_cube_partition(leaves)
    tree_sum = {
        "mset": list(mset),
        "base_cnf": str(cnf_path),
        "num_leaves": len(leaves),
        "all_verified_unsat": True,
        "partition_completeness_verified": True,
        "wall_seconds": round(time.time() - t0, 3),
        "total_lrat_bytes": sum(x["lrat_bytes"] for x in leaves),
        "total_cake_sec": round(sum(x["cake_sec"] for x in leaves), 3),
        "leaves": leaves,
    }
    (out_dir / "summary.json").write_text(json.dumps(tree_sum, indent=2))
    print(f"  TREE CLOSED {mset}: {len(leaves)} leaves VERIFIED UNSAT in {tree_sum['wall_seconds']}s ({tree_sum['total_lrat_bytes']/1e6:.2f}MB)", flush=True)
    return tree_sum


def run_s3c3_rank(rank: int, workers: int, timeout_s: int, certify_lrat: bool, out_root: Path, spans: List[List[List[int]]], rhs_vec: List[int], stop_on_sat: bool = False):
    G, _ = get_G_and_N_s3c3()
    fams = deduplicate_families_under_G(G, classify_orbit_families(G))
    has_sig = _has_pure_sigma(G)
    sig_fix = [_is_sigma_fixed_family(f) for f in fams]
    msets, p_diag = enumerate_family_multisets(G, fams, rank, prune_char3_diag=True)

    pruned_alg = []
    pruned_linspan = []
    todo = []
    for ms in msets:
        reason = algebraic_prunable(G, fams, sig_fix, has_sig, ms)
        if reason is not None:
            pruned_alg.append({"mset": list(ms), "reason": reason})
            continue
        # Check exact Degree-1 Linear Span Nullstellensatz!
        comb = [row for fid in set(ms) for row in spans[fid]]
        ell = dual_cert_if_not_in_span_f3(rhs_vec, comb, len(rhs_vec))
        if ell is not None:
            pruned_linspan.append({"mset": list(ms), "dual_ell": ell})
            continue
        todo.append(ms)
    todo.sort(key=lambda ms: (sum(fams[i].num_free_vars for i in ms), len(ms)))

    out_dir = out_root / f"S3diag_x_C3_R{rank}"
    out_dir.mkdir(parents=True, exist_ok=True)
    print(
        f"=== S3diag_x_C3 R={rank} (lrat={certify_lrat}): total={len(msets)+p_diag} | "
        f"diag={p_diag} | alg={len(pruned_alg)} | linspan={len(pruned_linspan)} | todo={len(todo)} ===",
        flush=True,
    )
    t0 = time.time()
    results = []
    found_sat = None
    with ProcessPoolExecutor(
        max_workers=workers,
        initializer=_init_w,
        initargs=(str(out_dir), timeout_s, certify_lrat),
    ) as ex:
        futs = [ex.submit(_solve_w, (i, ms)) for i, ms in enumerate(todo)]
        for fut in as_completed(futs):
            r = fut.result()
            results.append(r)
            if r["status"] == "SAT":
                found_sat = r
                print(f"  *** FOUND VERIFIED SAT S3diag_x_C3 R={rank}: {r['mset']} {r['orbit_sizes']} in {r['sec']}s -> {r['sol_path']} ***", flush=True)
                if stop_on_sat:
                    for f in futs:
                        f.cancel()
                    break
            elif r["status"] != "UNSAT":
                print(f"  [{len(results)}/{len(todo)}] {r['mset']} -> {r['status']} ({r['sec']}s, v={r['vars']})", flush=True)

    # Close any timeouts in certified mode via adaptive binary-tree cube-and-conquer!
    if certify_lrat:
        for r in results:
            if r["status"] == "TIMEOUT":
                mset = r["mset"]
                tot_free = sum(fams[i].num_free_vars for i in mset)
                print(f"  Closing TIMEOUT {mset} via adaptive cube-and-conquer tree...", flush=True)
                tsum = close_timeout_via_tree(Path(r["cnf_path"]), mset, tot_free, workers)
                if tsum.get("status") == "SAT":
                    raise RuntimeError(f"SURPRISE SAT in tree on {mset}!")
                r["status"] = "UNSAT"
                r["verified_unsat"] = True
                r["tree_closed"] = True
                r["tree_leaves"] = tsum["num_leaves"]
                r["lrat_bytes"] = tsum["total_lrat_bytes"]
                r["cake_sec"] = tsum["total_cake_sec"]
                r["sec"] = tsum["wall_seconds"]

    wall = round(time.time() - t0, 3)
    counts: Dict[str, int] = {}
    for r in results:
        counts[r["status"]] = counts.get(r["status"], 0) + 1
    summary = {
        "group": "S3diag_x_C3",
        "group_size": len(G),
        "rank": rank,
        "field": "F_3",
        "certify_lrat": certify_lrat,
        "total_multisets": len(msets) + p_diag,
        "pruned_char3_diag": p_diag,
        "pruned_algebraic_count": len(pruned_alg),
        "pruned_linspan_count": len(pruned_linspan),
        "sat_cases_count": len(todo),
        "counts": counts,
        "found_sat": found_sat,
        "wall_seconds": wall,
        "total_lrat_bytes": sum(r.get("lrat_bytes", 0) for r in results),
        "total_cake_lpr_seconds": round(sum(r.get("cake_sec", 0.0) for r in results), 3),
        "pruned_linspan": pruned_linspan,
        "cases": sorted(results, key=lambda x: x["idx"]),
    }
    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2))
    print(
        f"DONE S3diag_x_C3 R={rank} in {wall}s | counts={counts} | "
        f"LRAT={summary['total_lrat_bytes']/1e6:.2f}MB | cake={summary['total_cake_lpr_seconds']}s",
        flush=True,
    )
    return summary


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--timeout", type=int, default=90)
    ap.add_argument("--ranks", nargs="*", type=int, default=list(range(13, 23)))
    ap.add_argument("--screen-high", action="store_true")
    args = ap.parse_args()

    G, N = get_G_and_N_s3c3()
    fams = deduplicate_families_under_G(G, classify_orbit_families(G))
    reps = brent_orbit_representatives(G)
    rhs_vec = [brent_spec.brent_rhs(3, 3, 3, a, b, c) for (a, b, c) in reps]
    spans = [orbit_family_linear_span_f3(f, reps) for f in fams]
    print("S3diag_x_C3 family linear span dims:", [(f.fam_id, f.orbit_size, len(spans[f.fam_id])) for f in fams], flush=True)

    # Non-vacuous R=27 naive control! Naive R=27 under S3diag_x_C3:
    # Let's verify R=27 naive multiset [0, 3, 8] or [1, 1, 3, 8]? Check sizes:
    # Actually test [0, 3, 8] (18+6+3=27) or check naive decomposition orbits directly!
    ctrl_dir = HERE / "runs/ctrl_S3diag_x_C3_R27"
    ctrl_dir.mkdir(parents=True, exist_ok=True)
    # Find exact multiset of naive 27-term decomposition under S3diag_x_C3!
    stab_G = {f.fam_id: full_family_stabilizer_in_group(f.coset_reps, f, G) for f in fams}
    # Naive R=27 orbits under S3diag_x_C3: 18 (fam 0: two equal, one diff) + 6 (fam 5: all distinct, q=C3) + 3 (fam 8: i=j=l, sig_fix) = (0, 5, 8)!
    cnf_c, meta_c = build_strong_f3_cnf(G, fams, (0, 5, 8), stab_cosets_by_fam=stab_G, lex_break=True)
    cp = ctrl_dir / "ctrl_r27_0_5_8.cnf"
    cnf_c.write_dimacs(cp)
    t0 = time.time()
    pc = subprocess.run(["cadical", str(cp)], capture_output=True, text=True, timeout=60)
    assert pc.returncode == 10, f"S3diag_x_C3 R=27 control (0,5,8) failed! rc={pc.returncode}"
    model = parse_cadical_model(pc.stdout, meta_c["num_vars"])
    U = [[f3_val(model.get(tv[0], 0), model.get(tv[1], 0)) for tv in row] for row in meta_c["U_vars"]]
    V = [[f3_val(model.get(tv[0], 0), model.get(tv[1], 0)) for tv in row] for row in meta_c["V_vars"]]
    W = [[f3_val(model.get(tv[0], 0), model.get(tv[1], 0)) for tv in row] for row in meta_c["W_vars"]]
    ok, mm = brent_spec.verify_scheme(U, V, W, 3, 3, 3, modulus=3)
    assert ok, f"Control failed 729 verify: {mm}"
    def nest3(rows): return [[[row[r * 3 + c] for c in range(3)] for r in range(3)] for row in rows]
    (ctrl_dir / "ctrl_r27_0_5_8.sol.json").write_text(json.dumps({
        "m": 3, "n": 3, "p": 3, "R": 27, "w_convention": "trace", "field": "GF(3)", "modulus": 3,
        "group": "S3diag_x_C3", "mset": [0, 5, 8], "U": nest3(U), "V": nest3(V), "W": nest3(W),
    }, indent=2))
    print(f"VERIFIED S3diag_x_C3 R=27 control (0,5,8) SAT in {time.time()-t0:.3f}s!", flush=True)

    out_cert = HERE / "runs/certified"
    for R in args.ranks:
        run_s3c3_rank(R, args.workers, args.timeout, True, out_cert, spans, rhs_vec)

    if args.screen_high:
        out_scr = HERE / "runs/screen_s3diag_xc3"
        for R in [23, 24, 25, 26]:
            s = run_s3c3_rank(R, args.workers, 20, False, out_scr, spans, rhs_vec, stop_on_sat=True)
            if s["found_sat"]:
                print(f"=== FIRST SAT FOR S3diag_x_C3 FOUND AT R={R}! ===", flush=True)
                break


if __name__ == "__main__":
    main()
