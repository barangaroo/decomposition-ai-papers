#!/usr/bin/env python3
"""Upgraded parallel certified SAT/LRAT engine for G-invariant <3,3,3> over F_3.

Adds three mathematically proved accelerations on top of sym_sat_solver.py:
  1. Sound within-orbit representative canonicalization (S(F) support-lex breaking):
     For any monomial group G and orbit family F, computes exact family stabilizer
     S(F) = {g in G : g(F) == F} and enforces nz(u,v,w) <=_lex nz(g(u,v,w)) over all
     cosets of H in S(F). Zero conflict with sign-canonicalization (since nz is sign-invariant!).
  2. Exact algebraic pre-filters (all proved mathematically, optional --no-algebraic-prune
     to certify even algebraically-impossible cases via LRAT if desired!):
     - Linear-span concision check: union of all orbit slot-0 subspaces must span F_3^9!
     - Char-3 Frobenius diagonal check (when sigma in G): I_3 must lie in span of sigma-fixed terms!
     - Cartan 3-form lower bound (when sigma in G): total non-sigma-fixed terms must be >= 12 (k >= 4)!
  3. Parallel multi-core worker pool (run under `heavy.py --cores N`) with `cadical --lrat --no-binary`
     and independent formal verification by `cake_lpr` (`s VERIFIED UNSAT`) on EVERY UNSAT case!
"""

from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import itertools
import json
import os
import subprocess
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
import brent_spec
from encode_f2 import parse_cadical_model
from encode_f3 import F3CNFBuilder, TVar, f3_val
from sym_group_engine import (
    GroupElem,
    ID_ELEM,
    OrbitFamily,
    classify_orbit_families,
    eye_f3,
    mat_mul_f3,
    mat_vec_f3,
    named_group,
    rank1_tensor_equal,
)
from sym_sat_solver import (
    _has_pure_sigma,
    _is_sigma_fixed_family,
    _subspace_span_set,
    brent_orbit_representatives,
    deduplicate_families_under_G,
    enumerate_family_multisets,
)


def _is_monomial_group(G: List[GroupElem]) -> bool:
    for g in G:
        for s in range(3):
            for col in range(9):
                nz = [row for row in range(9) if g.M[s][row][col] != 0]
                if len(nz) != 1:
                    return False
    return True


def _monomial_perm_27(g: GroupElem) -> List[int]:
    """Return length-27 permutation p such that (g(u,v,w))_idx has same support as (u,v,w)_{p[idx]}."""
    p = [-1] * 27
    for s in range(3):
        dest_s = g.pi[s]
        for row in range(9):
            nz = [col for col in range(9) if g.M[s][row][col] != 0]
            assert len(nz) == 1
            p[dest_s * 9 + row] = s * 9 + nz[0]
    assert sorted(p) == list(range(27))
    return p


def family_stabilizer_cosets(G: List[GroupElem], fam: OrbitFamily) -> List[GroupElem]:
    """Compute exact coset representatives of H inside S(F) = {g in G : g(F) == F} (excluding H itself).

    Only returns non-identity cosets that actually permute the 27-bit support vector non-trivially!
    """
    if fam.quotient_type not in ("1", "C3"):
        return []
    # Find H = stabilizer of a generic element in F? Actually we have fam.coset_reps of H in G;
    # let's check which g in fam.coset_reps (with g != id) map F bijectively onto F!
    stab_reps: List[GroupElem] = []
    if fam.quotient_type == "1":
        spans = [_subspace_span_set(b) for b in fam.block_bases]
        for g in fam.coset_reps:
            if g == ID_ELEM:
                continue
            ok = True
            for j in range(3):
                img = [mat_vec_f3(g.M[j], vec) for vec in fam.block_bases[j]]
                if _subspace_span_set(img) != spans[g.pi[j]]:
                    ok = False
                    break
            if ok:
                stab_reps.append(g)
    elif fam.quotient_type == "C3":
        span0 = _subspace_span_set(fam.block_bases[0])
        for g in fam.coset_reps:
            if g == ID_ELEM:
                continue
            img0 = []
            ok = True
            for v in fam.block_bases[0]:
                t0 = mat_vec_f3(fam.slot_mats[0], v)
                t1 = mat_vec_f3(fam.slot_mats[1], v)
                t2 = mat_vec_f3(fam.slot_mats[2], v)
                y0, y1, y2 = g.act_rank1(t0, t1, t2)
                fy1 = mat_vec_f3(fam.slot_mats[1], y0)
                fy2 = mat_vec_f3(fam.slot_mats[2], y0)
                if not (
                    rank1_tensor_equal((y0, y1, y2), (y0, fy1, fy2))
                    or rank1_tensor_equal(
                        (y0, y1, y2),
                        (tuple((-x) % 3 for x in y0), tuple((-x) % 3 for x in fy1), tuple((-x) % 3 for x in fy2)),
                    )
                ):
                    ok = False
                    break
                img0.append(y0)
            if ok and _subspace_span_set(img0) == span0:
                stab_reps.append(g)
    return stab_reps


def build_strong_f3_cnf(
    G: List[GroupElem],
    families: List[OrbitFamily],
    family_multiset: Sequence[int],
    stab_cosets_by_fam: Optional[Dict[int, List[GroupElem]]] = None,
    lex_break: bool = True,
) -> Tuple[F3CNFBuilder, Dict]:
    """Build exact F_3 CNF with sound within-orbit S(F) support-lex breaking + slot lex breaking."""
    cnf = F3CNFBuilder()
    const_zero = cnf.new_var()
    cnf.add_unit(-const_zero)
    TV_ZERO: TVar = (const_zero, const_zero)

    neg_cache: Dict[TVar, TVar] = {}
    sq_cache: Dict[TVar, TVar] = {}
    mul2_cache: Dict[Tuple[TVar, TVar], TVar] = {}
    mul3_cache: Dict[Tuple[TVar, TVar, TVar], TVar] = {}

    def tneg(x: TVar) -> TVar:
        if x == TV_ZERO:
            return TV_ZERO
        if x not in neg_cache:
            neg_cache[x] = cnf.add_tneg(x)
        return neg_cache[x]

    def tlincomb(coeffs: Sequence[int], tvars: Sequence[TVar]) -> TVar:
        terms = []
        for c, v in zip(coeffs, tvars):
            cm = c % 3
            if cm == 1:
                terms.append(v)
            elif cm == 2:
                terms.append(tneg(v))
        if not terms:
            return TV_ZERO
        if len(terms) == 1:
            return terms[0]
        cur = list(terms)
        while len(cur) > 1:
            nxt = []
            i = 0
            while i < len(cur):
                if i + 1 < len(cur):
                    nxt.append(cnf.add_tadd(cur[i], cur[i + 1]))
                    i += 2
                else:
                    nxt.append(cur[i])
                    i += 1
            cur = nxt
        return cur[0]

    def get_sq(x: TVar) -> TVar:
        if x == TV_ZERO:
            return TV_ZERO
        if x not in sq_cache:
            sq_cache[x] = (x[0], const_zero)
        return sq_cache[x]

    def get_prod2(x: TVar, y: TVar) -> TVar:
        if x == TV_ZERO or y == TV_ZERO:
            return TV_ZERO
        if x == y:
            return get_sq(x)
        key = (x, y) if x <= y else (y, x)
        if key not in mul2_cache:
            mul2_cache[key] = cnf.add_tmul(key[0], key[1])
        return mul2_cache[key]

    def get_prod3(x: TVar, y: TVar, z: TVar) -> TVar:
        if x == TV_ZERO or y == TV_ZERO or z == TV_ZERO:
            return TV_ZERO
        key = tuple(sorted((x, y, z)))
        if key[0] == key[1] == key[2]:
            return key[0]
        if key not in mul3_cache:
            p2 = get_prod2(key[0], key[1])
            mul3_cache[key] = cnf.add_tmul(p2, key[2])
        return mul3_cache[key]

    is_mon = _is_monomial_group(G)
    if stab_cosets_by_fam is None and lex_break and is_mon:
        stab_cosets_by_fam = {fid: family_stabilizer_cosets(G, families[fid]) for fid in set(family_multiset)}

    expanded_terms: List[Tuple[List[TVar], List[TVar], List[TVar]]] = []
    slot_free_vars_by_fam: Dict[int, List[List[TVar]]] = {}
    R = 0
    within_orbit_breaks = 0

    for fid in sorted(family_multiset):
        fam = families[fid]
        R += fam.orbit_size
        block_coords: List[List[TVar]] = [[cnf.new_tvar() for _ in range(len(b))] for b in fam.block_bases]
        flat_coords = [tv for blk in block_coords for tv in blk]
        slot_free_vars_by_fam.setdefault(fid, []).append(flat_coords)

        # Build representative (u, v, w) at coset g = ID_ELEM (or first coset rep; let's ensure ID_ELEM is first!)
        rep_terms_for_slot = []
        for g in fam.coset_reps:
            term_slots: List[Optional[List[TVar]]] = [None, None, None]
            for j in range(3):
                bi = fam.slot_block[j]
                M_tot = mat_mul_f3(g.M[j], fam.slot_mats[j])
                cols = [mat_vec_f3(M_tot, bv) for bv in fam.block_bases[bi]]
                dest_slot = g.pi[j]
                vec_tv: List[TVar] = []
                for row_i in range(9):
                    coeffs = [cols[k][row_i] for k in range(len(cols))]
                    vec_tv.append(tlincomb(coeffs, block_coords[bi]))
                term_slots[dest_slot] = vec_tv
            triple = (term_slots[0], term_slots[1], term_slots[2])
            expanded_terms.append(triple)  # type: ignore
            if g == ID_ELEM:
                rep_terms_for_slot.append(triple)

        if lex_break:
            # 1. Within-orbit S(F) support-lex breaking (100% sound, sign-invariant!)
            if is_mon and stab_cosets_by_fam and stab_cosets_by_fam.get(fid):
                assert len(rep_terms_for_slot) == 1
                u0, v0, w0 = rep_terms_for_slot[0]
                nz27 = [x[0] for x in u0] + [x[0] for x in v0] + [x[0] for x in w0]
                for g in stab_cosets_by_fam[fid]:
                    perm = _monomial_perm_27(g)
                    nz_g = [nz27[perm[idx]] for idx in range(27)]
                    if nz_g != nz27:
                        cnf.add_lex_leq(nz27, nz_g)
                        within_orbit_breaks += 1
            # 2. Sign canonicalization on blocks 0, 1 (q=1) or block 0 (q=Z2): zero conflict with nz27!
            if fam.quotient_type == "1":
                for bi in (0, 1):
                    vec = block_coords[bi]
                    for i in range(len(vec)):
                        cnf.add_clause([vec[j][0] for j in range(i)] + [-vec[i][1]])
            elif fam.quotient_type == "Z2":
                vec = block_coords[0]
                for i in range(len(vec)):
                    cnf.add_clause([vec[j][0] for j in range(i)] + [-vec[i][1]])

    assert len(expanded_terms) == R

    # 3. Lex order among identical family slots
    if lex_break:
        for fid, slot_list in slot_free_vars_by_fam.items():
            for i in range(len(slot_list) - 1):
                cnf.add_tvec_lex_leq(slot_list[i], slot_list[i + 1])

    # Brent equations on G-orbit representatives
    reps = brent_orbit_representatives(G)
    for (a_i, b_i, c_i) in reps:
        rhs = brent_spec.brent_rhs(3, 3, 3, a_i, b_i, c_i)
        counts: Dict[TVar, int] = {}
        for Uv, Vv, Wv in expanded_terms:
            q = get_prod3(Uv[a_i], Vv[b_i], Wv[c_i])
            if q == TV_ZERO:
                continue
            counts[q] = counts.get(q, 0) + 1
        active: List[TVar] = []
        for q, cnt in counts.items():
            rem = cnt % 3
            if rem == 1:
                active.append(q)
            elif rem == 2:
                active.append(tneg(q))
        cnf.add_tsum_eq_const(active, rhs, tree=True)

    meta = {
        "group_size": len(G),
        "family_multiset": list(sorted(family_multiset)),
        "rank": R,
        "num_orbit_eqs": len(reps),
        "within_orbit_breaks": within_orbit_breaks,
        "num_vars": cnf.num_vars,
        "num_clauses": len(cnf.clauses),
        "U_vars": [t[0] for t in expanded_terms],
        "V_vars": [t[1] for t in expanded_terms],
        "W_vars": [t[2] for t in expanded_terms],
    }
    return cnf, meta


def algebraic_prunable(
    G: List[GroupElem],
    families: List[OrbitFamily],
    sig_fixed: List[bool],
    has_sig: bool,
    mset: Tuple[int, ...],
) -> Optional[str]:
    """Return exact proved algebraic impossibility reason, or None if must check via SAT.

    1. Cartan 3-form lower bound (proved Theorem, when sigma in G):
       Sum of sizes of non-sigma-fixed orbits must be >= 12 (i.e. k >= 4 free C_3-orbits).
    2. Concision span check:
       Union of slot-0 spans across all orbits in mset must have dimension 9 over F_3.
    """
    if has_sig:
        non_fix_terms = sum(families[i].orbit_size for i in mset if not sig_fixed[i])
        assert non_fix_terms % 3 == 0
        if non_fix_terms < 12:
            return f"cartan_k={non_fix_terms // 3}<4"
        fix_terms = sum(families[i].orbit_size for i in mset if sig_fixed[i])
        if fix_terms == 0:
            return "char3_frobenius_m=0"
    # Concision check: slot 0 span must be 9
    vecs = []
    for fid in set(mset):
        fam = families[fid]
        for g in fam.coset_reps:
            # Find which original slot j lands in dest_slot 0
            j0 = g.pi.index(0)
            bi = fam.slot_block[j0]
            M_tot = mat_mul_f3(g.M[j0], fam.slot_mats[j0])
            for bv in fam.block_bases[bi]:
                vecs.append(mat_vec_f3(M_tot, bv))
    if len(_subspace_span_set(vecs)) < 9:
        return f"concision_span<9"
    return None


# Global worker state for ProcessPoolExecutor
_W_G = None
_W_FAMS = None
_W_STAB = None
_W_OUT = None
_W_TIMEOUT = None
_W_LRAT = None
_W_KEEP_LRAT = None


def _init_worker(gname: str, out_dir: str, timeout_s: int, certify_lrat: bool, keep_lrat: bool):
    global _W_G, _W_FAMS, _W_STAB, _W_OUT, _W_TIMEOUT, _W_LRAT, _W_KEEP_LRAT
    _W_G = named_group(gname)
    _W_FAMS = deduplicate_families_under_G(_W_G, classify_orbit_families(_W_G))
    _W_STAB = {f.fam_id: family_stabilizer_cosets(_W_G, f) for f in _W_FAMS}
    _W_OUT = Path(out_dir)
    _W_TIMEOUT = timeout_s
    _W_LRAT = certify_lrat
    _W_KEEP_LRAT = keep_lrat


def _worker_solve(args_tuple: Tuple[int, Tuple[int, ...]]) -> Dict:
    idx, mset = args_tuple
    tag = f"c{idx:04d}_" + "_".join(str(x) for x in mset)
    prefix = _W_OUT / tag
    cnf, meta = build_strong_f3_cnf(_W_G, _W_FAMS, mset, stab_cosets_by_fam=_W_STAB, lex_break=True)
    cnf_path = Path(str(prefix) + ".cnf")
    lrat_path = Path(str(prefix) + ".lrat")
    cnf.write_dimacs(cnf_path)

    cmd = ["cadical"]
    if _W_LRAT:
        cmd += ["--lrat", "--no-binary", str(cnf_path), str(lrat_path)]
    else:
        cmd += [str(cnf_path)]

    t0 = time.time()
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=_W_TIMEOUT)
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
        "orbit_sizes": [_W_FAMS[i].orbit_size for i in mset],
        "rank": meta["rank"],
        "vars": meta["num_vars"],
        "clauses": meta["num_clauses"],
        "within_breaks": meta["within_orbit_breaks"],
        "sec": round(dt, 4),
    }
    if timed_out:
        res["status"] = "TIMEOUT"
        cnf_path.unlink(missing_ok=True)
        lrat_path.unlink(missing_ok=True)
        return res
    if rc == 10:
        res["status"] = "SAT"
        model = parse_cadical_model(proc.stdout, meta["num_vars"])
        U = [[f3_val(model.get(tv[0], 0), model.get(tv[1], 0)) for tv in row] for row in meta["U_vars"]]
        V = [[f3_val(model.get(tv[0], 0), model.get(tv[1], 0)) for tv in row] for row in meta["V_vars"]]
        W = [[f3_val(model.get(tv[0], 0), model.get(tv[1], 0)) for tv in row] for row in meta["W_vars"]]
        ok, mm = brent_spec.verify_scheme(U, V, W, 3, 3, 3, modulus=3)
        assert ok, f"SAT witness FAILED full 729 Brent check! {mm}"
        res["verified_sat"] = True
        # Export in BOTH flat and verifier's exact nested 3x3 JSON schema!
        def nest3(rows):
            return [[[row[r * 3 + c] for c in range(3)] for r in range(3)] for row in rows]
        sol_path = Path(str(prefix) + ".sol.json")
        sol_path.write_text(
            json.dumps(
                {
                    "m": 3, "n": 3, "p": 3, "R": meta["rank"],
                    "w_convention": "trace",
                    "field": "GF(3)", "modulus": 3,
                    "mset": list(mset),
                    "U": nest3(U), "V": nest3(V), "W": nest3(W),
                },
                indent=2,
            )
        )
        res["sol_path"] = str(sol_path)
    elif rc == 20:
        res["status"] = "UNSAT"
        if _W_LRAT and lrat_path.exists():
            res["lrat_bytes"] = lrat_path.stat().st_size
            t1 = time.time()
            ck = subprocess.run(["cake_lpr", str(cnf_path), str(lrat_path)], capture_output=True, text=True)
            res["cake_sec"] = round(time.time() - t1, 4)
            out = (ck.stdout + ck.stderr).strip()
            assert "s VERIFIED UNSAT" in out, f"cake_lpr failed on {cnf_path}: {out}"
            res["verified_unsat"] = True
            if not _W_KEEP_LRAT:
                # Keep CNF for reproducibility, remove huge LRAT after verified if requested (or keep small ones!)
                if res["lrat_bytes"] > 2_000_000:
                    lrat_path.unlink(missing_ok=True)
                    res["lrat_pruned_large"] = True
    else:
        res["status"] = f"RC={rc}"
    return res


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--group", required=True)
    ap.add_argument("--rank", type=int, required=True)
    ap.add_argument("--workers", type=int, default=1)
    ap.add_argument("--timeout", type=int, default=30)
    ap.add_argument("--no-lrat", action="store_true")
    ap.add_argument("--keep-all-lrat", action="store_true")
    ap.add_argument("--no-algebraic-prune", action="store_true")
    ap.add_argument("--out-dir", default="runs/certified")
    args = ap.parse_args()

    G = named_group(args.group)
    fams = deduplicate_families_under_G(G, classify_orbit_families(G))
    has_sig = _has_pure_sigma(G)
    sig_fixed = [_is_sigma_fixed_family(f) for f in fams]
    msets, pruned_diag = enumerate_family_multisets(G, fams, args.rank, prune_char3_diag=not args.no_algebraic_prune)

    pruned_alg = []
    todo = []
    for ms in msets:
        reason = None if args.no_algebraic_prune else algebraic_prunable(G, fams, sig_fixed, has_sig, ms)
        if reason is not None:
            pruned_alg.append({"mset": list(ms), "orbit_sizes": [fams[i].orbit_size for i in ms], "reason": reason})
        else:
            todo.append(ms)

    # Sort easiest (smallest total free vars) first
    todo.sort(key=lambda ms: (sum(fams[i].num_free_vars for i in ms), len(ms)))

    out_dir = Path(args.out_dir) / f"{args.group}_R{args.rank}"
    out_dir.mkdir(parents=True, exist_ok=True)
    print(
        f"=== {args.group} (|G|={len(G)}) R={args.rank}: {len(msets)+pruned_diag} total multisets | "
        f"{pruned_diag} char3-diag + {len(pruned_alg)} alg-pruned | {len(todo)} SAT cases | workers={args.workers} ===",
        flush=True,
    )

    t_start = time.time()
    results = []
    if args.workers <= 1:
        _init_worker(args.group, str(out_dir), args.timeout, not args.no_lrat, args.keep_all_lrat)
        for idx, ms in enumerate(todo):
            r = _worker_solve((idx, ms))
            results.append(r)
            if (idx + 1) % 25 == 0 or r["status"] != "UNSAT" or idx + 1 == len(todo):
                print(f"  [{idx+1}/{len(todo)}] {r['mset']} {r['orbit_sizes']} -> {r['status']} ({r['sec']}s, v={r['vars']})", flush=True)
    else:
        with ProcessPoolExecutor(
            max_workers=args.workers,
            initializer=_init_worker,
            initargs=(args.group, str(out_dir), args.timeout, not args.no_lrat, args.keep_all_lrat),
        ) as ex:
            futs = [ex.submit(_worker_solve, (idx, ms)) for idx, ms in enumerate(todo)]
            done = 0
            for fut in as_completed(futs):
                r = fut.result()
                results.append(r)
                done += 1
                if done % 25 == 0 or r["status"] != "UNSAT" or done == len(todo):
                    print(f"  [{done}/{len(todo)}] {r['mset']} {r['orbit_sizes']} -> {r['status']} ({r['sec']}s, v={r['vars']})", flush=True)

    wall = round(time.time() - t_start, 3)
    counts = {}
    total_lrat_bytes = 0
    total_cake_sec = 0.0
    for r in results:
        counts[r["status"]] = counts.get(r["status"], 0) + 1
        total_lrat_bytes += r.get("lrat_bytes", 0)
        total_cake_sec += r.get("cake_sec", 0.0)

    summary = {
        "group": args.group,
        "group_size": len(G),
        "rank": args.rank,
        "field": "F_3",
        "num_dedup_families": len(fams),
        "families": [{"id": f.fam_id, "size": f.orbit_size, "free": f.num_free_vars, "sig_fixed": sig_fixed[f.fam_id], "desc": f.desc} for f in fams],
        "total_multisets": len(msets) + pruned_diag,
        "pruned_char3_diag": pruned_diag,
        "pruned_algebraic_count": len(pruned_alg),
        "sat_cases_count": len(todo),
        "counts": counts,
        "wall_seconds": wall,
        "total_lrat_bytes": total_lrat_bytes,
        "total_cake_lpr_seconds": round(total_cake_sec, 3),
        "pruned_algebraic": pruned_alg,
        "cases": sorted(results, key=lambda x: x["idx"]),
    }
    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2))
    print(f"DONE {args.group} R={args.rank} in {wall}s | counts={counts} | total_lrat={total_lrat_bytes/1e6:.2f}MB", flush=True)


if __name__ == "__main__":
    main()
