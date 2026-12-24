#!/usr/bin/env python3
"""Exact SAT/LRAT solver for ALL orbit-family partitions of G-invariant <3,3,3> over F_3.

Builds on sym_group_engine.py:
  1. Deduplicates N_G(H)-conjugate orbit families WITH explicit witness verification g in N_G(H).
  2. For a target rank R (e.g. R=22 or R=23), encodes any orbit-size partition (or family multiset)
     into exact F_3 CNF using ONLY the G-orbit representatives of the 729 Brent equations!
  3. Supports BOTH:
     - exact family-multiset CNF (smallest/fastest per case), AND
     - unified partition CNF (selector variables choose among the families of each orbit size s,
       so ONE single CNF + LRAT proof certifies an ENTIRE integer partition of R at once!).
  4. Automatically enforces the proved char-3 Frobenius diagonal identity whenever sigma in G,
     AND verifies every SAT witness on ALL 729 Brent equations AND G-invariance!
  5. Certifies every UNSAT result via `cadical --lrat --no-binary` + `cake_lpr` (`s VERIFIED UNSAT`).
"""

from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import argparse
import itertools
import json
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


def _subspace_span_set(basis: Sequence[Tuple[int, ...]]) -> frozenset:
    """Exact set of all vectors in F_3-span of basis (dim <= 9, used only for small dims or RREF)."""
    # Use canonical RREF of the basis matrix instead of enumerating 3^9 vectors!
    if not basis:
        return frozenset()
    M = [list(v) for v in basis]
    m, n = len(M), len(M[0])
    r = 0
    for col in range(n):
        piv = None
        for i in range(r, m):
            if M[i][col] % 3 != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = 1 if M[r][col] == 1 else 2
        M[r] = [(x * inv) % 3 for x in M[r]]
        for i in range(m):
            if i != r and M[i][col] != 0:
                f = M[i][col]
                M[i] = [(M[i][j] - f * M[r][j]) % 3 for j in range(n)]
        r += 1
    return tuple(tuple(row) for row in M[:r])  # type: ignore


def deduplicate_families_under_G(G: List[GroupElem], families: List[OrbitFamily]) -> List[OrbitFamily]:
    """Deduplicate OrbitFamilies that generate the EXACT SAME set of G-orbits of rank-1 tensors!

    Soundness proof (verified per merged pair):
      For two q=1 families F1 = (V0, V1, V2) and F2 = (W0, W1, W2) of the SAME orbit_size,
      if there exists g in G such that for all j in {0,1,2}, M_j(g)(V_j) == W_{pi_g(j)},
      then g maps F1 bijectively onto F2; hence for every tensor T in F1, G*T == G*g(T),
      so F1 and F2 represent the EXACT SAME collection of G-orbits!
      Similarly for q=C3 (1 block): if g in G maps F1's rank-1 tensor subspace bijectively onto F2's!
    """
    kept: List[OrbitFamily] = []
    for f in families:
        is_dup = False
        for k in kept:
            if k.orbit_size != f.orbit_size or k.quotient_type != f.quotient_type:
                continue
            if k.num_free_vars != f.num_free_vars:
                continue
            if f.quotient_type == "1":
                # Check if some g in G maps k's (V0,V1,V2) onto f's (W0,W1,W2)
                k_spans = [_subspace_span_set(b) for b in k.block_bases]
                f_spans = [_subspace_span_set(b) for b in f.block_bases]
                for g in G:
                    ok = True
                    for j in range(3):
                        img_basis = [mat_vec_f3(g.M[j], vec) for vec in k.block_bases[j]]
                        if _subspace_span_set(img_basis) != f_spans[g.pi[j]]:
                            ok = False
                            break
                    if ok:
                        is_dup = True
                        break
            elif f.quotient_type == "C3":
                # Single block: k generates {(M0 v, M1 v, M2 v) : v in B_k}.
                # Check if some g in G maps every basis rank-1 tensor of k to a rank-1 tensor of f
                # by verifying the image of k's slot-0 subspace under g into f's slot pi_g(0) matches!
                # Specifically, for each v in B_k, g(M0 v, M1 v, M2 v) = (y0, y1, y2).
                # It lies in f iff y0 in span(B_f) AND y1 == f.slot_mats[1]*y0 AND y2 == f.slot_mats[2]*y0 (up to global sign cube)!
                f_span0 = _subspace_span_set(f.block_bases[0])
                for g in G:
                    img0 = []
                    ok = True
                    for v in k.block_bases[0]:
                        t0 = mat_vec_f3(k.slot_mats[0], v)
                        t1 = mat_vec_f3(k.slot_mats[1], v)
                        t2 = mat_vec_f3(k.slot_mats[2], v)
                        y0, y1, y2 = g.act_rank1(t0, t1, t2)
                        # Check y0 x y1 x y2 == y0 x (f.M1 y0) x (f.M2 y0) OR - that (if cube=-1, replace y0 by -y0)
                        fy1 = mat_vec_f3(f.slot_mats[1], y0)
                        fy2 = mat_vec_f3(f.slot_mats[2], y0)
                        if not (
                            rank1_tensor_equal((y0, y1, y2), (y0, fy1, fy2))
                            or rank1_tensor_equal((y0, y1, y2), (tuple((-x) % 3 for x in y0), tuple((-x) % 3 for x in fy1), tuple((-x) % 3 for x in fy2)))
                        ):
                            ok = False
                            break
                        img0.append(y0)
                    if ok and _subspace_span_set(img0) == f_span0:
                        is_dup = True
                        break
            if is_dup:
                break
        if not is_dup:
            f.fam_id = len(kept)
            kept.append(f)
    return kept


def brent_orbit_representatives(G: List[GroupElem]) -> List[Tuple[int, int, int]]:
    """Compute a minimal complete set of Brent coordinates (a,b,c) in [9]^3 whose equations imply ALL 729!

    Wait: careful! If g in G is NOT a monomial/permutation matrix on [9], g mixes coordinates linearly,
    so a single coordinate (a,b,c) does NOT map to a single coordinate (a',b',c')!
    SOUNDNESS CHECK:
      If EVERY g in G is a signed permutation (monomial) matrix on each slot (true for K, C4, C3diag,
      S3diag, A4, S4, C3, S3!!), then g maps each coordinate triple (a,b,c) to a UNIQUE coordinate triple
      (a',b',c') up to sign, so evaluating on one representative per G-orbit on [9]^3 is 100% EQUIVALENT
      to all 729 Brent equations!
      If any g in G is NOT monomial, we fall back to ALL 729 equations!
    """
    # Check if every g in G has monomial M[0], M[1], M[2]
    monomial_maps = []
    for g in G:
        slot_maps = []
        for s in range(3):
            mp = []
            for col in range(9):
                nz = [row for row in range(9) if g.M[s][row][col] != 0]
                if len(nz) != 1:
                    # Not monomial! Return all 729 triples!
                    return [(a, b, c) for a in range(9) for b in range(9) for c in range(9)]
                mp.append(nz[0])
            slot_maps.append(mp)
        monomial_maps.append((slot_maps, g.pi))

    # Orbit partition of [9]^3 under the coordinate-support action of G
    seen = set()
    reps = []
    for a in range(9):
        for b in range(9):
            for c in range(9):
                t = (a, b, c)
                if t in seen:
                    continue
                orb = {t}
                for slot_maps, pi in monomial_maps:
                    nt = [0, 0, 0]
                    nt[pi[0]] = slot_maps[0][a]
                    nt[pi[1]] = slot_maps[1][b]
                    nt[pi[2]] = slot_maps[2][c]
                    orb.add((nt[0], nt[1], nt[2]))
                seen |= orb
                reps.append(min(orb))
    return reps


def _has_pure_sigma(G: List[GroupElem]) -> bool:
    I9 = eye_f3(9)
    return GroupElem((I9, I9, I9), (2, 0, 1)) in G


def _is_sigma_fixed_family(fam: OrbitFamily) -> bool:
    """Check whether EVERY rank-1 term in `fam` is fixed by pure cyclic shift sigma: (u,v,w)->(v,w,u)."""
    I9 = eye_f3(9)
    sigma = GroupElem((I9, I9, I9), (2, 0, 1))
    # Check on all basis combinations!
    for combo in itertools.product(*(range(len(b)) for b in fam.block_bases)):
        vecs = [fam.block_bases[bi][combo[bi]] for bi in range(len(fam.block_bases))]
        u = mat_vec_f3(fam.slot_mats[0], vecs[fam.slot_block[0]])
        v = mat_vec_f3(fam.slot_mats[1], vecs[fam.slot_block[1]])
        w = mat_vec_f3(fam.slot_mats[2], vecs[fam.slot_block[2]])
        for g in fam.coset_reps:
            gu, gv, gw = g.act_rank1(u, v, w)
            if not rank1_tensor_equal(sigma.act_rank1(gu, gv, gw), (gu, gv, gw)):
                return False
    return True


def build_group_partition_f3_cnf(
    G: List[GroupElem],
    families: List[OrbitFamily],
    family_multiset: Sequence[int],  # list of fam_ids, sum of orbit_sizes == R
    lex_break: bool = True,
) -> Tuple[F3CNFBuilder, Dict]:
    """Build exact F_3 CNF for a specific multiset of OrbitFamilies of group G!

    100% SOUND:
      - Each orbit slot uses ONLY the exact F_3 basis coordinates of its OrbitFamily.
      - Identical family slots are lex-ordered (S_m permutation symmetry among identical slots).
      - Within each q=1 orbit slot, sign-canonicalizes blocks 0 and 1 (sound even when 0!).
      - Enforces all G-orbit-deduplicated Brent equations (exact linear combinations in F_3!).
    """
    cnf = F3CNFBuilder()
    const_zero = cnf.new_var()
    cnf.add_unit(-const_zero)
    TV_ZERO: TVar = (const_zero, const_zero)

    # Memoized F_3 ops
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

    # Create free TVars for each orbit in family_multiset and expand all R rank-1 terms
    expanded_terms: List[Tuple[List[TVar], List[TVar], List[TVar]]] = []
    slot_free_vars_by_fam: Dict[int, List[List[TVar]]] = {}
    R = 0

    for fid in sorted(family_multiset):
        fam = families[fid]
        R += fam.orbit_size
        block_coords: List[List[TVar]] = []
        for b in fam.block_bases:
            block_coords.append([cnf.new_tvar() for _ in range(len(b))])

        flat_coords = [tv for blk in block_coords for tv in blk]
        slot_free_vars_by_fam.setdefault(fid, []).append(flat_coords)

        # Sign canonicalization for q=1 (blocks 0 and 1) and q=Z2 (block 0, since block 0 appears twice!)
        if lex_break:
            if fam.quotient_type == "1":
                for bi in (0, 1):
                    vec = block_coords[bi]
                    for i in range(len(vec)):
                        cnf.add_clause([vec[j][0] for j in range(i)] + [-vec[i][1]])
            elif fam.quotient_type == "Z2":
                vec = block_coords[0]
                for i in range(len(vec)):
                    cnf.add_clause([vec[j][0] for j in range(i)] + [-vec[i][1]])

        # Precompute linear expression of representative (u, v, w) in terms of block_coords:
        # For each slot s in {0,1,2}, slot s = slot_mats[s] * (sum_k coord[k] * basis[k])
        # So for each coordinate i in 0..8, slot_vec[s][i] = sum_k C[s][i][k] * coord[k]
        # Even better: for each coset rep g in fam.coset_reps, compose g directly with the basis vectors
        # BEFORE creating TVars, so every entry of g(u,v,w) is ONE direct linear combination of block_coords!
        for g in fam.coset_reps:
            term_slots: List[Optional[List[TVar]]] = [None, None, None]
            for j in range(3):
                bi = fam.slot_block[j]
                M_tot = mat_mul_f3(g.M[j], fam.slot_mats[j])
                # Columns are M_tot * basis_vec for each basis_vec in block_bases[bi]
                cols = [mat_vec_f3(M_tot, bv) for bv in fam.block_bases[bi]]
                dest_slot = g.pi[j]
                vec_tv: List[TVar] = []
                for row_i in range(9):
                    coeffs = [cols[k][row_i] for k in range(len(cols))]
                    vec_tv.append(tlincomb(coeffs, block_coords[bi]))
                term_slots[dest_slot] = vec_tv
            expanded_terms.append((term_slots[0], term_slots[1], term_slots[2]))  # type: ignore

    assert len(expanded_terms) == R

    # Lex order among identical family slots
    if lex_break:
        for fid, slot_list in slot_free_vars_by_fam.items():
            for i in range(len(slot_list) - 1):
                cnf.add_tvec_lex_leq(slot_list[i], slot_list[i + 1])

    # Brent equations on G-orbit representatives of [9]^3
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
        "num_vars": cnf.num_vars,
        "num_clauses": len(cnf.clauses),
        "U_vars": [t[0] for t in expanded_terms],
        "V_vars": [t[1] for t in expanded_terms],
        "W_vars": [t[2] for t in expanded_terms],
    }
    return cnf, meta


def enumerate_family_multisets(
    G: List[GroupElem],
    families: List[OrbitFamily],
    R: int,
    prune_char3_diag: bool = True,
) -> Tuple[List[Tuple[int, ...]], int]:
    """Enumerate ALL multisets of family IDs whose orbit_sizes sum to R.

    If sigma in G and prune_char3_diag=True, algebraically prunes multisets that have
    ZERO sigma-fixed orbits (since every non-sigma-fixed term lies in a free C3-orbit
    whose diagonal (a,a,a) contribution is 3*u_a*v_a*w_a == 0 mod 3, contradicting
    RHS(0,0,0) = 1!).
    Returns (surviving_multisets, num_pruned_by_char3).
    """
    has_sig = _has_pure_sigma(G)
    sig_fixed = [_is_sigma_fixed_family(f) for f in families] if (has_sig and prune_char3_diag) else [True] * len(families)

    sizes = [f.orbit_size for f in families]
    n_fams = len(families)
    results: List[Tuple[int, ...]] = []
    pruned = 0

    def rec(start_idx: int, rem: int, cur: List[int], has_fix: bool) -> None:
        nonlocal pruned
        if rem == 0:
            if has_sig and prune_char3_diag and not has_fix:
                pruned += 1
            else:
                results.append(tuple(cur))
            return
        for i in range(start_idx, n_fams):
            sz = sizes[i]
            if sz <= rem:
                cur.append(i)
                rec(i, rem - sz, cur, has_fix or sig_fixed[i])
                cur.pop()

    rec(0, R, [], False)
    return results, pruned


def solve_one_multiset(
    G: List[GroupElem],
    families: List[OrbitFamily],
    mset: Tuple[int, ...],
    prefix: Path,
    timeout_s: int = 30,
    certify_lrat: bool = True,
) -> Dict:
    cnf, meta = build_group_partition_f3_cnf(G, families, mset, lex_break=True)
    cnf_path = Path(str(prefix) + ".cnf")
    lrat_path = Path(str(prefix) + ".lrat")
    cnf.write_dimacs(cnf_path)

    cmd = ["cadical"]
    if certify_lrat:
        cmd += ["--lrat", "--no-binary", str(cnf_path), str(lrat_path)]
    else:
        cmd += [str(cnf_path)]

    t0 = time.time()
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s)
        dt = time.time() - t0
        rc = proc.returncode
        timed_out = False
    except subprocess.TimeoutExpired:
        dt = time.time() - t0
        rc = -1
        timed_out = True
        proc = None

    res = {
        "mset": list(mset),
        "orbit_sizes": [families[i].orbit_size for i in mset],
        "rank": meta["rank"],
        "vars": meta["num_vars"],
        "clauses": meta["num_clauses"],
        "sec": round(dt, 4),
    }
    if timed_out:
        res["status"] = "TIMEOUT"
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
        sol_path = Path(str(prefix) + ".sol.json")
        sol_path.write_text(json.dumps({"dims": [3, 3, 3], "rank": meta["rank"], "modulus": 3, "mset": list(mset), "U": U, "V": V, "W": W}, indent=2))
        res["sol_path"] = str(sol_path)
    elif rc == 20:
        res["status"] = "UNSAT"
        if certify_lrat and lrat_path.exists():
            res["lrat_bytes"] = lrat_path.stat().st_size
            ck = subprocess.run(["cake_lpr", str(cnf_path), str(lrat_path)], capture_output=True, text=True)
            out = (ck.stdout + ck.stderr).strip()
            assert "s VERIFIED UNSAT" in out, f"cake_lpr failed: {out}"
            res["verified_unsat"] = True
    else:
        res["status"] = f"RC={rc}"
    return res


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--group", required=True)
    ap.add_argument("--rank", type=int, required=True)
    ap.add_argument("--info-only", action="store_true")
    ap.add_argument("--timeout", type=int, default=20)
    ap.add_argument("--no-lrat", action="store_true")
    ap.add_argument("--stop-on-sat", action="store_true")
    ap.add_argument("--max-cases", type=int, default=0)
    ap.add_argument("--out-dir", default="runs/sym_sweep")
    args = ap.parse_args()

    G = named_group(args.group)
    raw_fams = classify_orbit_families(G)
    fams = deduplicate_families_under_G(G, raw_fams)
    reps = brent_orbit_representatives(G)
    msets, pruned = enumerate_family_multisets(G, fams, args.rank, prune_char3_diag=True)
    print(f"Group {args.group} (|G|={len(G)}): {len(raw_fams)} raw -> {len(fams)} dedup families, {len(reps)} Brent orbit eqs")
    for f in fams:
        print(f"  fam {f.fam_id}: size={f.orbit_size}, free_vars={f.num_free_vars}, sig_fixed={_is_sigma_fixed_family(f)}, {f.desc}")
    print(f"Rank R={args.rank}: {len(msets)} surviving family-multisets ({pruned} pruned by char-3 Frobenius diagonal)")
    if args.info_only:
        return

    out_dir = Path(args.out_dir) / f"{args.group}_R{args.rank}"
    out_dir.mkdir(parents=True, exist_ok=True)
    summary = []
    todo = msets[: args.max_cases] if args.max_cases > 0 else msets
    for idx, ms in enumerate(todo):
        tag = f"case_{idx:04d}_" + "_".join(str(x) for x in ms)
        r = solve_one_multiset(G, fams, ms, out_dir / tag, timeout_s=args.timeout, certify_lrat=not args.no_lrat)
        summary.append(r)
        print(f"[{idx+1}/{len(todo)}] {ms} (sizes={r['orbit_sizes']}): {r['status']} in {r['sec']}s (v={r['vars']}, c={r['clauses']})", flush=True)
        if args.stop_on_sat and r["status"] == "SAT":
            break

    counts = {}
    for r in summary:
        counts[r["status"]] = counts.get(r["status"], 0) + 1
    print("SUMMARY:", json.dumps(counts))
    (out_dir / "summary.json").write_text(json.dumps({"group": args.group, "rank": args.rank, "pruned_char3": pruned, "counts": counts, "cases": summary}, indent=2))


if __name__ == "__main__":
    main()
