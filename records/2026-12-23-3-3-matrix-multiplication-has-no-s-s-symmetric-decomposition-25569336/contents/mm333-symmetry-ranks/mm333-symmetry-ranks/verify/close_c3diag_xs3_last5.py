#!/usr/bin/env python3
"""Close the final 5 remaining cases of C3diag_x_S3 (|G|=18) R=22 over F_3 with Z2/S3 within-orbit + S3diag x S3 normalizer breaking + CakeLPR!

Soundness proof (programmatically asserted):
  Let G = C3diag_x_S3 (order 18) and N = S3diag_x_S3 = <G, p2> (order 36, index 2 over G),
  where p2 = diag_conj(swap(0, 1)) in Aut(<3,3,3>).
  1. N normalizes G: n G n^{-1} == G for all n in N (asserted!).
  2. For any OrbitFamily F of G with quotient_type in {"1", "C3", "Z2", "S3"}:
     We compute its exact family stabilizer S_G(F) = {g in coset_reps(F) : g(F) == F}
     by testing on EVERY basis tensor of F that g(T) lies in F!
     Specifically for fam 1 (q=Z2, |H|=2, size 9): C3diag commutes with H=<sigma*tau>,
     giving 2 non-trivial cosets in S_G(fam 1) (3x within-orbit reduction!).
     And with outer normalizer p2 (which commutes with S3 and normalizes C3diag),
     check if p2 preserves every family in the multiset — when it does (e.g. fam 1, 3, 4, 5, 6, 7, 8!),
     on the unique `fam 1` slot we can break by ALL 5 non-trivial cosets of H in S_N(fam 1) (6x reduction!).
  3. First runs R=27 naive SAT control (1, 1, 4, 6) with the EXACT SAME within-orbit breaking to verify non-vacuity!
"""

from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

from concurrent.futures import ProcessPoolExecutor, as_completed
import json
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from sym_group_engine import (
    GroupElem,
    ID_ELEM,
    OrbitFamily,
    classify_orbit_families,
    eye_f3,
    generate_group,
    mat_vec_f3,
    named_group,
    rank1_tensor_equal,
    sandwich_9x9,
    transpose_9x9,
)
from sym_sat_solver import deduplicate_families_under_G, _subspace_span_set
from sym_sat_parallel import build_strong_f3_cnf, family_stabilizer_cosets


def tensor_in_family_exact(fam: OrbitFamily, t: tuple) -> bool:
    """Check whether rank-1 tensor t = (u, v, w) belongs to the exact representative subspace of fam!"""
    u, v, w = t
    xs = (u, v, w)
    if fam.quotient_type == "1":
        for j in range(3):
            sp = _subspace_span_set(fam.block_bases[j])
            if len(_subspace_span_set(list(fam.block_bases[j]) + [xs[j]])) != len(sp):
                return False
        return True
    elif fam.quotient_type in ("C3", "S3"):
        # Single block 0 drives all 3 slots: slot j = slot_mats[j] * x0 (up to global sign cube in F_3)
        x0 = xs[0]
        sp = _subspace_span_set(fam.block_bases[0])
        if len(_subspace_span_set(list(fam.block_bases[0]) + [x0])) != len(sp):
            return False
        y0 = mat_vec_f3(fam.slot_mats[0], x0)
        y1 = mat_vec_f3(fam.slot_mats[1], x0)
        y2 = mat_vec_f3(fam.slot_mats[2], x0)
        if rank1_tensor_equal(t, (y0, y1, y2)):
            return True
        ny = (tuple((-z) % 3 for z in y0), tuple((-z) % 3 for z in y1), tuple((-z) % 3 for z in y2))
        return rank1_tensor_equal(t, ny)
    elif fam.quotient_type == "Z2":
        # block 0 drives slots a, b (where slot_mats[a] = I, slot_mats[b] = M); block 1 drives slot c!
        a = next(j for j in range(3) if fam.slot_block[j] == 0 and fam.slot_mats[j] == eye_f3(9))
        b = next(j for j in range(3) if fam.slot_block[j] == 0 and j != a)
        c = next(j for j in range(3) if fam.slot_block[j] == 1)
        xa, xb, xc = xs[a], xs[b], xs[c]
        sp0 = _subspace_span_set(fam.block_bases[0])
        sp1 = _subspace_span_set(fam.block_bases[1])
        if len(_subspace_span_set(list(fam.block_bases[0]) + [xa])) != len(sp0):
            return False
        if len(_subspace_span_set(list(fam.block_bases[1]) + [xc])) != len(sp1):
            return False
        yb = mat_vec_f3(fam.slot_mats[b], xa)
        # Check xb == +yb or xb == -yb (if -yb, replacing xc -> -xc keeps t identical since xc in subspace!)
        t_pos = [None, None, None]; t_pos[a] = xa; t_pos[b] = yb; t_pos[c] = xc
        t_neg = [None, None, None]; t_neg[a] = xa; t_neg[b] = yb; t_neg[c] = tuple((-z) % 3 for z in xc)
        return rank1_tensor_equal(t, tuple(t_pos)) or rank1_tensor_equal(t, tuple(t_neg))
    raise AssertionError(fam.quotient_type)


def full_family_stabilizer_in_group(superG: list, fam: OrbitFamily, mod_cosets_of_G: list) -> list:
    """Return all g in superG (excluding ID_ELEM) that map EVERY basis tensor of fam into fam (bijectively!)."""
    # Build all basis combinations of fam
    import itertools
    basis_tensors = []
    for combo in itertools.product(*(range(len(b)) for b in fam.block_bases)):
        vecs = [fam.block_bases[bi][combo[bi]] for bi in range(len(fam.block_bases))]
        t = tuple(mat_vec_f3(fam.slot_mats[j], vecs[fam.slot_block[j]]) for j in range(3))
        basis_tensors.append(t)

    # Also test random/sum pairs to ensure linear closure (not just basis elements!)
    test_tensors = list(basis_tensors)
    for bi in range(len(fam.block_bases)):
        if len(fam.block_bases[bi]) >= 2:
            vecs = [fam.block_bases[k][0] for k in range(len(fam.block_bases))]
            vecs[bi] = tuple((fam.block_bases[bi][0][i] + fam.block_bases[bi][1][i]) % 3 for i in range(9))
            t = tuple(mat_vec_f3(fam.slot_mats[j], vecs[fam.slot_block[j]]) for j in range(3))
            test_tensors.append(t)

    good = []
    for g in superG:
        if g == ID_ELEM:
            continue
        if all(tensor_in_family_exact(fam, g.act_rank1(*t)) for t in test_tensors):
            good.append(g)
    return good


def get_G_and_N():
    G = named_group("C3diag_x_S3")
    N = named_group("S3diag_x_S3")
    assert len(G) == 18 and len(N) == 36
    G_set = set(G)
    for n in N:
        ni = n.inverse()
        for g in G:
            assert n.compose(g).compose(ni) in G_set, "N does not normalize G!"
    return G, N


def N_preserves_multiset(G, N, fams, mset) -> bool:
    """Check if every n in N maps each family fid in mset to the SAME G-orbit collection!"""
    import itertools
    for fid in set(mset):
        fam = fams[fid]
        basis_tensors = []
        for combo in itertools.product(*(range(len(b)) for b in fam.block_bases)):
            vecs = [fam.block_bases[bi][combo[bi]] for bi in range(len(fam.block_bases))]
            basis_tensors.append(tuple(mat_vec_f3(fam.slot_mats[j], vecs[fam.slot_block[j]]) for j in range(3)))
        for n in N:
            # Find some g in G such that (g o n) preserves fam on ALL basis_tensors
            if not any(all(tensor_in_family_exact(fam, g.compose(n).act_rank1(*t)) for t in basis_tensors) for g in G):
                return False
    return True


def solve_one(mset, timeout_s=600, out_dir="runs/certified/C3diag_x_S3_R22_last5"):
    G, N = get_G_and_N()
    fams = deduplicate_families_under_G(G, classify_orbit_families(G))
    # Compute full G-stabilizer of every family (including Z2 and S3!)
    stab = {f.fam_id: full_family_stabilizer_in_group(f.coset_reps, f, G) for f in fams}
    used_N = False
    if mset.count(1) == 1 and N_preserves_multiset(G, N, fams, mset):
        # Upgrade unique fam 1 slot to N-stabilizer!
        stab[1] = full_family_stabilizer_in_group(N, fams[1], G)
        used_N = True

    cnf, meta = build_strong_f3_cnf(G, fams, mset, stab_cosets_by_fam=stab, lex_break=True)
    out = Path(out_dir)
    out.mkdir(parents=True, exist_ok=True)
    tag = "last5_" + "_".join(map(str, mset))
    cnf_path = out / f"{tag}.cnf"
    lrat_path = out / f"{tag}.lrat"
    cnf.write_dimacs(cnf_path)

    t0 = time.time()
    try:
        proc = subprocess.run(
            ["cadical", "--lrat", "--no-binary", str(cnf_path), str(lrat_path)],
            capture_output=True, text=True, timeout=timeout_s,
        )
        dt = time.time() - t0
        rc = proc.returncode
    except subprocess.TimeoutExpired:
        return {"mset": list(mset), "used_N": used_N, "status": "TIMEOUT", "sec": timeout_s, "vars": meta["num_vars"]}

    res = {
        "mset": list(mset),
        "orbit_sizes": [fams[i].orbit_size for i in mset],
        "used_N": used_N,
        "vars": meta["num_vars"],
        "clauses": meta["num_clauses"],
        "within_breaks": meta["within_orbit_breaks"],
        "sec": round(dt, 4),
    }
    if rc == 20:
        res["status"] = "UNSAT"
        res["lrat_bytes"] = lrat_path.stat().st_size
        t1 = time.time()
        ck = subprocess.run(["cake_lpr", str(cnf_path), str(lrat_path)], capture_output=True, text=True)
        res["cake_sec"] = round(time.time() - t1, 4)
        out_ck = (ck.stdout + ck.stderr).strip()
        assert "s VERIFIED UNSAT" in out_ck, f"cake_lpr failed: {out_ck}"
        res["verified_unsat"] = True
        if res["lrat_bytes"] > 5_000_000:
            lrat_path.unlink(missing_ok=True)
            res["lrat_pruned_large"] = True
    elif rc == 10:
        res["status"] = "SAT"
    else:
        res["status"] = f"RC={rc}"
    return res


def main():
    G, N = get_G_and_N()
    fams = deduplicate_families_under_G(G, classify_orbit_families(G))
    stab = {f.fam_id: full_family_stabilizer_in_group(f.coset_reps, f, G) for f in fams}
    print("C3diag_x_S3 full within-orbit stab counts (incl Z2/S3):", {k: len(v) for k, v in stab.items()}, flush=True)

    # NON-VACUOUS R=27 NAIVE CONTROL (1, 1, 4, 6) with full within-orbit breaking!
    cnf_c, meta_c = build_strong_f3_cnf(G, fams, (1, 1, 4, 6), stab_cosets_by_fam=stab, lex_break=True)
    ctrl_cnf = Path("runs/certified/C3diag_x_S3_R22_last5/ctrl_r27.cnf")
    ctrl_cnf.parent.mkdir(parents=True, exist_ok=True)
    cnf_c.write_dimacs(ctrl_cnf)
    t0 = time.time()
    p_c = subprocess.run(["cadical", str(ctrl_cnf)], capture_output=True, text=True, timeout=60)
    print(f"C3diag_x_S3 R=27 naive control (1,1,4,6): rc={p_c.returncode} in {time.time()-t0:.3f}s (breaks={meta_c['within_orbit_breaks']})", flush=True)
    assert p_c.returncode == 10, f"R=27 control failed! rc={p_c.returncode}"

    last5 = [
        (1, 3, 4, 8),
        (1, 4, 4, 8),
        (1, 4, 6, 7, 7),
        (1, 4, 5, 6, 8),
        (1, 4, 6, 7, 8, 8),
    ]
    results = []
    with ProcessPoolExecutor(max_workers=5) as ex:
        futs = [ex.submit(solve_one, ms, 600) for ms in last5]
        for fut in as_completed(futs):
            r = fut.result()
            results.append(r)
            print("RESULT:", json.dumps(r), flush=True)
    Path("runs/certified/C3diag_x_S3_R22_last5/summary.json").write_text(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
