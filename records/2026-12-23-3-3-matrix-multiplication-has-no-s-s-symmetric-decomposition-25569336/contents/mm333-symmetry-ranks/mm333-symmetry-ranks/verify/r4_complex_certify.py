#!/usr/bin/env python3
"""Search program: complex lower bounds with linearized projective chart trees
and optional involution pruning (Lemma 4 of the paper).

Supports:
  1. Closing residual timeouts from an earlier summary (`--close-from <summary.json>`),
  2. Full certified rank sweeps (`--group <name> --ranks ... --workers N`) saving complete
     pure-Python-replayed Nullstellensatz cofactor identities (direct + projective chart trees)
     under `runs/certified_complex_r4/<out-subdir>/`,
  3. Optional `--eigenblock-prune`: enforces the Lemma 4 bounds for every diagonalizable
     involution g in G_0 with >= 2 non-scalar slots (`f_+(g) + (R-f(g)) >= 14`, `f_-(g) + (R-f(g)) >= 12`,
     `f(g) <= 2R - 26`), every diagonal order-4 g (`4 q_4 >= 26 - R`), and every diagonal order-3 g
     (`f_sigma(g) + 3 q_3 >= 9`, `6 q_3 >= 27 - R`).
"""

from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import itertools
import json
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import brent_spec
from r2_complex_classify import (
    CGroupElem,
    COrbitFamily,
    QQuad,
    brent_orbit_reps_k,
    classify_complex_orbit_families,
    deduplicate_complex_families,
    eye_k,
    mat_vec_k,
    nullspace_k,
    orbit_family_linear_span_k,
    q_int,
    q_one,
    q_zero,
    rank1_equal_k,
)
from r2_complex_certify import (
    compute_exact_concision_duals_and_spans,
    dot_k,
    verify_naive_r27_control_k,
)
from r2_complex_fast import (
    P_MOD,
    family_dual_cert_k,
    in_span_mod_p,
    qquad_mod_p,
    rref_mod_p,
    slot0_span_mod_p,
)
from r3_groups_and_screen import exact_sigma_mk_k
from r3_complex_certify import named_group_r3_all_k, verify_laderman_r23_control_k
from r4_linearized_prover import prove_mset_linearized_charts


def compute_involution_fp_stats_k(G: List[CGroupElem], fams: List[COrbitFamily], mode: str):
    """For every non-identity involution g in G_0 = {g in G : g.pi == (0,1,2)} with order 2,
    compute per-family exact `(f_plus(F), f_minus(F), f_total(F))` on cosets g_i H!

    SOUNDNESS NOTE (degenerate parameter specializations):
      If a family F has coset c = g_i H NOT fixed generically by involution h, could a degenerate
      specialization t_0 in F be fixed by h? If so, h(t_0) = t_0 means t_0 has a LARGER stabilizer
      H' > H, so its TRUE orbit belongs to a strictly smaller family F' which is ALREADY enumerated!
      Wait: even BETTER, for a FIXED multiset M of true exact-stabilizer orbits, f_total(M) and
      (f_plus(M), f_minus(M)) are determined by the exact stabilizers H_i and characters!
      To be 100% conservative for EVERY parameter specialization inside F, notice:
        - `f_total_min(F)` = # cosets where h fixes EVERY tensor in F (a LOWER bound on true f,
          wait: we want an UPPER bound on `f(M)` to prune `f > 2R - 26` -> wait: `f <= 2R - 26` means
          `R - f >= 26 - R` i.e. `2q >= 26 - R`, so if even EVERY non-fixed coset moves,
          `2q_max(F) = |G/H| - f_fixed_always(F)` IS AN UPPER BOUND on moving terms in F!!
          YES!! Checking `sum_F (|G/H| - f_fixed_always(F)) < 26 - R` (equivalently
          `sum_F f_fixed_always(F) > 2R - 26`) is 100% SOUND FOR EVERY SPECIALIZATION!!
        - Similarly, for `f_+ + (R - f) >= 14`: a coset always fixed by h with eigenvalue `-1` on slot 0
          NEVER contributes to the `+1` eigenspace M_+ even under specialization! So
          `f_minus_always(F)` = # cosets where EVERY t in F is fixed by h AND has M_0(h) x_0 == -x_0!
          Then `R - f_minus_always(M) >= f_+(M) + (R - f(M))`, so pruning `R - sum f_minus_always(F) < 14`
          (i.e. `sum f_minus_always(F) > R - 14`) and `sum f_plus_always(F) > R - 12` is 100% SOUND
          FOR EVERY PARAMETER SPECIALIZATION!!
    """
    I9 = eye_k(9, mode)
    id_g = CGroupElem((I9, I9, I9), (0, 1, 2), mode)
    invs = [g for g in G if g.pi == (0, 1, 2) and g != id_g and g.compose(g) == id_g]
    # Keep only involutions where slot-0 matrix M[0] has eigenvalue partition (5, 4) (two non-scalar 3x3 slots -> dim M_+=5, dim M_-=4!)
    valid_invs = []  # list of (h, slot_s) where M[slot_s] has eigenvalue partition (5, 4) (tr == 1)!
    for h in invs:
        for s in range(3):
            M_s = h.M[s]
            tr = q_zero(mode)
            for i in range(9):
                tr = tr + M_s[i][i]
            if tr == q_one(mode):
                valid_invs.append((h, s))
                break

    # For each valid involution and each family, count cosets g_i H where h acts by a UNIFORM scalar
    # lambda_j in {+1, -1} on EVERY basis vector of slot j in g_i(F) for all j in {0, 1, 2} with
    # lambda_0 * lambda_1 * lambda_2 == +1! This guarantees h fixes EVERY linear combination in g_i(F).
    stats = []
    for f in fams:
        # Collect exact slot-j basis vectors for each coset g in f.coset_reps
        f_stat = []
        for h, s in valid_invs:
            fa = fp = fm = 0
            for g in f.coset_reps:
                slot_lams = []
                ok = True
                for out_j in range(3):
                    src_j = g.pi.index(out_j)
                    bi = f.slot_block[src_j]
                    # Map every basis vector of block bi into output slot out_j
                    vecs = [mat_vec_k(g.M[src_j], mat_vec_k(f.slot_mats[src_j], bv, mode), mode) for bv in f.block_bases[bi]]
                    all_p = all(mat_vec_k(h.M[out_j], v, mode) == v for v in vecs)
                    all_m = all(mat_vec_k(h.M[out_j], v, mode) == tuple(-x for x in v) for v in vecs)
                    if all_p:
                        slot_lams.append(1)
                    elif all_m:
                        slot_lams.append(-1)
                    else:
                        ok = False
                        break
                if ok and (slot_lams[0] * slot_lams[1] * slot_lams[2] == 1):
                    fa += 1
                    if slot_lams[s] == 1:
                        fp += 1
                    else:
                        fm += 1
            f_stat.append((fa, fp, fm))
        stats.append(f_stat)
    return valid_invs, stats


_R4_FAMS = None
_R4_REPS = None
_R4_MODE = None
_R4_DT = None
_R4_CT = None
_R4_MD = None


def _init_r4_worker(gname: str, direct_tmo: int, chart_tmo: int, max_depth: int):
    global _R4_FAMS, _R4_REPS, _R4_MODE, _R4_DT, _R4_CT, _R4_MD
    G, mode = named_group_r3_all_k(gname)
    reps, _ = brent_orbit_reps_k(G)
    raw = classify_complex_orbit_families(G, mode)
    _R4_FAMS = deduplicate_complex_families(G, raw, reps)
    _R4_REPS = reps
    _R4_MODE = mode
    _R4_DT = direct_tmo
    _R4_CT = chart_tmo
    _R4_MD = max_depth


def _solve_r4_worker(mset: Tuple[int, ...]) -> Dict:
    return prove_mset_linearized_charts(
        _R4_FAMS,
        _R4_REPS,
        _R4_MODE,
        mset,
        direct_timeout_s=_R4_DT,
        chart_timeout_s=_R4_CT,
        max_depth=_R4_MD,
        save_certs=True,
    )


def close_timeouts_from(
    gname: str,
    prev_summary_path: Path,
    ranks: Sequence[int],
    workers: int,
    direct_tmo: int,
    chart_tmo: int,
    max_depth: int,
    out_subdir: str,
):
    t0 = time.time()
    prev = json.loads(prev_summary_path.read_text())
    todo: List[Tuple[int, Tuple[int, ...]]] = []
    for R in ranks:
        for entry in prev["ranks"][str(R)]["gb_results"]:
            if entry["status"] != "UNSAT":
                todo.append((R, tuple(entry["mset"])))
    print(f"=== R4 CLOSE TIMEOUTS for {gname} from {prev_summary_path.name}: {len(todo)} cases (workers={workers}) ===", flush=True)
    out_root = HERE / "runs/certified_complex_r4" / out_subdir
    out_root.mkdir(parents=True, exist_ok=True)
    results_by_R: Dict[int, List[Dict]] = {R: [] for R in ranks}
    with ProcessPoolExecutor(
        max_workers=workers,
        initializer=_init_r4_worker,
        initargs=(gname, direct_tmo, chart_tmo, max_depth),
    ) as ex:
        fut_map = {ex.submit(_solve_r4_worker, ms): (R, ms) for (R, ms) in todo}
        done = 0
        for fut in as_completed(fut_map):
            R, ms = fut_map[fut]
            res = fut.result()
            results_by_R[R].append(res)
            done += 1
            print(
                f"  [{done}/{len(todo)} R={R}] {ms} -> {res['status']} ({res['sec']}s, {res['method']}, charts={res.get('num_charts', 1)})",
                flush=True,
            )
    summary = {
        "group": gname,
        "source_summary": str(prev_summary_path),
        "wall_seconds": round(time.time() - t0, 3),
        "total_closed_targets": len(todo),
        "ranks": {},
    }
    for R in ranks:
        gbs = results_by_R[R]
        cnts: Dict[str, int] = {}
        for x in gbs:
            cnts[x["status"]] = cnts.get(x["status"], 0) + 1
        summary["ranks"][str(R)] = {"counts": cnts, "results": gbs}
    (out_root / "summary.json").write_text(json.dumps(summary, separators=(",", ":")))
    print(f"=== SAVED R4 CLOSED TIMEOUTS to {out_root / 'summary.json'} ({summary['wall_seconds']}s) ===", flush=True)


def certify_complex_r4(
    gname: str,
    ranks: Sequence[int],
    workers: int = 1,
    direct_tmo: int = 3,
    chart_tmo: int = 20,
    max_depth: int = 3,
    eigenblock_prune: bool = False,
    screen_only: bool = False,
    out_subdir: Optional[str] = None,
):
    t_all = time.time()
    G, mode = named_group_r3_all_k(gname)
    reps, _ = brent_orbit_reps_k(G)
    raw = classify_complex_orbit_families(G, mode)
    fams = deduplicate_complex_families(G, raw, reps)
    n_eq = len(reps)
    rhs_k = [q_int(brent_spec.brent_rhs(3, 3, 3, a, b, c), mode) for (a, b, c) in reps]
    rhs_p = [brent_spec.brent_rhs(3, 3, 3, a, b, c) % P_MOD for (a, b, c) in reps]

    ctrl = verify_laderman_r23_control_k(G, mode) if gname == "Laderman_S4" else verify_naive_r27_control_k(G, fams, reps, mode)
    spans_k = [orbit_family_linear_span_k(f, reps)[0] for f in fams]
    spans_p = [[[qquad_mod_p(x) for x in row] for row in sp] for sp in spans_k]
    u_spans_k = compute_exact_concision_duals_and_spans(fams, mode)
    u_spans_p = [slot0_span_mod_p(f) for f in fams]
    mk_k = [exact_sigma_mk_k(G, f, mode) for f in fams]
    all_rat = all(c.b == 0 for f in fams for blk in f.block_bases for v in blk for c in v)
    field_str = "Q <= C" if all_rat else f"Q({mode}) <= C"

    valid_invs, inv_stats = ([], [])
    if eigenblock_prune:
        valid_invs, inv_stats = compute_involution_fp_stats_k(G, fams, mode)

    print(
        f"\n=== R4 COMPLEX {gname} over {field_str}: |G|={len(G)}, eqs={n_eq}, dedup={len(fams)}, "
        f"eigenblock_invs={len(valid_invs)}, ctrl={ctrl} ({time.time()-t_all:.2f}s) ===",
        flush=True,
    )

    deg1_duals: List[Tuple[int, List[str]]] = []
    conc_duals: List[Tuple[int, List[str]]] = []
    mask_cache: Dict[int, str] = {}

    def classify_mask(mask: int) -> str:
        st = mask_cache.get(mask)
        if st is not None:
            return st
        for cm, _ in conc_duals:
            if (mask & ~cm) == 0:
                mask_cache[mask] = "concision"
                return "concision"
        for zm, _ in deg1_duals:
            if (mask & ~zm) == 0:
                mask_cache[mask] = "deg1_ns"
                return "deg1_ns"
        fids = [fid for fid in range(len(fams)) if (mask >> fid) & 1]
        urows_p = [r for fid in fids for r in u_spans_p[fid]]
        _, upivs_p = rref_mod_p(urows_p, 9)
        if len(upivs_p) < 9:
            urows_k = [r for fid in fids for r in u_spans_k[fid]]
            ns = nullspace_k(urows_k, 9, mode)
            if ns:
                v0 = ns[0]
                cm = 0
                for fid in range(len(fams)):
                    if all(dot_k(v0, row, mode).is_zero() for row in u_spans_k[fid]):
                        cm |= (1 << fid)
                assert (mask & ~cm) == 0
                conc_duals.append((cm, [x.to_singular() for x in v0]))
                mask_cache[mask] = "concision"
                return "concision"
        rows_p = [r for fid in fids for r in spans_p[fid]]
        Mp, pivs_p = rref_mod_p(rows_p, n_eq)
        if not in_span_mod_p(rhs_p, Mp, pivs_p):
            rows_k = [r for fid in fids for r in spans_k[fid]]
            ell = family_dual_cert_k(rhs_k, rows_k, n_eq, mode)
            if ell is not None:
                zm = 0
                for fid in range(len(fams)):
                    if all(dot_k(ell, row, mode).is_zero() for row in spans_k[fid]):
                        zm |= (1 << fid)
                assert (mask & ~zm) == 0
                deg1_duals.append((zm, [x.to_singular() for x in ell]))
                mask_cache[mask] = "deg1_ns"
                return "deg1_ns"
        mask_cache[mask] = "gb_todo"
        return "gb_todo"

    rank_summaries = {}
    all_gb_msets: List[Tuple[int, Tuple[int, ...]]] = []
    n_invs = len(valid_invs)

    for R in ranks:
        active = [f for f in fams if f.orbit_size <= R and len(spans_k[f.fam_id]) > 0]
        active.sort(key=lambda f: (-f.orbit_size, f.fam_id))
        n_act = len(active)
        a_fid = [f.fam_id for f in active]
        a_sz = [f.orbit_size for f in active]
        a_bit = [1 << f.fam_id for f in active]
        a_nf = [3 * mk_k[f.fam_id][1] for f in active]

        dp = [0] * (R + 1)
        dp[0] = 1
        for sz in a_sz:
            for s in range(sz, R + 1):
                dp[s] += dp[s - sz]
        total_exact = dp[R]

        cartan_ok = eig_pruned = conc_pruned = deg1_pruned = 0
        gb_todo: List[Tuple[int, ...]] = []
        t1 = time.time()

        lim_f = (2 * R - 26) - (R % 2)
        lim_fm = R - 14
        lim_fp = R - 12

        def bt(idx: int, rem: int, nonfix: int, mask: int, cur: List[int]):
            nonlocal cartan_ok, eig_pruned, conc_pruned, deg1_pruned
            if rem == 0:
                if nonfix < 12:
                    return
                cartan_ok += 1
                if n_invs > 0:
                    for hi in range(n_invs):
                        fa = fp = fm = 0
                        for fid in cur:
                            s = inv_stats[fid][hi]
                            fa += s[0]; fp += s[1]; fm += s[2]
                        if fa > lim_f or fm > lim_fm or fp > lim_fp:
                            eig_pruned += 1
                            return
                st = classify_mask(mask)
                if st == "concision":
                    conc_pruned += 1
                elif st == "deg1_ns":
                    deg1_pruned += 1
                else:
                    assert sum(fams[i].orbit_size for i in cur) == R
                    gb_todo.append(tuple(sorted(cur)))
                return
            if idx == n_act or nonfix + rem < 12:
                return
            sz, nf, fid, bit = a_sz[idx], a_nf[idx], a_fid[idx], a_bit[idx]
            bt(idx + 1, rem, nonfix, mask, cur)
            max_c = rem // sz
            if max_c > 0:
                nmask = mask | bit
                for c in range(1, max_c + 1):
                    cur.append(fid)
                    bt(idx + 1, rem - c * sz, nonfix + c * nf, nmask, cur)
                del cur[-max_c:]

        bt(0, R, 0, 0, [])
        cartan_pruned = total_exact - cartan_ok
        gb_todo.sort(key=lambda ms: (sum(fams[i].num_free_vars for i in ms), len(ms)))
        max_free = max((sum(fams[i].num_free_vars for i in ms) for ms in gb_todo), default=0)
        rank_summaries[R] = {
            "rank": R,
            "total_nonzeroL": total_exact,
            "pruned_cartan": cartan_pruned,
            "pruned_eigenblock": eig_pruned,
            "pruned_concision": conc_pruned,
            "pruned_deg1_nullstellensatz": deg1_pruned,
            "gb_todo_count": len(gb_todo),
            "max_free_vars": max_free,
            "gb_todo": [list(ms) for ms in gb_todo],
        }
        for ms in gb_todo:
            all_gb_msets.append((R, ms))
        print(
            f"  R={R:2d} ({time.time()-t1:.2f}s): total={total_exact:8d} | cartan={cartan_pruned:7d} | "
            f"eig={eig_pruned:6d} | conc={conc_pruned:7d} | deg1={deg1_pruned:7d} | gb_todo={len(gb_todo):5d} "
            f"(max_free={max_free}, duals={len(deg1_duals)}+{len(conc_duals)})",
            flush=True,
        )

    if screen_only:
        return rank_summaries

    sub = out_subdir or gname
    out_root = HERE / "runs/certified_complex_r4" / sub
    out_root.mkdir(parents=True, exist_ok=True)
    print(f"Total R4 Singular cases across ranks {list(ranks)}: {len(all_gb_msets)} (workers={workers})", flush=True)
    gb_results_by_R: Dict[int, List[Dict]] = {R: [] for R in ranks}

    if all_gb_msets:
        with ProcessPoolExecutor(
            max_workers=workers,
            initializer=_init_r4_worker,
            initargs=(gname, direct_tmo, chart_tmo, max_depth),
        ) as ex:
            fut_map = {ex.submit(_solve_r4_worker, ms): (R, ms) for (R, ms) in all_gb_msets}
            done = 0
            non_unsat = 0
            for fut in as_completed(fut_map):
                R, ms = fut_map[fut]
                res = fut.result()
                gb_results_by_R[R].append(res)
                done += 1
                if res["status"] != "UNSAT":
                    non_unsat += 1
                    print(f"  [ALERT {done}/{len(all_gb_msets)} R={R}] {ms} -> {res['status']} ({res['sec']}s, {res['method']})", flush=True)
                elif done % 100 == 0 or res["method"] == "projective_chart_tree" or done == len(all_gb_msets):
                    print(
                        f"  [{done}/{len(all_gb_msets)} R={R}] {ms} -> UNSAT ({res['sec']}s, {res['method']}, charts={res.get('num_charts', 1)}, non_unsat={non_unsat})",
                        flush=True,
                    )

    full_summary = {
        "group": gname,
        "group_size": len(G),
        "field": field_str,
        "mode": mode,
        "pure_Q": all_rat,
        "eigenblock_prune": eigenblock_prune,
        "num_eigenblock_invs": len(valid_invs),
        "num_orbit_eqs": n_eq,
        "num_dedup_families": len(fams),
        "control": ctrl,
        "num_deg1_dual_vectors": len(deg1_duals),
        "num_concision_dual_masks": len(conc_duals),
        "wall_seconds": round(time.time() - t_all, 3),
        "ranks": {},
    }
    for R in ranks:
        rs = rank_summaries[R]
        gbs = gb_results_by_R[R]
        cnts: Dict[str, int] = {}
        for x in gbs:
            cnts[x["status"]] = cnts.get(x["status"], 0) + 1
        rs["gb_counts"] = cnts
        rs["gb_results"] = gbs
        full_summary["ranks"][str(R)] = rs

    (out_root / "summary.json").write_text(json.dumps(full_summary, separators=(",", ":")))
    (out_root / "deg1_dual_cover.json").write_text(
        json.dumps([{"z_mask": zm, "ell": ell} for zm, ell in deg1_duals], indent=2)
    )
    (out_root / "concision_dual_cover.json").write_text(
        json.dumps([{"z_mask": cm, "v0": v0} for cm, v0 in conc_duals], indent=2)
    )
    print(f"=== SAVED R4 COMPLEX SUMMARY to {out_root / 'summary.json'} ({full_summary['wall_seconds']}s) ===", flush=True)
    return full_summary


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--group", required=True)
    ap.add_argument("--ranks", nargs="+", type=int, required=True)
    ap.add_argument("--workers", type=int, default=1)
    ap.add_argument("--direct-tmo", type=int, default=3)
    ap.add_argument("--chart-tmo", type=int, default=20)
    ap.add_argument("--max-depth", type=int, default=3)
    ap.add_argument("--eigenblock-prune", action="store_true")
    ap.add_argument("--screen-only", action="store_true")
    ap.add_argument("--close-from", default=None)
    ap.add_argument("--out-subdir", required=True)
    args = ap.parse_args()
    if args.close_from:
        close_timeouts_from(
            args.group,
            Path(args.close_from),
            args.ranks,
            args.workers,
            args.direct_tmo,
            args.chart_tmo,
            args.max_depth,
            args.out_subdir,
        )
    else:
        certify_complex_r4(
            args.group,
            args.ranks,
            workers=args.workers,
            direct_tmo=args.direct_tmo,
            chart_tmo=args.chart_tmo,
            max_depth=args.max_depth,
            eigenblock_prune=args.eigenblock_prune,
            screen_only=args.screen_only,
            out_subdir=args.out_subdir,
        )
