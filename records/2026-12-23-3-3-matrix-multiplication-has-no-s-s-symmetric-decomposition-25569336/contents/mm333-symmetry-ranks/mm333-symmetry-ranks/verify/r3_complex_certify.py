#!/usr/bin/env python3
"""Search program: complex lower bounds via Hilbert Nullstellensatz certificates.

Supports the subgroups G <= Aut_C(<3,3,3>):
  - `D4_x_S3`    (|G|=48, Q(i)): extending R<=23 to R=24, 25, 26 -> exact complex rank!
  - `A4_x_C3`    (|G|=36, Q(w)): index-4 in Burichenko's S4^diag x S3, NO transpose symmetry!
  - `S3diag_x_S3`(|G|=36, Q(w)): index-4 with transpose.
  - `D4_x_C3`    (|G|=24, Q(i)): index-6, NO transpose symmetry!
  - `C4_x_S3`    (|G|=24, Q(i)): index-6 cyclic order-4 x S_3.
  - `K_x_S3`     (|G|=24, Q):    index-6 pure-rational Klein-4 x S_3.
  - `Laderman_S4`(|G|=24, Q):    Laderman's own Aut(L) ~= S_4 (cyclic-conjugated so sigma in G!).

Key features:
  1. Exact non-central sigma coset splitting `(m(F), k(F))` on G/H -> universal Cartan wedge bound `k >= 4`
     (valid over every field K; Theorem 1 of the paper).
  2. Ultra-fast mod-p pre-filter + 100%-EXACT K-dual bitmask cover (`deg1_duals`, `conc_duals`):
     only exact K-verified linear functionals `ell in K^{n_eq}` (with `ell . L(F) == 0` and `ell . rhs == 1`)
     or exact K-verified slot-0 annihilators `v0 in K^9` prune any multiset; mod-p NEVER prunes!
  3. Non-vacuous control: naive R=27 verified for all diagonal/monomial groups; conjugated Laderman R=23
     (orbit sizes [1,4,4,6,8]) verified for `Laderman_S4`!
  4. Parallel Singular `groebner` + `lift(I, ideal(1))` + pure-Python exact K[x] cofactor replay
     (`sum_j c_j(x) * f_j(x) == 1`), archived under `runs/certified_complex_r3/<gname>/`.
"""

from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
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
    generate_group_k,
    mat_mul_k,
    mat_vec_k,
    named_group_k,
    nullspace_k,
    orbit_family_linear_span_k,
    q_int,
    q_one,
    q_zero,
    rank1_equal_k,
    sandwich_9x9_k,
    transpose_9x9_k,
)
from r2_complex_certify import (
    compute_exact_concision_duals_and_spans,
    dot_k,
    prove_mset_complex_exact,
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
from r3_groups_and_screen import (
    exact_sigma_mk_k,
    laderman_raw_and_conj_group_k,
)


def named_group_r3_all_k(name: str) -> Tuple[List[CGroupElem], str]:
    if name == "Laderman_S4":
        _, G_conj, _ = laderman_raw_and_conj_group_k("w")
        return G_conj, "w"
    if name in ("A4_x_C3", "D4_x_C3", "C4_x_S3", "K_x_S3", "C4_x_C3"):
        mode = "w" if name in ("A4_x_C3", "K_x_S3") else "i"
        I9 = eye_k(9, mode)
        T9 = transpose_9x9_k(mode)

        def diag_conj(P):
            A = sandwich_9x9_k(P, P, mode)
            return CGroupElem((A, A, A), (0, 1, 2), mode)

        sigma = CGroupElem((I9, I9, I9), (2, 0, 1), mode)
        tau = CGroupElem((T9, T9, T9), (1, 0, 2), mode)
        d1 = diag_conj([[1, 0, 0], [0, -1, 0], [0, 0, -1]])
        d2 = diag_conj([[-1, 0, 0], [0, 1, 0], [0, 0, -1]])
        p3 = diag_conj([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
        m4 = diag_conj([[1, 0, 0], [0, 0, -1], [0, 1, 0]])
        if name == "A4_x_C3":
            gens = [d1, d2, p3, sigma]
        elif name == "D4_x_C3":
            gens = [m4, d2, sigma]
        elif name == "C4_x_S3":
            gens = [m4, sigma, tau]
        elif name == "C4_x_C3":
            gens = [m4, sigma]
        elif name == "K_x_S3":
            gens = [d1, d2, sigma, tau]
        return generate_group_k(gens, mode), mode
    return named_group_k(name)


def verify_laderman_r23_control_k(G: List[CGroupElem], mode: str) -> Dict:
    import json as _json
    laderman_terms = lambda: [(t["A"], t["B"], t["C"]) for t in _json.loads((HERE / "data/laderman_23.json").read_text())["terms"]]

    _, G_conj, C = laderman_raw_and_conj_group_k(mode)
    assert set(G) == set(G_conj)
    raw_terms = []
    for A, B, Cm in laderman_terms():
        u = tuple(q_int(A[r][c], mode) for r in range(3) for c in range(3))
        v = tuple(q_int(B[r][c], mode) for r in range(3) for c in range(3))
        w = tuple(q_int(Cm[r][c], mode) for r in range(3) for c in range(3))
        raw_terms.append((u, v, w))
    conj_terms = [C.act_rank1(*t) for t in raw_terms]
    rem = list(conj_terms)
    orbs = []
    while rem:
        t0 = rem[0]
        orb = []
        for g in G:
            gt = g.act_rank1(*t0)
            if not any(rank1_equal_k(gt, x, mode) for x in orb):
                orb.append(gt)
        for x in orb:
            idx = next((i for i, y in enumerate(rem) if rank1_equal_k(x, y, mode)), None)
            assert idx is not None, "Conjugated Laderman not invariant!"
            rem.pop(idx)
        orbs.append(orb)
    sizes = sorted(len(o) for o in orbs)
    assert sizes == [1, 4, 4, 6, 8]
    # Check Brent equations directly on all 729 entries!
    z = q_zero(mode)
    for a in range(9):
        for b in range(9):
            for c in range(9):
                rhs = q_int(brent_spec.brent_rhs(3, 3, 3, a, b, c), mode)
                acc = z
                for u, v, w in conj_terms:
                    if not u[a].is_zero() and not v[b].is_zero() and not w[c].is_zero():
                        acc = acc + u[a] * v[b] * w[c]
                assert acc == rhs
    return {"laderman_r23_orbit_sizes": sizes, "num_orbits": len(orbs), "verified": True}


_R3_FAMS = None
_R3_REPS = None
_R3_MODE = None
_R3_TIMEOUT = None
_R3_MAX_DEPTH = None


def _init_r3_worker(gname: str, timeout_s: int, max_chart_depth: int):
    global _R3_FAMS, _R3_REPS, _R3_MODE, _R3_TIMEOUT, _R3_MAX_DEPTH
    G, mode = named_group_r3_all_k(gname)
    reps, _ = brent_orbit_reps_k(G)
    raw = classify_complex_orbit_families(G, mode)
    _R3_FAMS = deduplicate_complex_families(G, raw, reps)
    _R3_REPS = reps
    _R3_MODE = mode
    _R3_TIMEOUT = timeout_s
    _R3_MAX_DEPTH = max_chart_depth


def _solve_r3_worker(mset: Tuple[int, ...]) -> Dict:
    return prove_mset_complex_exact(
        _R3_FAMS,
        _R3_REPS,
        _R3_MODE,
        mset,
        timeout_s=_R3_TIMEOUT,
        max_chart_depth=_R3_MAX_DEPTH,
        save_certs=True,
    )


def certify_complex_r3(
    gname: str,
    ranks: Sequence[int],
    workers: int = 1,
    timeout_s: int = 45,
    max_chart_depth: int = 2,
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

    if gname == "Laderman_S4":
        ctrl = verify_laderman_r23_control_k(G, mode)
    else:
        ctrl = verify_naive_r27_control_k(G, fams, reps, mode)

    spans_k = [orbit_family_linear_span_k(f, reps)[0] for f in fams]
    spans_p = [[[qquad_mod_p(x) for x in row] for row in sp] for sp in spans_k]
    u_spans_k = compute_exact_concision_duals_and_spans(fams, mode)
    u_spans_p = [slot0_span_mod_p(f) for f in fams]
    mk_k = [exact_sigma_mk_k(G, f, mode) for f in fams]
    all_rat = all(c.b == 0 for f in fams for blk in f.block_bases for v in blk for c in v)
    field_str = "Q <= C" if all_rat else f"Q({mode}) <= C"

    zero_span_fams = [f.fam_id for f in fams if len(spans_k[f.fam_id]) == 0]
    print(
        f"\n=== R3 COMPLEX {gname} over {field_str}: |G|={len(G)}, eqs={n_eq}, "
        f"raw={len(raw)}, dedup={len(fams)}, zero_L={len(zero_span_fams)}, "
        f"ctrl={ctrl} ({time.time()-t_all:.2f}s) ===",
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
        # 1. Exact concision over K (mod-p trigger, exact K dual vector v0 stored!)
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

        # 2. Fast mod-p pre-filter; ONLY exact K-verified dual vectors ell prune!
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

        cartan_ok = conc_pruned = deg1_pruned = 0
        gb_todo: List[Tuple[int, ...]] = []
        t1 = time.time()

        def bt(idx: int, rem: int, nonfix: int, mask: int, cur: List[int]):
            nonlocal cartan_ok, conc_pruned, deg1_pruned
            if rem == 0:
                if nonfix < 12:
                    return
                cartan_ok += 1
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
            f"conc={conc_pruned:7d} | deg1_NS={deg1_pruned:7d} | gb_todo={len(gb_todo):5d} "
            f"(max_free={max_free}, duals={len(deg1_duals)}+{len(conc_duals)})",
            flush=True,
        )

    if screen_only:
        return rank_summaries

    sub = out_subdir or gname
    out_root = HERE / "runs/certified_complex_r3" / sub
    out_root.mkdir(parents=True, exist_ok=True)
    print(f"Total Singular GB cases across ranks {list(ranks)}: {len(all_gb_msets)} (workers={workers})", flush=True)
    gb_results_by_R: Dict[int, List[Dict]] = {R: [] for R in ranks}

    if all_gb_msets:
        if workers <= 1:
            _init_r3_worker(gname, timeout_s, max_chart_depth)
            for idx, (R, ms) in enumerate(all_gb_msets):
                res = _solve_r3_worker(ms)
                gb_results_by_R[R].append(res)
                if (idx + 1) % 25 == 0 or res["status"] != "UNSAT" or idx + 1 == len(all_gb_msets):
                    print(f"  [{idx+1}/{len(all_gb_msets)} R={R}] {ms} -> {res['status']} ({res['sec']}s, {res.get('method')})", flush=True)
        else:
            with ProcessPoolExecutor(
                max_workers=workers,
                initializer=_init_r3_worker,
                initargs=(gname, timeout_s, max_chart_depth),
            ) as ex:
                fut_map = {ex.submit(_solve_r3_worker, ms): (R, ms) for (R, ms) in all_gb_msets}
                done = 0
                for fut in as_completed(fut_map):
                    R, ms = fut_map[fut]
                    res = fut.result()
                    gb_results_by_R[R].append(res)
                    done += 1
                    if done % 25 == 0 or res["status"] != "UNSAT" or done == len(all_gb_msets):
                        print(f"  [{done}/{len(all_gb_msets)} R={R}] {ms} -> {res['status']} ({res['sec']}s, {res.get('method')})", flush=True)

    full_summary = {
        "group": gname,
        "group_size": len(G),
        "field": field_str,
        "mode": mode,
        "pure_Q": all_rat,
        "num_orbit_eqs": n_eq,
        "num_dedup_families": len(fams),
        "zero_span_families": zero_span_fams,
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
    print(f"=== SAVED R3 COMPLEX SUMMARY to {out_root / 'summary.json'} ({full_summary['wall_seconds']}s) ===", flush=True)
    return full_summary


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--group", required=True)
    ap.add_argument("--ranks", nargs="+", type=int, default=list(range(12, 23)))
    ap.add_argument("--workers", type=int, default=1)
    ap.add_argument("--timeout", type=int, default=45)
    ap.add_argument("--max-chart-depth", type=int, default=2)
    ap.add_argument("--screen-only", action="store_true")
    ap.add_argument("--out-subdir", default=None)
    args = ap.parse_args()
    certify_complex_r3(
        args.group,
        args.ranks,
        workers=args.workers,
        timeout_s=args.timeout,
        max_chart_depth=args.max_chart_depth,
        screen_only=args.screen_only,
        out_subdir=args.out_subdir,
    )
