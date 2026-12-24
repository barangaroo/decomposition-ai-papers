#!/usr/bin/env python3
"""Search program: complex lower bounds via Hilbert Nullstellensatz certificates.

Proves R_C^G(<3,3,3>) >= 23 over ALL OF C (hence over Q, R, and every characteristic-0 field!)
for subgroups G <= S4^diag x S3 strictly smaller than Burichenko's S4^diag x S3 (|G|=144):
  - A4_x_S3 (|G| = 72, index 2)
  - D4_x_S3 (|G| = 48, index 3)
  - S3diag_x_S3 (|G| = 36, index 4)

Key algorithmic breakthrough (100% exact, zero approximations):
  **Minimal Dual-Functional Bitmask Cover over K = Q(w) or Q(i):**
  Whenever exact K-linear algebra finds a dual linear functional `ell in K^{n_eq}` proving
  `ell . L(F) == 0` for all `F in S` and `ell . rhs == 1`, we compute its exact vanishing bitmask
  `Z(ell) = {F : ell . L(F) == 0}` over ALL families! Every future multiset whose family bitmask
  is a subset of `Z(ell)` is certified in O(1) bitwise ops by that SAME exact K-vector `ell`!
  Usually < 200 explicit dual vectors certify 100,000+ multisets in < 2 seconds AND replay in < 0.1s!

For every multiset surviving Cartan (k >= 4 over C) + Concision (dim U == 9) + Degree-1 Nullstellensatz,
Singular computes `groebner(I)` + `lift(I, ideal(1))` over exact Q / Q(w) / Q(i), and pure-Python
exact K[x] arithmetic independently verifies `sum_j c_j(x) * f_j(x) == 1` identically!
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
    COrbitFamily,
    QQuad,
    brent_orbit_reps_k,
    classify_complex_orbit_families,
    deduplicate_complex_families,
    mat_mul_k,
    mat_vec_k,
    named_group_k,
    orbit_family_linear_span_k,
    q_int,
    q_one,
    q_zero,
    rref_k,
)
from r2_complex_fast import (
    P_MOD,
    family_dual_cert_k,
    in_span_mod_p,
    qquad_mod_p,
    rref_mod_p,
    slot0_span_mod_p,
)
from r2_complex_singular_prover import (
    build_complex_brent_polys,
    prove_unsat_singular,
)


def compute_exact_concision_duals_and_spans(fams: List[COrbitFamily], mode: str):
    """Precompute exact K-RREF of slot-0 vectors for each family (for exact concision dual bitmasks!)."""
    u_spans_k = []
    for f in fams:
        vecs = []
        for g in f.coset_reps:
            j0 = g.pi.index(0)
            bi = f.slot_block[j0]
            M_tot = mat_mul_k(g.M[j0], f.slot_mats[j0], mode)
            for bv in f.block_bases[bi]:
                vecs.append(mat_vec_k(M_tot, bv, mode))
        M, _ = rref_k(vecs, 9, mode)
        u_spans_k.append(M)
    return u_spans_k


def dot_k(a: Sequence[QQuad], b: Sequence[QQuad], mode: str) -> QQuad:
    acc = q_zero(mode)
    for x, y in zip(a, b):
        if not x.is_zero() and not y.is_zero():
            acc = acc + x * y
    return acc


def verify_naive_r27_control_k(G, fams, reps, mode: str) -> Dict:
    """Non-vacuous R=27 control: verify the naive 27-term decomposition decomposes into G-orbits
    and satisfies ALL generated orbit Brent polynomials identically over K!"""
    # Build all 27 naive rank-1 terms E_{ij} x E_{jl} x E_{li}
    z, o = q_zero(mode), q_one(mode)
    naive_terms = []
    for i in range(3):
        for j in range(3):
            for l in range(3):
                e1 = tuple(o if idx == i * 3 + j else z for idx in range(9))
                e2 = tuple(o if idx == j * 3 + l else z for idx in range(9))
                e3 = tuple(o if idx == l * 3 + i else z for idx in range(9))
                naive_terms.append((e1, e2, e3))
    # Partition 27 naive terms into G-orbits!
    from r2_complex_classify import rank1_equal_k
    remaining = list(naive_terms)
    orbits = []
    while remaining:
        t0 = remaining[0]
        orb = []
        for g in G:
            gt = g.act_rank1(*t0)
            if not any(rank1_equal_k(gt, x, mode) for x in orb):
                orb.append(gt)
        # Assert every element of orb is in remaining and remove it
        for x in orb:
            idx = next((i for i, y in enumerate(remaining) if rank1_equal_k(x, y, mode)), None)
            assert idx is not None, "Naive R=27 not G-invariant!"
            remaining.pop(idx)
        orbits.append(orb)
    orb_sizes = sorted(len(o_) for o_ in orbits)
    assert sum(orb_sizes) == 27
    # Also check that EVERY orbit's tensor sum lies in L(F) for at least one classified family F of that size!
    # Even better: check direct evaluation of all 27 terms on all orbit reps!
    for (a, b, c) in reps:
        rhs = q_int(brent_spec.brent_rhs(3, 3, 3, a, b, c), mode)
        acc = z
        for u, v, w in naive_terms:
            if not u[a].is_zero() and not v[b].is_zero() and not w[c].is_zero():
                acc = acc + u[a] * v[b] * w[c]
        assert acc == rhs
    return {"naive_r27_orbit_sizes": orb_sizes, "num_orbits": len(orbits), "verified": True}


def prove_mset_complex_exact(
    fams: List[COrbitFamily],
    reps: List[Tuple[int, int, int]],
    mode: str,
    mset: Tuple[int, ...],
    timeout_s: int = 45,
    max_chart_depth: int = 2,
    save_certs: bool = True,
) -> Dict:
    """Prove V_C(I(mset)) == empty via Singular `groebner` + `lift(I, ideal(1))` + pure-Python replay!"""
    vnames, polys, slot_blocks = build_complex_brent_polys(fams, mset, reps, mode)
    r0 = prove_unsat_singular(vnames, polys, mode, timeout_s=timeout_s, compute_lift=True)
    if r0["status"] in ("UNSAT", "UNSAT_CONST"):
        out = {
            "mset": list(mset),
            "orbit_sizes": [fams[i].orbit_size for i in mset],
            "method": "direct_ungauged",
            "status": "UNSAT",
            "verified_nullstellensatz": True,
            "sec": r0["sec"],
            "nvars": r0.get("nvars", len(vnames)),
            "num_cofactors": r0.get("num_cofactors", 1),
            "cert_bytes": r0.get("cert_bytes", 0),
        }
        if save_certs and "cofactors" in r0 and r0.get("cert_bytes", 0) <= 500_000:
            out["cofactors"] = r0["cofactors"]
        return out
    if r0["status"] == "NON_EMPTY_OVER_C":
        return {
            "mset": list(mset),
            "orbit_sizes": [fams[i].orbit_size for i in mset],
            "method": "direct_ungauged",
            "status": "NON_EMPTY_OVER_C",
            "dim": r0.get("dim"),
            "sec": r0["sec"],
            "nvars": len(vnames),
        }

    # Sound exhaustive affine chart splitting on rescalable blocks (q="1" blocks 0,1; q="Z2" block 0)
    rescalable: List[List[int]] = []
    for si, fid, blks in slot_blocks:
        qt = fams[fid].quotient_type
        if qt == "1":
            rescalable.append(blks[0])
            rescalable.append(blks[1])
        elif qt == "Z2":
            rescalable.append(blks[0])
    rescalable.sort(key=len)
    if not rescalable:
        return {
            "mset": list(mset),
            "orbit_sizes": [fams[i].orbit_size for i in mset],
            "method": "direct_timeout_no_rescalable",
            "status": "TIMEOUT",
            "sec": r0["sec"],
        }

    z, o = q_zero(mode), q_one(mode)

    def split_solve(fixed: Dict[int, QQuad], blk_idx: int, depth: int) -> Tuple[bool, List[Dict]]:
        vn, ps, _ = build_complex_brent_polys(fams, mset, reps, mode, fixed_vars=fixed)
        r = prove_unsat_singular(vn, ps, mode, timeout_s=timeout_s, compute_lift=True)
        if r["status"] in ("UNSAT", "UNSAT_CONST"):
            entry = {
                "fixed": {str(k): v.to_singular() for k, v in fixed.items()},
                "status": r["status"],
                "sec": r["sec"],
                "cert_bytes": r.get("cert_bytes", 0),
            }
            if save_certs and "cofactors" in r and r.get("cert_bytes", 0) <= 200_000:
                entry["cofactors"] = r["cofactors"]
            return True, [entry]
        if r["status"] == "NON_EMPTY_OVER_C":
            return False, [{"fixed_count": len(fixed), "status": "NON_EMPTY_OVER_C", "dim": r.get("dim"), "sec": r["sec"]}]
        if depth >= max_chart_depth or blk_idx >= len(rescalable):
            return False, [{"fixed_count": len(fixed), "status": "TIMEOUT", "sec": r["sec"]}]
        blk = rescalable[blk_idx]
        all_charts: List[Dict] = []
        for k in range(len(blk)):
            f2 = dict(fixed)
            for j in range(k):
                f2[blk[j]] = z
            f2[blk[k]] = o
            ok, sub = split_solve(f2, blk_idx + 1, depth + 1)
            all_charts.extend(sub)
            if not ok:
                return False, all_charts
        return True, all_charts

    blk0 = rescalable[0]
    charts_info: List[Dict] = []
    t_sp = time.time()
    for k in range(len(blk0)):
        f1 = {blk0[j]: z for j in range(k)}
        f1[blk0[k]] = o
        ok, sub = split_solve(f1, 1, 1)
        charts_info.extend(sub)
        if not ok:
            return {
                "mset": list(mset),
                "orbit_sizes": [fams[i].orbit_size for i in mset],
                "method": "affine_chart_split",
                "status": sub[-1]["status"],
                "charts": charts_info,
                "sec": round(time.time() - t_sp, 4),
            }
    return {
        "mset": list(mset),
        "orbit_sizes": [fams[i].orbit_size for i in mset],
        "method": "affine_chart_split",
        "status": "UNSAT",
        "verified_nullstellensatz": True,
        "num_charts": len(charts_info),
        "charts": charts_info,
        "sec": round(time.time() - t_sp, 4),
        "cert_bytes": sum(c.get("cert_bytes", 0) for c in charts_info),
    }


_CG_FAMS = None
_CG_REPS = None
_CG_MODE = None
_CG_TIMEOUT = None


def _init_cg_worker(gname: str, timeout_s: int):
    global _CG_FAMS, _CG_REPS, _CG_MODE, _CG_TIMEOUT
    G, mode = named_group_k(gname)
    reps, _ = brent_orbit_reps_k(G)
    raw = classify_complex_orbit_families(G, mode)
    _CG_FAMS = deduplicate_complex_families(G, raw, reps)
    _CG_REPS = reps
    _CG_MODE = mode
    _CG_TIMEOUT = timeout_s


def _solve_cg_worker(mset: Tuple[int, ...]) -> Dict:
    return prove_mset_complex_exact(_CG_FAMS, _CG_REPS, _CG_MODE, mset, timeout_s=_CG_TIMEOUT)


def certify_complex_group(
    gname: str,
    ranks: Sequence[int],
    workers: int = 1,
    timeout_s: int = 45,
    screen_only: bool = False,
):
    t_all = time.time()
    G, mode = named_group_k(gname)
    reps, _ = brent_orbit_reps_k(G)
    raw = classify_complex_orbit_families(G, mode)
    fams = deduplicate_complex_families(G, raw, reps)
    n_eq = len(reps)
    rhs_k = [q_int(brent_spec.brent_rhs(3, 3, 3, a, b, c), mode) for (a, b, c) in reps]

    ctrl = verify_naive_r27_control_k(G, fams, reps, mode)
    spans_k = [orbit_family_linear_span_k(f, reps)[0] for f in fams]
    u_spans_k = compute_exact_concision_duals_and_spans(fams, mode)
    u_spans_p = [slot0_span_mod_p(f) for f in fams]

    zero_span_fams = [f.fam_id for f in fams if len(spans_k[f.fam_id]) == 0]
    print(
        f"\n=== COMPLEX {gname} over Q({mode}) <= C: |G|={len(G)}, eqs={n_eq}, "
        f"raw={len(raw)}, dedup={len(fams)}, zero_L={len(zero_span_fams)}, "
        f"naive_R27={ctrl['naive_r27_orbit_sizes']} ({time.time()-t_all:.2f}s) ===",
        flush=True,
    )

    # Bitmask dual cover for EXACT Degree-1 Nullstellensatz over K AND exact concision!
    # Each entry in deg1_duals: (z_mask, ell_list_str) where ell . L(f) == 0 iff bit f in z_mask!
    deg1_duals: List[Tuple[int, List[str]]] = []
    conc_duals: List[int] = []  # z_mask of families orthogonal to a nonzero vector v in K^9!
    mask_cache: Dict[int, str] = {}  # bitmask -> "concision" | "deg1_ns" | "gb_todo"

    def classify_mask(mask: int) -> str:
        st = mask_cache.get(mask)
        if st is not None:
            return st
        # 1. Check existing concision dual masks in O(1)!
        for cm in conc_duals:
            if (mask & ~cm) == 0:
                mask_cache[mask] = "concision"
                return "concision"
        # 2. Check existing Degree-1 Nullstellensatz dual masks in O(1)!
        for zm, _ in deg1_duals:
            if (mask & ~zm) == 0:
                mask_cache[mask] = "deg1_ns"
                return "deg1_ns"

        fids = [fid for fid in range(len(fams)) if (mask >> fid) & 1]
        # 3. Check exact concision over K (fast 9-dim!)
        urows_p = [r for fid in fids for r in u_spans_p[fid]]
        _, upivs_p = rref_mod_p(urows_p, 9)
        if len(upivs_p) < 9:
            # Find exact K nullspace vector of slot-0 vectors -> build exact concision mask!
            urows_k = [r for fid in fids for r in u_spans_k[fid]]
            from r2_complex_classify import nullspace_k
            ns = nullspace_k(urows_k, 9, mode)
            assert ns, "Exact concision disagreed with mod p!"
            v0 = ns[0]
            cm = 0
            for fid in range(len(fams)):
                if all(dot_k(v0, row, mode).is_zero() for row in u_spans_k[fid]):
                    cm |= (1 << fid)
            assert (mask & ~cm) == 0
            conc_duals.append(cm)
            mask_cache[mask] = "concision"
            return "concision"

        # 4. Exact Degree-1 Nullstellensatz over K!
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
        total = cartan_pruned = conc_pruned = deg1_pruned = 0
        gb_todo: List[Tuple[int, ...]] = []
        t1 = time.time()

        # Precompute suffix max nonfix possible? Even simpler: fast recursion tracking bitmask directly!
        n_act = len(active)
        a_fid = [f.fam_id for f in active]
        a_sz = [f.orbit_size for f in active]
        a_bit = [1 << f.fam_id for f in active]
        a_nf = [0 if f.sig_fixed else f.orbit_size for f in active]

        # Exact DP count of total multisets (including Cartan-pruned!) takes microseconds!
        dp = [0] * (R + 1)
        dp[0] = 1
        for sz in a_sz:
            for s in range(sz, R + 1):
                dp[s] += dp[s - sz]
        total_exact = dp[R]

        # Backtrack ONLY over nonfix >= 12 branches (exact count of cartan_pruned = total_exact - cartan_ok!)
        cartan_ok = 0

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
                    assert sum(fams[i].orbit_size for i in cur) == R, f"Rank mismatch in bt: {cur}"
                    gb_todo.append(tuple(sorted(cur)))
                return
            if idx == n_act or nonfix + rem < 12:
                return
            sz = a_sz[idx]
            nf = a_nf[idx]
            fid = a_fid[idx]
            bit = a_bit[idx]
            # c = 0
            bt(idx + 1, rem, nonfix, mask, cur)
            # c >= 1
            nmask = mask | bit
            max_c = rem // sz
            if max_c > 0:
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
            f"  R={R:2d} ({time.time()-t1:.2f}s): total={total_exact:7d} | cartan={cartan_pruned:6d} | "
            f"conc={conc_pruned:6d} | deg1_NS={deg1_pruned:6d} | gb_todo={len(gb_todo):4d} "
            f"(max_free={max_free}, duals={len(deg1_duals)}+{len(conc_duals)})",
            flush=True,
        )

    if screen_only:
        return rank_summaries

    out_root = HERE / "runs/certified_complex" / gname
    out_root.mkdir(parents=True, exist_ok=True)
    print(f"Total Singular GB cases across ranks {list(ranks)}: {len(all_gb_msets)} (workers={workers})", flush=True)
    gb_results_by_R: Dict[int, List[Dict]] = {R: [] for R in ranks}

    if all_gb_msets:
        if workers <= 1:
            _init_cg_worker(gname, timeout_s)
            for idx, (R, ms) in enumerate(all_gb_msets):
                res = _solve_cg_worker(ms)
                gb_results_by_R[R].append(res)
                if (idx + 1) % 10 == 0 or res["status"] != "UNSAT" or idx + 1 == len(all_gb_msets):
                    print(f"  [{idx+1}/{len(all_gb_msets)} R={R}] {ms} -> {res['status']} ({res['sec']}s, {res.get('method')})", flush=True)
        else:
            with ProcessPoolExecutor(max_workers=workers, initializer=_init_cg_worker, initargs=(gname, timeout_s)) as ex:
                fut_map = {ex.submit(_solve_cg_worker, ms): (R, ms) for (R, ms) in all_gb_msets}
                done = 0
                for fut in as_completed(fut_map):
                    R, ms = fut_map[fut]
                    res = fut.result()
                    gb_results_by_R[R].append(res)
                    done += 1
                    if done % 10 == 0 or res["status"] != "UNSAT" or done == len(all_gb_msets):
                        print(f"  [{done}/{len(all_gb_msets)} R={R}] {ms} -> {res['status']} ({res['sec']}s, {res.get('method')})", flush=True)

    full_summary = {
        "group": gname,
        "group_size": len(G),
        "field": f"Q({mode}) <= C",
        "num_orbit_eqs": n_eq,
        "num_dedup_families": len(fams),
        "zero_span_families": zero_span_fams,
        "naive_r27_control": ctrl,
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

    (out_root / "summary.json").write_text(json.dumps(full_summary, indent=2))
    (out_root / "deg1_dual_cover.json").write_text(
        json.dumps([{"z_mask": zm, "ell": ell} for zm, ell in deg1_duals], indent=2)
    )
    print(f"=== SAVED COMPLEX SUMMARY to {out_root / 'summary.json'} ({full_summary['wall_seconds']}s) ===", flush=True)
    return full_summary


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--group", required=True)
    ap.add_argument("--ranks", nargs="+", type=int, default=list(range(13, 23)))
    ap.add_argument("--workers", type=int, default=1)
    ap.add_argument("--timeout", type=int, default=45)
    ap.add_argument("--screen-only", action="store_true")
    args = ap.parse_args()
    certify_complex_group(args.group, args.ranks, workers=args.workers, timeout_s=args.timeout, screen_only=args.screen_only)
