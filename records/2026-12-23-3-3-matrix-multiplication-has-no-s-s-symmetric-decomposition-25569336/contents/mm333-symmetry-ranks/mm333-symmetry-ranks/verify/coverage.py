#!/usr/bin/env python3
"""Coverage check for the results over the complex numbers (Theorems 2 and 3, and the certificates behind Remark 1).

For G = A4^diag x S3 and D4^diag x S3 (lengths R = 12..26), C4^diag x S3 (R = 12..21) and
A4^diag x C3 (R = 12..20) this script re-enumerates, independently of the search program's
bookkeeping, every multiset of orbit families of total length R that passes the cyclic-orbit
bound of Theorem 1 (at least 12 terms outside the fixed points of the cyclic shift) and, for
C4^diag x S3 only, the involution inequalities of Lemma 4. For each multiset it decides:

  (a) some stored linear functional ell (re-verified here: ell . rhs = 1 and ell vanishes on
      every orbit-sum of every family of the multiset) proves it impossible; or
  (b) the first factors of all its families span a proper subspace of Mat_3 (exact rank over
      Q(omega) or Q(i); a reduction modulo a prime is used only to confirm full rank); or
  (c) it is one of the multisets with a stored Nullstellensatz certificate.

It asserts that every multiset falls under (a), (b) or (c), and that the multiset totals
agree with the counts printed in the paper. The certificates themselves are replayed by
check.py (all of them with --full-replay). Lengths R <= 11 are excluded by Theorem 1.

What it does not check: that the orbit-family catalogue is complete. That rests on the
argument of Section 3.3 as implemented in r2_complex_classify.py.
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
sys.path.insert(0, str(HERE))

import brent_spec
from check import load_json_gz, parse_const_k
from r2_complex_classify import (
    brent_orbit_reps_k,
    classify_complex_orbit_families,
    deduplicate_complex_families,
    orbit_family_linear_span_k,
    q_int,
    q_one,
    rref_k,
)
from r2_complex_certify import compute_exact_concision_duals_and_spans, dot_k
from r4_complex_certify import compute_involution_fp_stats_k
from r2_complex_fast import rref_mod_p, slot0_span_mod_p
from r3_complex_certify import named_group_r3_all_k

NONFIX_MIN = 12

GROUPS = {
    "A4_x_S3": {
        "duals": ["A4_x_S3.deg1.json"],
        "conc": [],
        "summaries": [("A4_x_S3.summary.json.gz", list(range(13, 27)))],
        "large": ["A4_x_S3_R25_26_large_certs.json.gz"],
        "single": [],
        "expect_total": 14272128, "total_from": 13,
        "expect_cert": 2675, "rmin": 12, "rmax": 26, "involution": False,
    },
    "D4_x_S3": {
        "duals": ["D4_x_S3_R13_23.deg1.json", "D4_x_S3_R24.deg1.json", "D4_x_S3_R25.deg1.json", "D4_x_S3_R26.deg1.json"],
        "conc": ["D4_x_S3_R24.conc.json", "D4_x_S3_R25.conc.json", "D4_x_S3_R26.conc.json"],
        "summaries": [
            ("D4_x_S3_R13_23.summary.json.gz", list(range(13, 24))),
            ("D4_x_S3_R24.summary.json.gz", [24]),
            ("D4_x_S3_R25.summary.json.gz", [25]),
            ("D4_x_S3_R26.summary.json.gz", [26]),
        ],
        "large": [],
        "single": ["D4_x_S3_R26_cert_15_110.json.gz"],
        "expect_total": 70358384, "total_from": 13,
        "expect_cert": 8811, "rmin": 12, "rmax": 26, "involution": False,
    },
    "C4_x_S3": {
        "duals": ["C4_x_S3.deg1.json"],
        "conc": [],
        "summaries": [("C4_x_S3_R12_22.summary.json.gz", list(range(12, 22)))],
        "closed": ["C4_x_S3_R21_22_closed.summary.json.gz"],
        "large": [],
        "single": [],
        "expect_total": 269772, "total_from": 12,
        "expect_cert": 112, "rmin": 12, "rmax": 21, "involution": True,
    },
    "A4_x_C3": {
        "duals": ["A4_x_C3.deg1.json"],
        "conc": ["A4_x_C3.conc.json"],
        "summaries": [("A4_x_C3_R12_20.summary.json.gz", list(range(12, 21)))],
        "closed": ["A4_x_C3_R19_20_closed.summary.json.gz"],
        "large_list": ["A4_x_C3_R19_20_large_certs.json.gz"],
        "large": [],
        "single": [],
        "expect_total": 854486, "total_from": 12,
        "expect_cert": 1538, "rmin": 12, "rmax": 20, "involution": False,
    },
}


def coverage(gname: str, spec: dict, drop_functional=None, drop_cert=None) -> dict:
    """drop_functional / drop_cert remove one functional or one certificate (mutation tests in stress.py)."""
    t0 = time.time()
    G, mode = named_group_r3_all_k(gname)
    reps, _ = brent_orbit_reps_k(G)
    fams = deduplicate_complex_families(G, classify_complex_orbit_families(G, mode), reps)
    rhs = [q_int(brent_spec.brent_rhs(3, 3, 3, a, b, c), mode) for (a, b, c) in reps]
    spans = [orbit_family_linear_span_k(f, reps)[0] for f in fams]
    u_exact = compute_exact_concision_duals_and_spans(fams, mode)
    u_modp = [slot0_span_mod_p(f) for f in fams]
    nf = len(fams)

    # (a) verified functionals; the mask is recomputed from the functional itself.
    dual_masks = []
    for fn in spec["duals"]:
        for de in json.loads((DATA / fn).read_text()):
            ell = [parse_const_k(s, mode) for s in de["ell"]]
            assert dot_k(ell, rhs, mode) == q_one(mode)
            zm = 0
            for fid in range(nf):
                if all(dot_k(ell, row, mode).is_zero() for row in spans[fid]):
                    zm |= 1 << fid
            assert (int(de["z_mask"]) & ~zm) == 0, "stored mask claims a family the functional does not vanish on"
            dual_masks.append(zm)
    dual_masks = sorted(set(dual_masks), key=lambda m: -bin(m).count("1"))
    if drop_functional is not None:
        dual_masks.pop(drop_functional)

    conc_cache: dict = {}

    def concision_fails(mask: int) -> bool:
        r = conc_cache.get(mask)
        if r is not None:
            return r
        fids = [i for i in range(nf) if (mask >> i) & 1]
        _, pv = rref_mod_p([row for i in fids for row in u_modp[i]], 9)
        if len(pv) == 9:
            r = False  # full rank modulo p implies full rank over the number field
        else:
            M, _ = rref_k([row for i in fids for row in u_exact[i]], 9, mode)
            r = len(M) < 9
        conc_cache[mask] = r
        return r

    cov_cache: dict = {}

    def covered(mask: int) -> str:
        c = cov_cache.get(mask)
        if c is not None:
            return c
        c = ""
        for zm in dual_masks:
            if (mask & ~zm) == 0:
                c = "functional"
                break
        if not c and concision_fails(mask):
            c = "concision"
        cov_cache[mask] = c
        return c

    # (c) multisets carrying a stored certificate (cofactors inline, in a large-certificate file, or a single file).
    RMIN, RMAX = spec["rmin"], spec["rmax"]
    closed = {}
    for fn in spec.get("closed", []):
        for rs_, rd in load_json_gz(DATA / fn)["ranks"].items():
            for e in rd["results"]:
                if e["status"] == "UNSAT":
                    closed[(int(rs_), tuple(sorted(e["mset"])))] = e
    large_list = set()
    for fn in spec.get("large_list", []):
        for x in load_json_gz(DATA / fn):
            large_list.add(tuple(sorted(x["mset"])))
    cert = set()
    claimed = set()
    for fn, rlist in spec["summaries"]:
        sd = load_json_gz(DATA / fn)
        for R in rlist:
            rs = sd["ranks"][str(R)]
            for e in rs["gb_results"]:
                key = (R, tuple(sorted(e["mset"])))
                claimed.add(key)
                ee = e if e["status"] == "UNSAT" else closed.get(key)
                assert ee is not None and ee["status"] == "UNSAT", key
                if "cofactors" in ee or "charts" in ee or key[1] in large_list:
                    cert.add(key)
    for fn in spec["large"]:
        for e in load_json_gz(DATA / fn):
            cert.add((e["rank"], tuple(sorted(e["mset"]))))
    for fn in spec["single"]:
        e = load_json_gz(DATA / fn)
        ms = tuple(sorted(e["mset"]))
        cert.add((sum(fams[i].orbit_size for i in ms), ms))
    if drop_cert is not None:
        cert.discard(sorted(cert)[drop_cert])
    assert drop_cert is not None or cert == claimed, "a multiset reported impossible has no stored certificate"
    assert drop_cert is not None or len(cert) == spec["expect_cert"]

    inv_stats = None
    if spec["involution"]:
        invs, inv_stats = compute_involution_fp_stats_k(G, fams, mode)
        assert len(invs) >= 1

    def involution_excluded(R, ms):
        if inv_stats is None:
            return False
        for hi in range(len(inv_stats[0])):
            fa = sum(inv_stats[i][hi][0] for i in ms)
            fp = sum(inv_stats[i][hi][1] for i in ms)
            fm = sum(inv_stats[i][hi][2] for i in ms)
            if fa > (2 * R - 26) - (R % 2) or fm > R - 14 or fp > R - 12:
                return True
        return False

    active = [f for f in fams if len(spans[f.fam_id]) > 0 and f.orbit_size <= RMAX]
    active.sort(key=lambda f: (f.orbit_size, f.fam_id))
    sz = [f.orbit_size for f in active]
    nfx = [0 if f.sig_fixed else f.orbit_size for f in active]
    bit = [1 << f.fam_id for f in active]
    fid_of = [f.fam_id for f in active]
    n = len(active)

    stats = {"masks": 0, "masks_uncovered": 0, "msets_uncovered": 0}
    uncovered = set()

    def enum_multiplicities(sel, R_used_min, RMIN=RMIN, RMAX=RMAX):
        # all multiplicity vectors c_i >= 1 on the selected families with total <= RMAX
        out = []

        def rec(k, tot, nonfix, cur):
            if k == len(sel):
                if RMIN <= tot <= RMAX and nonfix >= NONFIX_MIN:
                    out.append((tot, tuple(sorted(cur))))
                return
            i = sel[k]
            c = 1
            while tot + c * sz[i] + sum(sz[j] for j in sel[k + 1:]) <= RMAX:
                rec(k + 1, tot + c * sz[i], nonfix + c * nfx[i], cur + [fid_of[i]] * c)
                c += 1

        rec(0, 0, 0, [])
        return out

    def dfs(i, mask, tot_min, sel, RMAX=RMAX):
        if i == n:
            if not sel:
                return
            stats["masks"] += 1
            if covered(mask):
                return
            stats["masks_uncovered"] += 1
            for R, ms in enum_multiplicities(sel, tot_min):
                if involution_excluded(R, ms):
                    continue
                stats["msets_uncovered"] += 1
                uncovered.add((R, ms))
            return
        dfs(i + 1, mask, tot_min, sel)
        if tot_min + sz[i] <= RMAX:
            dfs(i + 1, mask | bit[i], tot_min + sz[i], sel + [i])

    dfs(0, 0, 0, [])
    missing = uncovered - cert
    assert not missing, f"{len(missing)} multisets neither excluded nor certified, e.g. {sorted(missing)[:3]}"

    # Totals of all multisets (before any filter) for R = 13..26, compared with the paper.
    dp = [0] * (RMAX + 1)
    dp[0] = 1
    for s in sz:
        for t in range(s, RMAX + 1):
            dp[t] += dp[t - s]
    tot_13_26 = sum(dp[spec["total_from"]:RMAX + 1])
    assert tot_13_26 == spec["expect_total"], (tot_13_26, spec["expect_total"])
    return {
        "group": gname, "families": nf, "active": n, "functionals": len(dual_masks),
        "masks": stats["masks"], "masks_uncovered": stats["masks_uncovered"],
        "uncovered": len(uncovered), "certified": len(cert), "total_R12": dp[12], "total_13_26": tot_13_26,
        "rmin": RMIN, "rmax": RMAX, "total_from": spec["total_from"],
        "sec": round(time.time() - t0, 1),
    }


def main() -> None:
    for g, spec in GROUPS.items():
        r = coverage(g, spec)
        print(f"COVERAGE_{g}_OK: {r['families']} families ({r['active']} with nonzero orbit sums), "
              f"{r['functionals']} distinct functional masks, {r['masks']} family sets examined, "
              f"{r['uncovered']} multisets left for certificates, {r['certified']} certified; "
              f"all multisets: {r['total_R12']} at R=12, {r['total_13_26']} at R={r['total_from']}..{r['rmax']}")
    print("COVERAGE_ALL_OK")


if __name__ == "__main__":
    main()
