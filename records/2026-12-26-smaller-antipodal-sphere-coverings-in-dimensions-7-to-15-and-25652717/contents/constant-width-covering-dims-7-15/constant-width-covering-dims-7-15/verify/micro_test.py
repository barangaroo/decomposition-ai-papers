#!/usr/bin/env python3
"""Quick exact check (under 60 s) of the nine bounds, a base case and three corrupted inputs.

Modes:
  default    : Exact pure-Python Fraction verification of ALL 9 new bounds d = 7..15
               (Farkas boundedness + exact 1-skeleton completeness + covering bound < 2d/(d-1)).
  --base     : Solved base-case control: verifies BPR d = 7 (w_7 = 112) and d = 8 (E_8, w_8 = 240,
               covering radius pi/4) via the identical pure-Python exact engine.
  --mutate   : Negative-control mutant: verifies that (1) dropping a vertex from d=7 triggers
               1-skeleton failure, (2) weakening norm ceiling R_0 -> R_0 - 1 triggers norm-ceiling
               failure, and (3) a valid Farkas-bounded 1-skeleton-complete d=7 cross-polytope
               triggers the covering-threshold failure (propagated as nonzero exit).
"""
from __future__ import annotations
import argparse
import copy
import json
import os
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import verifier_exact as ve


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", action="store_true")
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    if args.mutate:
        # Must FAIL (nonzero exit) to prove the exact verifier kills lethal corruptions!
        data = json.load(open(os.path.join(here, "certificates_d7_d15.json")))
        # 1. Dropped vertex from d=7 -> must trigger 1-skeleton completeness failure
        rec1 = copy.deepcopy(data["records"][0])
        rec1["vertices_common_den"].pop()
        rec1["n_vertices"] -= 1
        try:
            ve.verify_record(rec1, check_bpr_improvement=True)
            print("ERROR: dropped-vertex mutant unexpectedly passed!")
            return 0
        except AssertionError as e:
            if "Incomplete 1-skeleton" not in str(e):
                print(f"ERROR: dropped-vertex mutant hit wrong check: {e}")
                return 0
        # 2. Weakened norm ceiling R_0 - 1 -> must trigger norm-ceiling failure in build_exact_H
        S0 = 1 << int(data["records"][0]["scale_bits"])
        R_bad = [ve.isqrt_ceil(sum(c * c for c in g) * S0 * S0) for g in data["records"][0]["generators"]]
        R_bad[0] -= 1
        try:
            ve.verify_record(data["records"][0], check_bpr_improvement=True, supplied_R_list=R_bad)
            print("ERROR: weakened norm-ceiling mutant unexpectedly passed!")
            return 0
        except AssertionError as e:
            if "Norm ceiling R is NOT an upper bound" not in str(e):
                print(f"ERROR: norm-ceiling mutant hit wrong check: {e}")
                return 0
        # 3. Valid Farkas-bounded 1-skeleton-complete d=7 cross-polytope -> let covering-threshold failure exit nonzero!
        ve.verify_record(ve.make_d7_cross_polytope_breach_record(), check_bpr_improvement=False)
        print("ERROR: covering-threshold mutant unexpectedly passed!")
        return 0

    if args.base:
        sys.argv = [sys.argv[0], "--base"]
        return ve.main()

    sys.argv = [sys.argv[0]]
    return ve.main()


if __name__ == "__main__":
    sys.exit(main())
