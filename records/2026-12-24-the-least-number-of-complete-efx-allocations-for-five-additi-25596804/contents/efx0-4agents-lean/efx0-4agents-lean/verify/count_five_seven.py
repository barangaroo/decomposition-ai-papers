#!/usr/bin/env python3
"""Exhaustive count of complete EFX_0 allocations for the 5-agent, 7-good profile in
data/five_seven.json (integers only, standard library only).

An allocation is EFX_0 when, for all agents i != j and EVERY good g in A_j (zero-valued goods
included), v_i(A_i) >= v_i(A_j minus {g}). This program builds every bundle explicitly and tests
every single-good removal; it does not use the min-good shortcut of count_five_seven_masks.py.

Usage: python3 -I verify/count_five_seven.py [path/to/five_seven.json]
Expected last line: FIVE-SEVEN COUNT PASS (5 of 78125)
"""
import itertools
import json
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("Verification requires assertions; do not run with python -O")


def efx0(V, owners):
    n = len(V)
    bundles = [[g for g, o in enumerate(owners) if o == j] for j in range(n)]
    for i in range(n):
        own = sum(V[i][g] for g in bundles[i])
        for j in range(n):
            if j == i:
                continue
            for g in bundles[j]:
                rest = sum(V[i][h] for h in bundles[j] if h != g)
                if rest > own:
                    return False
    return True


def census(V):
    n, m = len(V), len(V[0])
    return [a for a in itertools.product(range(n), repeat=m) if efx0(V, a)]


def main():
    default = Path(__file__).resolve().parent.parent / "data" / "five_seven.json"
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else default
    d = json.loads(path.read_text(), parse_float=lambda s: (_ for _ in ()).throw(ValueError(s)))
    V = d["V"]
    n, m = len(V), len(V[0])
    assert (n, m) == (d["n"], d["m"]) == (5, 7)
    assert all(isinstance(x, int) and x > 0 for row in V for x in row), "entries must be positive integers"
    surv = census(V)
    listed = sorted(tuple(o - 1 for o in a) for a in d["surviving_allocations_owner_of_each_good_1based"])
    print(f"complete allocations enumerated: {n ** m}")
    for a in surv:
        print("EFX_0 allocation (owner of goods 1..7):", tuple(o + 1 for o in a))
    assert len(surv) == d["exact_efx0_count"] == 5, len(surv)
    assert sorted(surv) == listed, "survivor list differs from the data file"
    # Structure stated in the paper: goods 1,2,3,5,6,7 to agents 1,3,4,2,2,5; good 4 to anyone.
    assert all(a[:3] == (0, 2, 3) and a[4:] == (1, 1, 4) for a in surv)
    assert sorted(a[3] for a in surv) == list(range(5))
    print(f"FIVE-SEVEN COUNT PASS ({len(surv)} of {n ** m})")


if __name__ == "__main__":
    main()
