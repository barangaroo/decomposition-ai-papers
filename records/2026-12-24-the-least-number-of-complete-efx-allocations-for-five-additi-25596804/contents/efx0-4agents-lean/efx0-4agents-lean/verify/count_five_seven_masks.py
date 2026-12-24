#!/usr/bin/env python3
"""Second, separately written count for data/five_seven.json.

Method: precompute, for each agent i and each subset S of the 7 goods (a bitmask), the value
v_i(S) and the least value min_{g in S} v_i(g). For additive valuations, an allocation is EFX_0
iff for all i != j with A_j non-empty: v_i(A_i) >= v_i(A_j) - min_{g in A_j} v_i(g).
Allocations are enumerated as sequences of bundle masks, not as owner vectors.

Usage: python3 -I verify/count_five_seven_masks.py [path/to/five_seven.json]
Expected last line: MASK COUNT PASS (5)
"""
import json
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("Verification requires assertions; do not run with python -O")


def tables(V):
    m = len(V[0])
    val = [[0] * (1 << m) for _ in V]
    low = [[None] * (1 << m) for _ in V]
    for i, row in enumerate(V):
        for S in range(1, 1 << m):
            g = (S & -S).bit_length() - 1
            T = S & (S - 1)
            val[i][S] = val[i][T] + row[g]
            low[i][S] = row[g] if low[i][T] is None else min(low[i][T], row[g])
    return val, low


def count(V):
    n, m = len(V), len(V[0])
    val, low = tables(V)
    full = (1 << m) - 1
    found = []

    def rec(j, left, masks):
        if j == n - 1:
            ms = masks + [left]
            for i in range(n):
                own = val[i][ms[i]]
                for k in range(n):
                    if k != i and ms[k] and own < val[i][ms[k]] - low[i][ms[k]]:
                        return
            found.append(tuple(ms))
            return
        S = left
        while True:  # every submask of 'left', including 0
            rec(j + 1, left & ~S, masks + [S])
            if S == 0:
                break
            S = (S - 1) & left

    rec(0, full, [])
    return found


def main():
    default = Path(__file__).resolve().parent.parent / "data" / "five_seven.json"
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else default
    d = json.loads(path.read_text(), parse_float=lambda s: (_ for _ in ()).throw(ValueError(s)))
    V = d["V"]
    found = count(V)
    owners = sorted(tuple(next(j for j, S in enumerate(ms) if S >> g & 1) for g in range(len(V[0]))) for ms in found)
    listed = sorted(tuple(o - 1 for o in a) for a in d["surviving_allocations_owner_of_each_good_1based"])
    assert len(found) == 5, len(found)
    assert owners == listed
    print(f"MASK COUNT PASS ({len(found)})")


if __name__ == "__main__":
    main()
