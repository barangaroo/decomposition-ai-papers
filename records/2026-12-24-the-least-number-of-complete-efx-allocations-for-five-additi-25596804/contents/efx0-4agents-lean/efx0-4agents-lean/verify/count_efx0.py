#!/usr/bin/env python3
"""Independent brute-force count of complete EFX_0 allocations (stdlib only, integers only).

For each profile in data/efx_certs.json -> "extremal_min_survivor_frontier", enumerate
all n^m complete allocations and count those that are EFX_0:

    for all agents i != j and every good g in A_j:  v_i(A_i) >= v_i(A_j) - v_i(g),

i.e. v_i(A_i) >= v_i(A_j) - min_{g in A_j} v_i(g) whenever A_j is non-empty.
Zero-valued goods are included (this is EFX_0, not EFX_+).

Written separately from verifier_v1_py.py / verifier_v2_cpp.cpp; it shares no code with them.
Usage: python3 -I verify/count_efx0.py [path/to/efx_certs.json]
"""
if not __debug__:
    raise SystemExit("Verification requires assertions; do not run with python -O")

import itertools
import json
import sys
from pathlib import Path


def count_efx0(V):
    n, m = len(V), len(V[0])
    count = 0
    survivors = []
    for alloc in itertools.product(range(n), repeat=m):
        # bundle value and min good value, per (viewer i, owner j)
        val = [[0] * n for _ in range(n)]
        mn = [[None] * n for _ in range(n)]
        for g, j in enumerate(alloc):
            for i in range(n):
                x = V[i][g]
                val[i][j] += x
                if mn[i][j] is None or x < mn[i][j]:
                    mn[i][j] = x
        ok = True
        for i in range(n):
            own = val[i][i]
            for j in range(n):
                if j != i and mn[i][j] is not None and own < val[i][j] - mn[i][j]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            count += 1
            survivors.append(list(alloc))
    return count, survivors


def main():
    default = Path(__file__).resolve().parent.parent / "data" / "efx_certs.json"
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else default
    data = json.loads(path.read_text(), parse_float=lambda s: (_ for _ in ()).throw(ValueError(s)))
    all_ok = True
    for w in data["extremal_min_survivor_frontier"]:
        V = w["V"]
        assert all(isinstance(x, int) and x >= 0 for row in V for x in row)
        c, surv = count_efx0(V)
        claimed = w["exact_efx0_count"]
        listed_ok = all(s in surv for s in w["surviving_allocations"])
        ok = (c == claimed) and listed_ok
        all_ok &= ok
        print(f"n={len(V)} m={len(V[0])}: EFX_0 allocations = {c} of {len(V) ** len(V[0])}"
              f" (file says {claimed}; listed survivors present: {listed_ok}) {'OK' if ok else 'MISMATCH'}")
    print("COUNT PASS" if all_ok else "COUNT FAIL")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
