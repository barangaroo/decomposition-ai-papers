#!/usr/bin/env python3
"""discharge.py LEDGER IMPLICATIONS : fire every implication all of whose assumptions are already proved, until nothing changes.
An implication (m,n)<=ub only assumes bounds for cells with smaller m+n, so there is no circularity (asserted).
For the final claim LEDGER must be an empty file, and referee/audit.py must report RESULT CLEAN on IMPLICATIONS: this script trusts both."""
import json, sys
import climb
from implied import TABLE
TARGETS = "22,24 21,26 22,25 21,28 23,26 21,29 23,27 24,26 21,30 23,28 24,27 24,29 25,28 26,27 24,30 25,29 27,27 23,32 25,30 26,29 23,33 26,30 23,34 26,34 29,32"
if __name__ == '__main__':
    U = climb.Bounds([tuple(json.loads(l)[x] for x in ('m', 'n', 'ub')) for l in open(sys.argv[1])])
    imp = [json.loads(l) for l in open(sys.argv[2])]; fired = set()
    ok = lambda r: all(p.get('verdict') == 's VERIFIED UNSAT' for p in r['profiles'])
    while True:
        new = [i for i, r in enumerate(imp) if i not in fired and ok(r) and all(U(a, b) <= v for a, b, v in r['assumes'])]
        if not new: break
        for i in new:
            r = imp[i]; assert all(a + b < r['m'] + r['n'] for a, b, v in r['assumes']); fired.add(i); U.add(r['m'], r['n'], r['ub'])
    best = {}
    for r in imp: best[r['m'], r['n']] = min(r['ub'], best.get((r['m'], r['n']), 999))
    T = [tuple(map(int, c.split(','))) for c in TARGETS.split()]
    un = [c for c in T if U(*c) == TABLE[c]]; assert all(U(*c) >= TABLE[c] for c in TABLE), 'a proved bound is below a witness'
    A = climb.Bounds(); [A.add(*c, v) for c, v in TABLE.items()]
    def impl(c):
        B = climb.Bounds([(a, b, v) for (a, b), v in TABLE.items() if a + b < sum(c)]); return min(B(*c), best.get(c, 999)) == TABLE[c]
    print('implications', len(imp), 'fired', len(fired)); print('unconditional targets', len(un), un)
    print('proved as implications only', [c for c in T if c not in un and impl(c)]); print('open targets', [c for c in T if c not in un and not impl(c)])
    ns = [c for c in TABLE if U(*c) > TABLE[c]]; print('table cells not yet unconditional', len(ns), 'of these with no implication', sorted([c for c in ns if not impl(c)], key=sum))
