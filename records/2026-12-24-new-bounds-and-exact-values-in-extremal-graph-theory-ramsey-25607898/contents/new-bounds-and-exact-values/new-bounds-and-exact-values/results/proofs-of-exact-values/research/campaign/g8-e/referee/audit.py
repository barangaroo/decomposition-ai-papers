#!/usr/bin/env python3
"""Own cover enumeration for the 4 roots; compares with run_cert.cover semantics by listing counts, audits existing case CSVs."""
import csv, glob, os, sys
def P(n, mx):
    return [()] if n == 0 else [(a,) + r for a in range(1, min(n, mx) + 1) for r in P(n - a, a)]
sys.path.insert(0, '..'); import run_cert as R   # only to compare against
for nm, m, L, W, R0 in [('S17_25_16', 17, 25, 16, []), ('S19_22_21', 19, 22, 21, [(3, 5)]), ('S18_23_18', 18, 23, 18, [(2, 6)]), ('S19_25_20', 19, 25, 20, [(3, 3), (2, 8)])]:
    mine = {(D, p) for D in range(1, m) if D * m >= 2 * L + 4 * W for p in P(D, D) if not any(sum(x >= 2 for x in p) < A and sum(x == 1 for x in p) < B for A, B in R0)}
    c = list(R.cover(m, L, W, R0)); f = f'../cases/{nm}.csv'; rows = list(csv.DictReader(open(f))) if os.path.exists(f) else []
    print(nm, 'cases', len(mine), 'same as run_cert.cover', mine == set(c) and len(c) == len(mine), 'D', min(d for d, _ in mine), '..', m - 1, '| rows so far', len(rows), 'verdicts', {r['verdict'] for r in rows}, 'dup', len(rows) - len({(r['D'], r['parts']) for r in rows}))
