#!/usr/bin/env python3
"""Copy this thread's hybrid.py records for (27,31) and (29,30) from a checkout of g8-a's g10-plan (commit 9209875) into
hybrid_g10e.jsonl, and print which column profiles of the plan are still open.  collect.py PLANDIR
CONDITIONAL records: each holds only if every bound in its 'assumes' is proved."""
import json, os, sys
D = sys.argv[1]; sys.path.insert(0, D)
import plan as PL  # noqa: E402
H = os.path.dirname(os.path.abspath(__file__))
rec = [r for r in map(json.loads, open(D + "/hybrid.jsonl")) if (r["m"], r["n"]) in ((27, 31), (31, 27), (29, 30), (30, 29))]
open(H + "/hybrid_g10e.jsonl", "w").write("".join(json.dumps(r) + "\n" for r in rec))
key = lambda r: (r["m"], r["n"], r["e"], tuple(sorted((int(a), b) for a, b in r["profile"].items())))
K = {key(r) for r in rec}
for m, n in ((27, 31), (29, 30)):
    for p in PL.plan(m, n):
        L = [(p["rows"], p["cols"], p["E"], tuple(sorted((k, a.count(k)) for k in set(a)))) for a, _, s in p["profiles"]]
        op = [q[3] for q in L if q not in K]
        print("(%d,%d) as %dx%d: %d profiles, %d refuted, open: %s" % (m, n, p["rows"], p["cols"], len(L), len(L) - len(op), op if len(op) < 12 else len(op)))
# These runs used commit 9209875 plus g10-plan.diff (DROP: leave out unproved table values; root order: rows of degree >= ceil(e/m) first)
# with DROP="25,27;26,26;26,27;27,28" at first, and DROP="25,27;27,28" (so (26,26)<=71 is assumed) from 10:28 UTC on 23 Dec.
