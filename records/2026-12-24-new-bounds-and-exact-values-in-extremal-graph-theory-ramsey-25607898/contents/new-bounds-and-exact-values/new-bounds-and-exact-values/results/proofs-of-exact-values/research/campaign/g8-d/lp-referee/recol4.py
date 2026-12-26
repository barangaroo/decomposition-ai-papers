#!/usr/bin/env python3
"""Solve g8-e's col4 cases again.   recol4.py COL4DIR LEDGER.csv SCRATCH [JOBS]    root types are listed by enc4.roots, not read from the ledger; CNF hash, proof hash, size and verdict are compared."""
import csv, os, sys
from concurrent.futures import ThreadPoolExecutor
d, led, os.environ["WORK"] = sys.argv[1:4]; J = int(sys.argv[4]) if len(sys.argv) > 4 else 2; sys.path.insert(0, d); import enc4, run4
R = {(r["pair"], r["type"]): r for r in csv.DictReader(open(led))}; T = []
for q in sorted({k[0] for k in R}): r, y = q.split("@"); T += [(q, run4.degs(r), int(y), t) for t in enc4.roots(run4.degs(r), int(y))]
print("types", len(T), "ledger", len(R), "same set", {(q, run4.name(t)) for q, _, _, t in T} == set(R), flush=True)
def go(a):
    q, r, y, t = a; x = run4.certify(r, y, t, 100000); o = R[q, run4.name(t)]; ok = [x[0] == o["cnf_sha"], x[1] == o["proof_sha"], str(x[2]) == o["proof_bytes"], x[3]]; print(q, run4.name(t), *ok, x[4], flush=True); return ok == [True, True, True, "s VERIFIED UNSAT"]
with ThreadPoolExecutor(J) as ex: print("reproduced", sum(ex.map(go, T)), "of", len(T))
