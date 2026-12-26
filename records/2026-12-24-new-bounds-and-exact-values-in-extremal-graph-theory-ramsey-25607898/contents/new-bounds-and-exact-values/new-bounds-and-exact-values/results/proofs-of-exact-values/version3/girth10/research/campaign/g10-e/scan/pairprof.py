#!/usr/bin/env python3
"""Refute ONE column profile by pairs with every row profile (g8-a's pairs.py, README 'Profile pairs').
pairprof.py PLANDIR WORK JOBS TL MAXSEC m n e PROFILE       env G10_WEAKER, G10_LEDGER, FIRST
Row profiles = plan.plan(m,n) for the transpose.  Appends every pair record (LP-only ones too) to G10_LEDGER/pairs.jsonl; resumable."""
import json, os, sys
sys.path.insert(0, sys.argv[1])
import pairs as Q, plan as PL  # noqa: E402
from multiprocessing import Pool
w, jobs, tl, mx, m, n, e = sys.argv[2], *map(int, sys.argv[3:9]); os.makedirs(w, exist_ok=True)
C = {int(x.split(":")[0]): int(x.split(":")[1]) for x in sys.argv[9].split(",")}
B = [p for p in PL.plan(m, n) if p["rows"] == n][0]; assert B["E"] == e and B["cols"] == m
R = [{k: a.count(k) for k in sorted(set(a))} for a, _, _ in B["profiles"]]
D = Q.stored(); J = [(m, n, e, C, r) for r in R if (m, n, e, Q.norm(C), Q.norm(r)) not in D]
print(len(R), "row profiles,", len(J), "to do", flush=True); left = []
with Pool(jobs) as P, open(Q.OUT, "a") as g:
    for j, r in zip(J, P.imap(Q.prove, J, 1)):
        if isinstance(r, dict): g.write(json.dumps(r) + "\n")
        else: left.append((r or 10**9, j))
    g.flush(); print("left after LP:", len(left), flush=True); bad = 0
    for _, j in sorted(left, key=lambda x: x[0]):
        r = Q.prove(j, P, jobs, tl, mx, w)
        if r: g.write(json.dumps(r) + "\n"); g.flush()
        else: bad += 1
        print("PAIR", j[4], "REFUTED" if r else "OPEN", flush=True)
print("PROFILE", sys.argv[9], "ALL PAIRS REFUTED" if not bad else "OPEN, %d pairs left" % bad, flush=True)
