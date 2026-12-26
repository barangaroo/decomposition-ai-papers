#!/usr/bin/env python3
"""One-sided refutation of single column profiles with g8-a's pairs.py (claude/exact-g8-a 5ed4875 + g10-plan-pairs.diff, order only).
oneprof.py PLANDIR WORK JOBS TL MAXSEC m n e PROFILE ...     PROFILE like 2:11,3:20 ; env G10_WEAKER, G10_LEDGER, FIRST as there.
Appends to G10_LEDGER/pairs.jsonl; resumes from G10_LEDGER/partial."""
import json, os, sys
sys.path.insert(0, sys.argv[1])
import pairs as Q  # noqa: E402
from multiprocessing import Pool
w, j, tl, mx, m, n, e = sys.argv[2], *map(int, sys.argv[3:9])
os.makedirs(w, exist_ok=True)
with Pool(j) as P:
    for a in sys.argv[9:]:
        p = {int(x.split(":")[0]): int(x.split(":")[1]) for x in a.split(",")}
        if (m, n, e, Q.norm(p), ()) in Q.stored(): print(a, "already stored"); continue
        r = Q.prove((m, n, e, p, {}), P, j, tl, mx, w)
        if r: open(Q.OUT, "a").write(json.dumps(r) + "\n")
        print("PROFILE", a, "PROVED" if r else "OPEN", flush=True)
