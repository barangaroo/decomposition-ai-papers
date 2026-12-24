#!/usr/bin/env python3
"""Conditional proofs: runs g10-theory's chain.prove (two-sided LP + cake_lpr-checked SAT eliminations) for one cell with
U = chain.bounds(TABLE values of cells with smaller m+n), recording every bound that is read.
implied.py TDIR m n [tl] [cellmax] [procs].  Result: cond/m_n.json with 'assumes'.  The cell is NOT proved until every
'table' value there is proved.  TDIR and commit as in scan.py; enc must be compiled (g++ -O2 -std=c++17 enc.cpp -o enc)."""
import json, os, sys, time
sys.path.insert(0, sys.argv[1])
import chain, local  # noqa: E402
from multiprocessing import Pool
m, n = map(int, sys.argv[2:4])
tl = int(sys.argv[4]) if len(sys.argv) > 4 else 200
cm = float(sys.argv[5]) if len(sys.argv) > 5 else 3600
T = chain.table(); ex = T[m, n]
# DROP="25,27;26,26": do not use these table values; bounds() then derives what follows by deletion from other cells
for c in filter(None, os.environ.get("DROP", "").split(";")): T.pop(tuple(map(int, c.split(","))))
B = chain.bounds({k: v for k, v in T.items() if sum(k) < m + n}, stop=m + n - 1)


def log(s): print(time.strftime("%H:%M:%S"), s, flush=True)


if __name__ == "__main__":
    U = {k: v for k, v in B.items()}
    with Pool(int(sys.argv[6]) if len(sys.argv) > 6 else 3) as P:
        r = chain.prove(m, n, ex + 1, U, tl, cm, P, log)
    if not r:
        log("%d,%d open" % (m, n)); sys.exit(1)
    # the bounds read: recompute both enumerations with a recording table
    read = {}

    class R2(dict):
        def __getitem__(s, k):
            read[min(k), max(k)] = B[k]
            return B[k]
    for a, b in ((m, n), (n, m)):
        try: local.Cell(a, b, ex + 1, R2())
        except local.TooBig: pass
    r["assumes"] = [[p, q, v, "table" if T.get((p, q)) == v else "derived"] for (p, q), v in sorted(read.items())]
    r["status"] = "CONDITIONAL on every bound in 'assumes'"
    d = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cond"); os.makedirs(d, exist_ok=True)
    json.dump(r, open("%s/%d_%d.json" % (d, m, n), "w"))
    log("%d,%d CONDITIONALLY PROVED, mode %s, %d SAT refutations, %.0fs" % (m, n, r["mode"], len(r["sat"]), r["seconds"]))
