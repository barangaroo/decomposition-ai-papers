#!/usr/bin/env python3
"""crosscheck.py G8B_DIR: rows of pairs/ (run by g8-d) against g8-b's conditional/ rows: same pair -> same CNF hash, both verified."""
import glob, os, sys
import adapters as A
for p in sorted(glob.glob("pairs/pairs_*.csv")):
    q = sys.argv[1] + "/conditional/" + os.path.basename(p); a, b = ({tuple(map(A.parse, r["type"].split("|"))): r for r in A.rows(x) if A.good(r["cnf_sha"], r["proof_sha"], r["verdict"])} for x in (p, q)); c = a.keys() & b.keys()
    print("%-22s mine %3d  g8-b %3d  common %3d  CNF hash equal %3d  proof hash equal %3d  only mine %d  only g8-b %d" % (os.path.basename(p), len(a), len(b), len(c), sum(a[k]["cnf_sha"] == b[k]["cnf_sha"] for k in c), sum(a[k]["proof_sha"] == b[k]["proof_sha"] for k in c), len(a.keys() - c), len(b.keys() - c)))
