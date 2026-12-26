#!/usr/bin/env python3
"""Rerun recorded cube2 runs from scratch (no cache): recheck.py m n ub COUNT SEED MAXSEC
Picks COUNT random runs of cubes.csv with seconds <= MAXSEC (and every cover), rebuilds each CNF from deps.csv,
solves it, checks it with cake_lpr and compares CNF and proof hashes."""
import csv, os, random, sys, tempfile
import cube2, enc2, ledger
from cert import prove, sha_file
m, n, ub, cnt, seed = map(int, sys.argv[1:6]); mx = float(sys.argv[6])
rd = lambda f: [r for r in csv.DictReader(open(os.path.join(ledger.HERE, f))) if (int(r["m"]), int(r["n"]), int(r["ub"])) == (m, n, ub)]
U = {(int(r["uses_m"]), int(r["uses_n"])): int(r["uses_ub"]) for r in rd("deps.csv")}
rows = rd("cubes.csv")
blocks = any("blocks=1" in r["encode_args"] for f in ("bounds.csv", "certified.csv") if os.path.exists(os.path.join(ledger.HERE, f))
             for r in csv.DictReader(open(os.path.join(ledger.HERE, f))) if (int(r["m"]), int(r["n"]), int(r.get("ub") or r["ex"])) == (m, n, ub))
pool = [r for r in rows if r["cube"] != "cover" and float(r["seconds"]) <= mx]
if not pool: sys.exit("no such runs in cubes.csv")
random.seed(seed)
pick = random.sample(pool, min(cnt, len(pool))) + [r for r in rows if r["cube"] == "cover"]
tmp = tempfile.mkdtemp(dir=os.environ.get("G10_TMP")); bases = {}; bad = 0
for r in sorted(pick, key=lambda r: r["profile"]):
    if r["profile"] not in bases:
        bases.clear()
        prof = {int(a): int(b) for a, b in (t.split("^") for t in r["profile"].split())}
        bases[r["profile"]] = cube2.Base(0, prof, enc2.build(m, n, ub + 1, lambda a, b: U[a, b], profile=prof, blocks=blocks), tmp)
    B = bases[r["profile"]]; p = tmp + "/x.cnf"
    node = lambda q: () if q["cube"] == "whole" else tuple(map(int, q["cube"].split()))
    if r["cube"] == "cover": cl = [[-x for x in B.lits(node(q))] for q in rows if q["profile"] == r["profile"] and q["cube"] != "cover"]
    else: cl = [[x] for x in B.lits(node(r))]
    B.cnf(p, cl)
    c = sha_file(p) == r["cnf_sha"]; st, ps, nb, sec = prove(p, 3000)
    ok = c and st == "s VERIFIED UNSAT" and ps == r["proof_sha"]
    bad += not ok
    print(r["profile"], "|", r["cube"], "|", "cnf", c, st, "proof hash", ps == r["proof_sha"], "%.1fs" % sec, flush=True)
print("recheck", m, n, ub, "runs", len(pick), "bad", bad); sys.exit(bad > 0)
