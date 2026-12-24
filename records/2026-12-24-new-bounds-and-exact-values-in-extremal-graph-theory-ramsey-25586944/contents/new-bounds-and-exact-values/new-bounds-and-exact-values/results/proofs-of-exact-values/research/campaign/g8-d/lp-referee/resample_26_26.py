#!/usr/bin/env python3
"""g10-c's (26,26) at 88 edges (g8-m26-29).   resample_26_26.py DIR SCRATCH [K=60] [SEED=2626]
1. the case list of shapes.py equals the ledger;  2. every CNF is built again and its sha256 compared;  3. K cases, drawn from all with a fixed seed, are solved again (cadical, proof streamed into cake_lpr)
and CNF hash, proof hash and size are compared."""
import csv, hashlib, os, random, sys
d, tmp = map(os.path.abspath, sys.argv[1:3]); K = int(sys.argv[3]) if len(sys.argv) > 3 else 60; seed = int(sys.argv[4]) if len(sys.argv) > 4 else 2626
sys.path.insert(0, d); from run_root import name, cases, run, OK; from encode_root import build, write
job = (26, 26, 88, 0, 0); L = {name(c): c for c in cases(*job)}; R = {(r["shape"], r["sizes"]): r for r in csv.DictReader(open(d + "/cases_26_26_88.csv")) if r["verdict"] == OK and not r["counts"]}
print("cases", len(L), "ledger", len(R), "same set", set(L) == set(R), flush=True); n = 0
for k, c in L.items():
    f = tmp + "/h.cnf"; write(26, 26, build(*job, *c)[0], f); n += hashlib.sha256(open(f, "rb").read()).hexdigest() == R[k]["cnf_sha"]
print("CNF hashes equal", n, "of", len(L), flush=True); good = 0; P = random.Random(seed).sample(sorted(L), K)
for k in P:
    r = run((job, L[k], (), 7200, tmp)); q = R[k]; ok = [r[3] == q["cnf_sha"], r[4] == q["proof_sha"], str(r[5]) == q["proof_bytes"], r[6]]; good += ok == [True, True, True, OK]; print(*k, *ok, r[7], flush=True)
print("seed", seed, "sample", K, "reproduced", good)
