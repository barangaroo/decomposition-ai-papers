#!/usr/bin/env python3
"""Second run of cases of g8-e's coarse split (runU.py).   coarse_second_run.py COL4 CASES.txt OUT.csv JOBS TIMEOUT CELL
COL4: folder g8-e/col4 (its confU, encU, run4 are used unchanged); CASES.txt: one case name per line; OUT.csv: runU.py's row format, resumable.  Environment: WORK, CAKE_HEAP as for run4.py."""
import csv, os, sys
from concurrent.futures import ProcessPoolExecutor, as_completed
col4, lst, out, jobs, to, cell = sys.argv[1:7]; out = os.path.abspath(out); todo = [l.rstrip("\n") for l in open(lst)]; sys.path.insert(0, os.path.abspath(col4)); sys.argv = ["runU.py", "none.csv", "0", to, cell]; import runU
def go(c): return runU.go(c)
if __name__ == "__main__":
    ALL = {runU.name(c): c for c in runU.confU.cases(runU.M, runU.Y, mark=bool(runU.MK), smin=runU.SM)}; assert set(todo) <= set(ALL) and len(set(todo)) == len(todo)
    if not os.path.exists(out): open(out, "w").write("cell,case,cnf_sha,proof_sha,proof_bytes,verdict,seconds\n")
    have = {r["case"] for r in csv.DictReader(open(out)) if r["verdict"] == "s VERIFIED UNSAT"}; T = [ALL[c] for c in todo if c not in have]; print(len(todo), "cases,", len(T), "to run", flush=True); n = 0
    with ProcessPoolExecutor(int(jobs)) as p:
        for f in as_completed([p.submit(go, c) for c in T]):
            a, r = f.result(); n += 1
            with open(out, "a") as o: csv.writer(o, lineterminator="\n").writerow([cell, a] + r)
            if r[3] != "s VERIFIED UNSAT" or n % 200 == 0: print(n, a, *r[2:], flush=True)
    print("ALL OVER", flush=True)
