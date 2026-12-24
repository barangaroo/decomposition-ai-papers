#!/usr/bin/env python3
"""Certify every case of every surviving profile of the three cells.
Usage: certify.py WORKDIR [m,n ...]     writes certified.csv next to this file
(or certified_partial.csv if cells are given).
For each case: write the CNF, run cadical --lrat, check the proof with cake_lpr, hash both.
A case counts only if cake_lpr prints exactly "s VERIFIED UNSAT"."""
import csv
import hashlib
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

import encode_col as ec
from profiles import profiles

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "../../f42-work/bin")
CELLS = {(19, 28): 62, (20, 28): 64, (20, 30): 67}


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def jobs():
    for (m, n), ex in CELLS.items():
        for sizes, *_ in profiles(m, n, ex + 1):
            bigs = [s for s in sizes for _ in range(sizes[s]) if s > 3]
            assert len(bigs) <= 1, "profile with two big columns: not covered by the encoder"
            big = bigs[0] if bigs else 0
            for w0, t0 in ec.cases(m, n, ex + 1, big):
                yield m, n, ex, big, w0, t0


def run(work, job):
    m, n, ex, big, w0, t0 = job
    args = "%d %d %d %d --w0=%d --t0=%d" % (m, n, ex + 1, big, w0, t0)
    base = os.path.join(work, "_".join(map(str, job)))
    cnf, prf = base + ".cnf", base + ".lrat"
    enc, _ = ec.build(m, n, ex + 1, big, w0, t0)
    ec.write_dimacs(enc, cnf)
    t = time.time()
    s = subprocess.run([BIN + "/cadical", "-q", "--unsat", "--lrat", "--binary=false", cnf, prf],
                       capture_output=True, text=True)
    secs = time.time() - t
    env = dict(os.environ, CML_HEAP_SIZE="2500", CML_STACK_SIZE="500")
    c = subprocess.run([BIN + "/cake_lpr", cnf, prf], capture_output=True, text=True, env=env)
    lines = c.stdout.strip().split("\n")
    ok = s.returncode == 20 and c.returncode == 0 and lines == ["s VERIFIED UNSAT"]
    row = [m, n, ex, args, sha(cnf), sha(prf), os.path.getsize(prf),
           "s VERIFIED UNSAT" if ok else "FAILED rc=%d/%d %s" % (s.returncode, c.returncode, lines),
           "%.1f" % secs]
    os.remove(cnf)
    os.remove(prf)
    print(row, flush=True)
    return row


def main():
    work = sys.argv[1]
    only = {tuple(map(int, a.split(","))) for a in sys.argv[2:]}
    todo = [j for j in jobs() if not only or j[:2] in only]
    with ThreadPoolExecutor(3) as pool:
        rows = list(pool.map(lambda j: run(work, j), todo))
    with open(os.path.join(HERE, "certified_partial.csv" if only else "certified.csv"), "w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow("family,m,n,ex,cnf_sha,proof_sha,proof_bytes,verdict,seconds,encode_args".split(","))
        for m, n, ex, args, cs, ps, size, verdict, secs in rows:
            w.writerow(["girth10", m, n, ex, cs, ps, size, verdict, secs, args])
    for cell in CELLS:
        r = [x for x in rows if tuple(x[:2]) == cell]
        print(cell, "cases", len(r), "all verified:", bool(r) and all(x[7] == "s VERIFIED UNSAT" for x in r))


if __name__ == "__main__":
    main()
