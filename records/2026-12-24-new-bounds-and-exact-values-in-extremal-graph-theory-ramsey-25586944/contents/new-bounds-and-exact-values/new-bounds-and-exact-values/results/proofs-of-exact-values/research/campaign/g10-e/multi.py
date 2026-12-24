#!/usr/bin/env python3
"""Certify ex(m,n) <= UB with thread g10-c's collinearity encoder (g10c/, copied unchanged from
claude/exact-g10-c commit 6148486; proofs in g10c/MULTI.md).

multi.py m n UB [--tl=600] [--workers=4] [--file=bounds.csv] [--dry]
Needs every column of an (UB+1)-edge graph to have degree >= 2: UB+1 - U(m,n-1) >= 2 with U from
ledger.py.  Runs every case of encode_multi.all_cases; each must be 's VERIFIED UNSAT'.
Runs go to multi_runs.csv, and are reused from there by CNF sha256."""
import concurrent.futures as cf
import csv
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
import threading
import time

import ledger
from cert import FIELDS, HERE, append, prove, sha_file

sys.path.insert(0, os.path.join(HERE, "g10c"))
import encode_multi as em  # noqa: E402

OK = "s VERIFIED UNSAT"
BUILD = threading.Lock()
RUNS = os.path.join(HERE, "multi_runs.csv")
RF = "family,m,n,ub,bigs,w0,t0,thru,cnf_sha,proof_sha,proof_bytes,verdict,seconds".split(",")


def main():
    m, n, ub = map(int, sys.argv[1:4])
    o = dict((a[2:].split("=", 1) + ["1"])[:2] for a in sys.argv[4:])
    L = ledger.Ledger(exclude={(min(m, n), max(m, n))})
    E = ub + 1
    colmin = E - L.U(m, n - 1)
    if colmin < 2 and "dry" not in o:
        sys.exit("column degree >= 2 is not proved: ex(%d,%d) <= %d" % (m, n - 1, L.U(m, n - 1)))
    t0 = time.time()
    tmp = tempfile.mkdtemp(dir=os.environ.get("G10_TMP"))
    done = {}
    if os.path.exists(RUNS):
        done = {r["cnf_sha"]: r for r in csv.DictReader(open(RUNS)) if r["verdict"] == OK}
    allc = list(em.all_cases(m, n, E))
    if not allc:
        sys.exit('no case left: nothing to check, nothing recorded')
    print("cell", m, n, ub, "colmin", colmin, "cases", len(allc), flush=True)

    def work(c):
        bigs, w0, tt, thru = c
        p = "%s/%s.cnf" % (tmp, "_".join(map(str, bigs + ("w", w0, tt) + thru)))
        # built in a child process, one at a time, so that no encoder object stays in memory
        with BUILD:
            subprocess.run([sys.executable, os.path.join(HERE, "g10c", "encode_multi.py"), str(m), str(n), str(E),
                            ",".join(map(str, bigs)) or "0", p, "--w0=%d" % w0, "--t0=%d" % tt]
                           + (["--thru=" + ",".join(map(str, thru))] if thru else []),
                           check=True, stdout=subprocess.DEVNULL)
        cs = sha_file(p)
        row = ["girth10", m, n, ub, " ".join(map(str, bigs)) or "0", w0, tt, " ".join(map(str, thru)), cs]
        if cs in done:
            r = done[cs]
            row += [r["proof_sha"], int(r["proof_bytes"]), OK, r["seconds"]]
        else:
            st, ps, nb, sec = prove(p, int(o.get("tl", 600)), heap=2000)
            row += [ps if st == OK else "", nb, st, "%.1f" % sec]
            if st == OK:
                append(RUNS, RF, [row])
            if st != OK or sec > 20:
                print("%6.0f" % (time.time() - t0), row[4:8], st, nb, "%.1fs" % sec, ps if st == "SAT" else "", flush=True)
        os.remove(p)
        return row

    with cf.ThreadPoolExecutor(int(o.get("workers", 4))) as ex:
        rows = list(ex.map(work, allc))
    shutil.rmtree(tmp)
    bad = [r for r in rows if r[11] != OK]
    tot = sum(float(r[12]) for r in rows)
    print("RESULT", m, n, ub, "ALL VERIFIED" if not bad else "NOT certified: %d open" % len(bad),
          "cases", len(rows), "cpu %.0fs wall %.0fs" % (tot, time.time() - t0), flush=True)
    if not bad and "dry" not in o:
        h = lambda k: hashlib.sha256("".join(r[k] + "\n" for r in rows).encode()).hexdigest()
        a, b = min(m, n - 1), max(m, n - 1)
        append(os.path.join(HERE, "deps.csv"), "family,m,n,ub,uses_m,uses_n,uses_ub,source".split(","),
               [["girth10", m, n, ub, a, b, L.why[a, b][0], L.why[a, b][1]]])
        append(os.path.join(HERE, o.get("file", "bounds.csv")), FIELDS,
               [["girth10", m, n, ub, h(8), h(9), sum(int(r[10]) for r in rows), OK, "%.1f" % tot,
                 "g10c/encode_multi E=%d cases=%d" % (E, len(rows))]])


if __name__ == "__main__":
    main()
