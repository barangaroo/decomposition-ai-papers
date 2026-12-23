#!/usr/bin/env python3
"""Regenerate the CNF of every row of ../certified_upper.csv and aux_certified.csv with
encode.py (arguments from degree_bounds.csv, none if absent) and compare its sha256 with
the recorded cnf_sha.  Also checks that every derived bound cites a verified cell with
smaller m+n whose ex matches the cited value.
Derived bounds (ex(a;b)<=u{mindeg-deletion:ex(c;d)<=v}) are checked by recomputing u from
the verified value v of the neighbour (c,d) of (a,b) (see run.derived).
Usage: python3 check_cnf_hashes.py [workdir] [--cells=m,n;m,n;...]"""
import csv
import hashlib
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)


def main():
    opts = [a for a in sys.argv[1:] if a.startswith("--")]
    pos = [a for a in sys.argv[1:] if not a.startswith("--")]
    work = pos[0] if pos else tempfile.mkdtemp()
    only = None
    for o in opts:
        if o.startswith("--cells="):
            only = {tuple(map(int, c.split(","))) for c in o[8:].split(";")}
    args = {}
    srcs = {}
    p = os.path.join(HERE, "degree_bounds.csv")
    if os.path.exists(p):
        for r in csv.DictReader(open(p)):
            k = (int(r["m"]), int(r["n"]), int(r["E"]))
            args[k] = r["encode_args"].split()
            srcs[k] = r["derived_from"].split()
    rows = []
    for path in (os.path.join(PKG, "certified_upper.csv"), os.path.join(HERE, "aux_certified.csv")):
        if os.path.exists(path):
            rows += list(csv.DictReader(open(path)))
    verified = {(int(r["m"]), int(r["n"])): int(r["ex"]) for r in rows
                if r["cake_lpr_verdict"].strip() == "s VERIFIED UNSAT"}
    bad = 0
    for r in rows:
        m, n, ex = int(r["m"]), int(r["n"]), int(r["ex"])
        if only is not None and (m, n) not in only:
            continue
        k = (m, n, ex + 1)
        cnf = os.path.join(work, "chk.cnf")
        subprocess.run([sys.executable, os.path.join(HERE, "encode.py"), str(m), str(n),
                        str(ex + 1), cnf] + args.get(k, []), check=True, stdout=subprocess.DEVNULL)
        h = hashlib.sha256(open(cnf, "rb").read()).hexdigest()
        os.remove(cnf)
        ok = h == r["cnf_sha"] and r["cake_lpr_verdict"].strip() == "s VERIFIED UNSAT"
        for s in srcs.get(k, []):
            mm = re.match(r"(\w+):ex\((\d+);(\d+)\)<=(\d+)$", s)
            if mm:
                a, b, u = int(mm.group(2)), int(mm.group(3)), int(mm.group(4))
                ok &= verified.get((a, b)) == u and a + b < m + n
                continue
            mm = re.match(r"(\w+):ex\((\d+);(\d+)\)<=(\d+)"
                          r"\{mindeg-deletion:ex\((\d+);(\d+)\)<=(\d+)\}$", s)
            a, b, u, c, d, v = map(int, mm.groups()[1:])
            # (c,d) must be (a,b) minus one vertex on side s; recompute the bound
            nbs = {tuple(sorted((a, b - 1))): b, tuple(sorted((a - 1, b))): a}
            sz = nbs.get((c, d))
            e = v
            while sz and (e + 1) - (e + 1) // sz <= v:
                e += 1
            ok &= (sz is not None and verified.get((c, d)) == v
                   and e == u and c + d < a + b < m + n)
        bad += not ok
        print("%d,%d,%d %s %s" % (m, n, ex, " ".join(args.get(k, [])) or "-", "OK" if ok else "FAIL"))
    print("%d rows, %d failures" % (len(rows), bad))


if __name__ == "__main__":
    main()
