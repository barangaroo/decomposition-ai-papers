#!/usr/bin/env python3
"""Certify ex(m,n;{C4,C6,C8}) <= UB:  cert.py m n UB [--tl=SECONDS] [--file=bounds.csv] [--dry]

Encodes "exactly UB+1 edges" with enc2.build and the bounds of ledger.Ledger, solves with
CaDiCaL (--unsat --lrat --binary=false) and streams the LRAT proof through FIFOs (hashed on
the way) into cake_lpr.  Only 's VERIFIED UNSAT' appends a row to the ledger file."""
import csv
import fcntl
import hashlib
import os
import subprocess
import sys
import tempfile
import threading
import time

import enc2
import ledger

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "..", "..", "f42-work", "bin")
FIELDS = "family,m,n,ub,cnf_sha,proof_sha,proof_bytes,verdict,seconds,encode_args".split(",")


def sha_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 22), b""):
            h.update(b)
    return h.hexdigest()


def prove(cnf, tl, heap=2200, mode="--unsat", early=None):
    """Returns (status, proof_sha, proof_bytes, seconds); status is cake_lpr's last line,
    'SAT', 'TIMEOUT' or an error text.  early: optional function of the elapsed seconds; when it
    returns true the solver is stopped and the result is 'TIMEOUT'."""
    f1, f2 = cnf + ".p1", cnf + ".p2"
    for f in (f1, f2):
        os.mkfifo(f)
    ck = subprocess.Popen([BIN + "/cake_lpr", "--CML_HEAP_SIZE=%d" % heap, cnf, f2],
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    t0 = time.time()
    p = subprocess.Popen([BIN + "/cadical", "-q", mode, "-t", str(tl), "--lrat", "--binary=false",
                          cnf, f1], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    h, nb, perr = hashlib.sha256(), [0], []

    def pump():
        try:
            with open(f1, "rb") as s, open(f2, "wb") as d:
                for b in iter(lambda: s.read(1 << 20), b""):
                    h.update(b)
                    nb[0] += len(b)
                    d.write(b)
        except OSError as e:
            perr.append(repr(e))
            p.kill()  # the checker went away

    th = threading.Thread(target=pump, daemon=True)
    th.start()
    stopped = [False]

    def watch():
        while p.poll() is None:
            time.sleep(1)
            if early(time.time() - t0) and p.poll() is None:
                stopped[0] = True
                p.terminate()
                return

    if early:
        threading.Thread(target=watch, daemon=True).start()
    out = p.communicate()[0].decode(errors="replace")
    sec = time.time() - t0
    if p.returncode != 20:
        ck.kill()
        ck.wait()
        th.join(5)
        res = ("SAT" if p.returncode == 10 else "TIMEOUT" if p.returncode == 0 or stopped[0]
               else "solver rc=%s" % p.returncode, out if p.returncode == 10 else "", nb[0], sec)
    else:
        th.join()
        k = ck.communicate()[0].decode(errors="replace").strip().splitlines()
        res = ((k[-1] if k else "no checker output") + ("" if ck.returncode == 0 else " rc=%d" % ck.returncode)
               + (" proof stream cut: %s" % perr[0] if perr else ""),
               h.hexdigest(), nb[0], sec)
    for f in (f1, f2):
        os.remove(f)
    return res


def append(path, fields, rows):
    with open(path, "a+") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        f.seek(0, 2)
        w = csv.writer(f, lineterminator="\n")
        if f.tell() == 0:
            w.writerow(fields)
        w.writerows(rows)


def deps(m, n, ub, M, L, tag=""):
    return [["girth10", m, n, ub, a, b, L.why[a, b][0], L.why[a, b][1]] for a, b in sorted(M.used)]


def main():
    m, n, ub = map(int, sys.argv[1:4])
    o = dict((a[2:].split("=") + ["1"])[:2] for a in sys.argv[4:])
    L = ledger.Ledger(exclude={(min(m, n), max(m, n))})
    M = enc2.build(m, n, ub + 1, L.U)
    with tempfile.TemporaryDirectory(dir=os.environ.get("G10_TMP")) as d:
        cnf = d + "/f.cnf"
        enc2.write(M.enc, cnf)
        cs = sha_file(cnf)
        st, ps, nb, sec = prove(cnf, int(o.get("tl", 600)))
    print(m, n, ub, "rowmin", M.rlo, "colmin", M.clo, st, nb, "%.1fs" % sec, flush=True)
    if st == "SAT":
        print("MODEL", [v for v in map(int, ps.replace("v", " ").replace("s SATISFIABLE", " ").split())
                        if 0 < v <= m * n])
    if st == "s VERIFIED UNSAT" and "dry" not in o:
        append(os.path.join(HERE, "deps.csv"),
               "family,m,n,ub,uses_m,uses_n,uses_ub,source".split(","), deps(m, n, ub, M, L))
        append(os.path.join(HERE, o.get("file", "bounds.csv")), FIELDS,
               [["girth10", m, n, ub, cs, ps, nb, st, "%.1f" % sec, "enc2 E=%d root=w" % (ub + 1)]])


if __name__ == "__main__":
    main()
