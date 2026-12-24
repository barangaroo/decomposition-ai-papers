#!/usr/bin/env python3
"""Repeat every SAT step of an LP+SAT ledger (zar's method).   resat.py DIR m n e [--jobs 2]
DIR holds ad_m_n_e.csv, pairs_m_n_e.txt and the code (rooted.py, bounds.py, run_rooted.py).  For each row: rebuild the CNF, cadical --lrat, proof streamed into cake_lpr; compare CNF hash,
proof hash, size.  Bounds: as the environment says (G8BOUNDS), so give the same input list as for audit.py."""
import argparse, csv, hashlib, os, subprocess, sys, tempfile, time
from concurrent.futures import ProcessPoolExecutor
B = os.path.dirname(os.path.abspath(__file__)) + "/../../../f42-work/bin/"
def go(j):
    d, m, n, e, r = j; sys.path.insert(0, d); import bounds; from run_rooted import pairs, dimacs; from rooted import build
    R, C = pairs(m, n, e)[int(r["pair"])]; rq = bounds.table(m, n, e); D = int(r["D"]); o = r.get("opt") or ""; ty = tuple((int(x.split(":")[0]), tuple(map(int, x.split(":")[1].split(".")))) for x in r["type"].split())
    a = (R, C, D, ty, rq) if r["side"] == "row" else (C, R, D, ty, [list(x) for x in zip(*rq)]); txt = dimacs(*build(*a, cyc="c" in o, blk="b" in o)).encode(); t0 = time.time()
    with tempfile.TemporaryDirectory() as t:
        open(t + "/c", "wb").write(txt); os.mkfifo(t + "/1"); os.mkfifo(t + "/2")
        ck = subprocess.Popen([B + "cake_lpr", "--CML_HEAP_SIZE=1500", "--CML_STACK_SIZE=300", t + "/c", t + "/2"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        s = subprocess.Popen([B + "cadical", "-q", "--lrat", "--binary=false", t + "/c", t + "/1"], stdout=subprocess.DEVNULL); h = hashlib.sha256(); nb = 0
        with open(t + "/1", "rb") as x, open(t + "/2", "wb") as y:
            while b := x.read(1 << 20): h.update(b); nb += len(b); y.write(b)
        s.wait(); v = (ck.communicate()[0].strip().splitlines() or [""])[-1]
    return r["pair"], r["side"], D, r["type"], hashlib.sha256(txt).hexdigest() == r["cnf_sha"], h.hexdigest() == r["proof_sha"], nb == int(r["proof_bytes"]), v if s.returncode == 20 else "solver_rc=%d" % s.returncode, round(time.time() - t0, 1)
if __name__ == "__main__":
    p = argparse.ArgumentParser(); p.add_argument("d"); [p.add_argument(x, type=int) for x in "mne"]; p.add_argument("--jobs", type=int, default=2); a = p.parse_args(); d = os.path.abspath(a.d)
    J = [(d, a.m, a.n, a.e, r) for r in csv.DictReader(open("%s/ad_%d_%d_%d.csv" % (d, a.m, a.n, a.e))) if r["verdict"] == "s VERIFIED UNSAT"]; bad = 0
    with ProcessPoolExecutor(a.jobs) as ex:
        for r in ex.map(go, J): ok = r[4] and r[5] and r[6] and r[7] == "s VERIFIED UNSAT"; bad += not ok; print(*r, flush=True)
    print("(%d,%d)@%d: %d SAT steps repeated, %d not reproduced" % (a.m, a.n, a.e, len(J), bad)); sys.exit(bad)
