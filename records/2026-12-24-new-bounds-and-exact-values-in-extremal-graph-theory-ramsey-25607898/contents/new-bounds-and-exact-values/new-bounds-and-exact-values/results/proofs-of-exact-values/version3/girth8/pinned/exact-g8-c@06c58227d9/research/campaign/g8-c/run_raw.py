#!/usr/bin/env python3
"""For the types whose CNF simplify() already reduced to the trivial contradiction "1 0 / -1 0", the recorded cake_lpr verdict says
nothing about the type. Re-prove each of them from the full CNF of build(), without simplify(): CaDiCaL LRAT proof + cake_lpr.
Writes raw/<level>.tsv.gz : S t g raw_cnf_sha proof_sha proof_bytes verdict.   Usage: run_raw.py [level ...]"""
import glob, gzip, hashlib, os, subprocess, sys
from multiprocessing import Pool
from encode_root import build
from run_level import BIN, TMP, sha
H = os.path.dirname(os.path.abspath(__file__)) + "/"
TRIV = hashlib.sha256(b"p cnf 1 2\n1 0\n-1 0\n").hexdigest()
P = lambda s: tuple(map(int, s.split(","))) if s != "-" else ()


def one(j):
    lv, r = j
    top, cl, _ = build(*lv, int(r[0]), P(r[1]), P(r[2]))
    b = TMP + "/g8craw_%d" % os.getpid(); cnf, prf = b + ".cnf", b + ".lrat"
    txt = "p cnf %d %d\n" % (top, len(cl)) + "".join(" ".join(map(str, c + [0])) + "\n" for c in cl)
    open(cnf, "w").write(txt)
    rc = subprocess.run([BIN + "cadical", "-q", "--unsat", "--lrat", "--binary=false", cnf, prf], stdout=subprocess.DEVNULL, timeout=1800).returncode
    v = "NOT CERTIFIED rc=%d" % rc; ps, pb = "-", 0
    if rc == 20:
        c = subprocess.run([BIN + "cake_lpr", "--CML_HEAP_SIZE=1000", "--CML_STACK_SIZE=300", cnf, prf], capture_output=True, text=True)
        if c.returncode == 0 and c.stdout.strip().splitlines()[-1:] == ["s VERIFIED UNSAT"]: v = "VERIFIED"
        ps, pb = sha(prf), os.path.getsize(prf)
    os.remove(cnf); os.remove(prf)
    return "\t".join(r[:3] + [hashlib.sha256(txt.encode()).hexdigest(), ps, str(pb), v])


if __name__ == "__main__":
    os.makedirs(H + "raw", exist_ok=True)
    with Pool(4) as pool:
        for L in sys.argv[1:] or sorted(os.path.basename(p)[:-7] for p in glob.glob(H + "levels/*.tsv.gz")):
            rows = [l.split("\t") for l in gzip.open(H + "levels/%s.tsv.gz" % L, "rt").read().splitlines()]
            todo = [(tuple(map(int, L.split("_"))), r) for r in rows if r[3] == TRIV]
            out = pool.map(one, todo, chunksize=4)
            with gzip.GzipFile(H + "raw/%s.tsv.gz" % L, "wb", mtime=0) as f: f.write(("\n".join(out) + "\n").encode())
            print(L, "trivial types", len(todo), "verified from the full CNF", sum(o.endswith("\tVERIFIED") for o in out), flush=True)
