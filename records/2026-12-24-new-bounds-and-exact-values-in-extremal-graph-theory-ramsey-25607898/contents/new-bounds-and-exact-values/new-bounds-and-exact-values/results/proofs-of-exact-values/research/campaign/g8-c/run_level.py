#!/usr/bin/env python3
"""Refute one level (m,n,k,R): every subcase CNF -> CaDiCaL (--unsat, LRAT text) -> cake_lpr.
Writes levels/<m>_<n>_<k>_<R>.tsv.gz : S t g cnf_sha proof_sha proof_bytes verdict seconds
and appends a summary line to levels.csv. Resumable (levels/*.part).
Usage: run_level.py m n k R [--jobs 4] [--timeout 1800]"""
import argparse, gzip, hashlib, os, subprocess, sys, time
from multiprocessing import Pool
from encode_root import subcases, cnf_text

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "../../f42-work/bin/")
TMP = os.environ.get("G8C_TMP", "/dev/shm")
S_ = lambda t: ",".join(map(str, t)) or "-"


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""): h.update(b)
    return h.hexdigest()


def one(job):
    (m, n, k, R, S, t, g), to = job
    t0 = time.time()
    b = os.path.join(TMP, "g8c_%d" % os.getpid()); cnf, prf = b + ".cnf", b + ".lrat"
    txt = cnf_text(m, n, k, R, S, t, g)
    with open(cnf, "w") as f: f.write(txt)
    try:
        rc = subprocess.run([BIN + "cadical", "-q", "--unsat", "--lrat", "--binary=false", cnf, prf],
                            stdout=subprocess.DEVNULL, timeout=to).returncode
        if rc == 20:
            r = subprocess.run([BIN + "cake_lpr", "--CML_HEAP_SIZE=600", "--CML_STACK_SIZE=200", cnf, prf],
                               capture_output=True, text=True)
            v = "VERIFIED" if r.returncode == 0 and r.stdout.strip().splitlines()[-1:] == ["s VERIFIED UNSAT"] else "CHECKFAIL"
            ps, pb = sha(prf), os.path.getsize(prf)
        else:
            v, ps, pb = ("SAT" if rc == 10 else "RC%d" % rc), "-", 0
    except subprocess.TimeoutExpired:
        v, ps, pb = "TIMEOUT", "-", 0
    for f in (cnf, prf):
        if os.path.exists(f): os.remove(f)
    return "\t".join(map(str, (S, S_(t), S_(g), hashlib.sha256(txt.encode()).hexdigest(), ps, pb, v,
                               round(time.time() - t0, 2))))


def main():
    ap = argparse.ArgumentParser()
    for v in "mnkR": ap.add_argument(v, type=int)
    ap.add_argument("--jobs", type=int, default=4); ap.add_argument("--timeout", type=int, default=1800)
    a = ap.parse_args()
    os.makedirs(HERE + "/levels", exist_ok=True)
    base = HERE + "/levels/%d_%d_%d_%d" % (a.m, a.n, a.k, a.R)
    todo = list(subcases(a.m, a.n, a.k, a.R))
    done = {}
    if os.path.exists(base + ".part"):
        for l in open(base + ".part"):
            w = l.rstrip("\n").split("\t")
            if len(w) == 8 and w[6] == "VERIFIED": done[tuple(w[:3])] = l.rstrip("\n")
    key = lambda c: (str(c[0]), S_(c[1]), S_(c[2]))
    jobs = [((a.m, a.n, a.k, a.R) + c, a.timeout) for c in todo if key(c) not in done]
    t0 = time.time()
    with open(base + ".part", "a") as f, Pool(a.jobs) as pool:
        for l in pool.imap_unordered(one, jobs, chunksize=4):
            f.write(l + "\n"); f.flush(); w = l.split("\t"); done[tuple(w[:3])] = l
    rows = [done[key(c)] for c in todo]
    txt = "\n".join(rows) + "\n"
    with gzip.GzipFile(base + ".tsv.gz", "wb", mtime=0) as f: f.write(txt.encode())
    os.remove(base + ".part")
    w = [r.split("\t") for r in rows]
    ok = sum(r[6] == "VERIFIED" for r in w)
    line = "%d,%d,%d,%d,%d,%d,%s,%d,%.0f,%.1f,%s" % (a.m, a.n, a.k, a.R, len(rows), ok,
        hashlib.sha256("".join("%s %s %s %s\n" % tuple(r[:4]) for r in w).encode()).hexdigest(),
        sum(int(r[5]) for r in w), sum(float(r[7]) for r in w), max([float(r[7]) for r in w] or [0]),
        "EMPTY(all VERIFIED UNSAT)" if ok == len(rows) else "NOT CERTIFIED")
    new = not os.path.exists(HERE + "/levels.csv")
    with open(HERE + "/levels.csv", "a") as f:
        if new: f.write("m,n,k,rowmin,subcases,verified,cnf_manifest_sha,proof_bytes,cpu_seconds,max_seconds,verdict\n")
        f.write(line + "\n")
    print(line, "wall %.0f" % (time.time() - t0), flush=True)


if __name__ == "__main__": main()
