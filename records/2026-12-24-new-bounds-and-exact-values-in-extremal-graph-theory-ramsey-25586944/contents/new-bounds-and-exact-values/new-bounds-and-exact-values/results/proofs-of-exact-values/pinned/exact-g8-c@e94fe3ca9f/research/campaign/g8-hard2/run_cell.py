#!/usr/bin/env python3
"""Refute all cases of cases.py for (m,n,e). A case that does not finish within --cap seconds is split on the exact degrees of the
points of the next level-2 block, keeping only the vectors allowed by Lemma F (Cell.cubes). Every leaf: CaDiCaL LRAT proof, checked by cake_lpr, hashed.
Ledger: leaves/<m>_<n>_<e>.tsv with D, root, types, cube, cnf_sha, proof_sha, proof_bytes, verdict, seconds. Resumable.
Usage: run_cell.py m n e [--cap 20] [--jobs 4]"""
import argparse, hashlib, os, subprocess, sys, time
from concurrent.futures import ProcessPoolExecutor, wait, FIRST_COMPLETED
from collections import Counter
from cases import Cell
from encode_block import cnf_text, layout, symmetric
H = os.path.dirname(os.path.abspath(__file__)) + "/"
BIN = H + "../../f42-work/bin/"
TMP = os.environ.get("G8H_TMP", "/tmp/g8hard2")


def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""): h.update(b)
    return h.hexdigest()


def fD(D): return ",".join("%dx%d" % (s, k) for s, k in sorted(Counter(D).items(), reverse=True))
def ft(t): return "|".join(",".join(map(str, p)) for p in t)
def fc(c): return ",".join(map(str, c)) or "."
def pD(s): return tuple(int(a) for w in s.split(",") for a, k in [w.split("x")] for _ in range(int(k)))
def pt(s): return tuple(tuple(map(int, p.split(","))) if p else () for p in s.split("|"))
def pc(s): return () if s == "." else tuple(map(int, s.split(",")))


def solve(m, low, cuts, job, cap):
    D, r, t, cube = job
    t0 = time.time(); b = TMP + "/%d" % os.getpid(); cnf, prf = b + ".cnf", b + ".lrat"
    txt = cnf_text(m, D, r, t, low, cube, cuts)
    with open(cnf, "w") as f: f.write(txt)
    ps, pb = "-", 0
    try:
        rc = subprocess.run([BIN + "cadical", "-q", "--unsat", "--lrat", "--binary=false", cnf, prf], stdout=subprocess.DEVNULL, timeout=cap).returncode
        v = "SAT" if rc == 10 else "RC%d" % rc
        if rc == 20:
            c = subprocess.run([BIN + "cake_lpr", "--CML_HEAP_SIZE=2000", "--CML_STACK_SIZE=300", cnf, prf], capture_output=True, text=True)
            v = "VERIFIED" if c.returncode == 0 and c.stdout.strip().splitlines()[-1:] == ["s VERIFIED UNSAT"] else "CHECKFAIL"
            ps, pb = sha(prf), os.path.getsize(prf)
    except subprocess.TimeoutExpired: v = "TIMEOUT"
    for f in (cnf, prf):
        if os.path.exists(f): os.remove(f)
    return job, [fD(D), str(r), ft(t), fc(cube), hashlib.sha256(txt.encode()).hexdigest(), ps, str(pb), v, "%.1f" % (time.time() - t0)]


def children(cell, job):
    """split on the degrees of the points of the next level-2 block (Lemma F prunes); None if all level-2 degrees are fixed"""
    D, r, t, cube = job
    g, free, z = layout(cell.m, D, r, t)
    if len(cube) >= cell.m - r:
        if len(cube) == cell.m - r and symmetric(cell.m, D, r, t, cube) and free.count(2) == 1: return [(D, r, t, c) for c in cell.pcubes(D, r, t, cube)]
        return None
    ends = [b[-1] + 1 - r for q in g for b in q if b]
    nxt = [e for e in ends if e > len(cube)]
    if not nxt: return None if len(cube) > z - r or z == cell.m else [(D, r, t, c) for c in cell.zcubes(D, r, t, cube)]
    L = list(cell.cubes(D, r, t, cube, nxt[0]))
    if len(L) == 1 and len(nxt) > 1: return children(cell, (D, r, t, L[0]))    # a single child: split it at once
    return [(D, r, t, c) for c in L]


def main():
    ap = argparse.ArgumentParser()
    for v in "mne": ap.add_argument(v, type=int)
    ap.add_argument("--cap", type=float, default=20); ap.add_argument("--last", type=float, default=900, help="cap for cases with all degrees fixed"); ap.add_argument("--jobs", type=int, default=4)
    a = ap.parse_args(); os.makedirs(TMP, exist_ok=True); os.makedirs(H + "leaves", exist_ok=True)
    cell = Cell(a.m, a.n, a.e); path = H + "leaves/%d_%d_%d.tsv" % (a.m, a.n, a.e)
    done, split = set(), set()
    if os.path.exists(path):
        for l in open(path):
            w = l.rstrip("\n").split("\t")
            if w[7] == "VERIFIED":
                done.add(tuple(w[:4])); c = pc(w[3])
                for i in range(len(c)): split.add((w[0], w[1], w[2], fc(c[:i])))
    key = lambda j: (fD(j[0]), str(j[1]), ft(j[2]), fc(j[3]))
    todo = [(D, r, t, ()) for D, r, t in cell.all()]; nleaf = 0; t0 = time.time(); bad = []
    print("cases", len(todo), flush=True)
    with ProcessPoolExecutor(a.jobs) as ex, open(path, "a") as out:
        pend = set(); stack = todo[::-1]
        while stack or pend:
            while stack and len(pend) < a.jobs:
                j = stack.pop()
                if key(j) in done: nleaf += 1; continue
                if key(j) in split: stack += children(cell, j)[::-1]; continue
                pend.add(ex.submit(solve, a.m, cell.low(j[0]), cell.pair_cuts(j[0]), j, a.last if len(j[3]) >= a.m - j[1] else a.cap))
            if not pend: break
            fin, pend = wait(pend, return_when=FIRST_COMPLETED)
            for f in fin:
                j, row = f.result()
                if row[7] == "VERIFIED": nleaf += 1; out.write("\t".join(row) + "\n"); out.flush()
                elif row[7] == "TIMEOUT":
                    c = children(cell, j)
                    if c is None: bad.append(row); print("STUCK", row[:4], flush=True)
                    else: stack += c[::-1]; print("split", row[1:4], len(c), flush=True)
                else: bad.append(row); print("BAD", row, flush=True)
    print("leaves verified", nleaf, "bad", len(bad), "wall %.0f" % (time.time() - t0))


if __name__ == "__main__": main()
