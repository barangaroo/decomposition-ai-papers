#!/usr/bin/env python3
"""Like run_cell.py, for cells handled with Lemma W: refute every full cube of wcases.walk. Workers take (type, multiset) jobs, enumerate and solve.
Ledger leaves/<m>_<n>_<e>.tsv, same columns. Resumable. Usage: run_w.py m n e [--last 1800] [--jobs 4]"""
import argparse, os, sys, time
from collections import Counter
from multiprocessing import Pool
from cases import Cell
from lpcut import Counting
from wcases import multisets, full
from run_cell import solve, fD, ft, fc, H, TMP

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    for v in "mne": ap.add_argument(v, type=int)
    ap.add_argument("--last", type=float, default=1800); ap.add_argument("--jobs", type=int, default=4)
    a = ap.parse_args(); os.makedirs(TMP, exist_ok=True); cell = Cell(a.m, a.n, a.e); path = H + "leaves/%d_%d_%d.tsv" % (a.m, a.n, a.e)
    done = {tuple(l.split("\t")[:4]) for l in open(path)} if os.path.exists(path) else set()

    def enum(a):
        D, t = a; r = cell.root(D); K = Counting(cell, D)
        return D, t, [q for R in multisets(cell, K, D) for q in full(cell, K, D, r, t, R)], len(K.pool)

    def work(j): return solve(cell.m, cell.low(j[0]), cell.pair_cuts(j[0]), j, a.last)
    t0 = time.time(); n = 0; bad = 0
    with Pool(a.jobs) as p, open(path, "a") as out:
        J = [(D, t) for D in cell.block_seqs() for t in cell.types(D, cell.root(D))]; todo = []
        for D, t, L, k in p.imap_unordered(enum, J):
            print("type", fD(D), ft(t), "cubes", len(L), "pool", k, "%.0fs" % (time.time() - t0), flush=True)
            todo += [(D, cell.root(D), t, q) for q in L if (fD(D), str(cell.root(D)), ft(t), fc(q)) not in done]
        print("to solve", len(todo), flush=True)
        for j, row in p.imap_unordered(work, todo):
            if row[7] == "VERIFIED": out.write("\t".join(row) + "\n"); out.flush(); n += 1
            else: bad += 1; print("NOT CERTIFIED", row, flush=True)
    print("new leaves", n, "bad", bad, "old", len(done), "wall %.0f" % (time.time() - t0))
