#!/usr/bin/env python3
"""Rebuild the case tree of (m,n,e) and check that the VERIFIED leaves cover it; regenerate every CNF sha256. Usage: check_cover.py m n e [--nohash]"""
import sys, hashlib, os
from multiprocessing import Pool
from run_cell import *


def h(a): return hashlib.sha256(cnf_text(*a).encode()).hexdigest()


if __name__ == "__main__":
    m, n, e = map(int, sys.argv[1:4]); cell = Cell(m, n, e)
    rows = [l.rstrip("\n").split("\t") for l in open(H + "leaves/%d_%d_%d.tsv" % (m, n, e))]
    leaf = {tuple(r[:4]): r for r in rows if r[7] == "VERIFIED"}; assert len(leaf) == len(rows)
    inner = set()
    for w in leaf:
        c = pc(w[3])
        for i in range(len(c)): inner.add(w[:3] + (fc(c[:i]),))
    used, miss, inn, pruned = [], [], 0, 0
    stack = [(D, r, t, ()) for D, r, t in cell.all()]; roots = len(stack)
    while stack:
        j = stack.pop(); k = (fD(j[0]), str(j[1]), ft(j[2]), fc(j[3]))
        if k in leaf: used.append((k, j)); continue
        ch = children(cell, j)
        if ch is None or (ch and k not in inner): miss.append(k); continue
        inn += 1; pruned += not ch; stack += ch
    print("root types", roots, "leaves used", len(used), "of", len(leaf), "inner nodes", inn, "without children (lemmas F,G)", pruned, "uncovered", len(miss), miss[:3])
    bad = 0
    if "--nohash" not in sys.argv:
        with Pool(4) as p:
            hs = p.map(h, [(m, j[0], j[1], j[2], cell.low(j[0]), j[3], cell.pair_cuts(j[0])) for _, j in used], chunksize=4)
        bad = sum(a != leaf[k][4] for a, (k, _) in zip(hs, used)); print("CNF hashes regenerated", len(hs), "bad", bad)
    print("ledger sha256", hashlib.sha256(open(H + "leaves/%d_%d_%d.tsv" % (m, n, e), "rb").read()).hexdigest())
    print("COVER OK" if not miss and not bad else "NOT COVERED")
