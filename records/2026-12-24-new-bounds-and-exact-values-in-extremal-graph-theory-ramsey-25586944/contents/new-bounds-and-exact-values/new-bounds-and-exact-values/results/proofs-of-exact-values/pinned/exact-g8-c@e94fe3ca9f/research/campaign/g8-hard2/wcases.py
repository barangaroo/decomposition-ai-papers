#!/usr/bin/env python3
"""Case list with Lemma W: for each root type and each degree multiset R, all full degree cubes that survive Lemmas F, G, M, N, R and W.
walk(cell) yields full cubes; every branch dropped by Lemma W is backed by an integer certificate from the pool of its Counting object.
Usage: wcases.py m n e [seconds per type]"""
import sys, time
from collections import Counter
from cases import Cell, seqs
from encode_block import layout
from lpcut import Counting


def multisets(cell, K, D):
    return [R for R in seqs(cell.m, cell.e, K.lo, K.dm) if cell.multi(D, R) and K.refuted(Counter(R), {}) is None]


def full(cell, K, D, r, t, R):
    """full cubes of type t whose complete degree multiset is R"""
    g, _, z = layout(cell.m, D, r, t); dk = [len(q) + 1 for q in t]
    blocks = [(i, b) for i, q in enumerate(g) for b in q]
    base = Counter({(r,) + tuple(sorted(dk, reverse=True)): 1}); C0 = Counter(R); C0.subtract(dk)
    if min(C0.values()) < 0: return

    def rec(pre, bi, known, C):
        if K.refuted(Counter(R), known) is not None: return
        if bi == len(blocks):
            q = pre + tuple(sorted(C.elements(), reverse=True))
            if len(q) > len(pre):
                if q[len(pre)] > cell.zmax(D) or not any(True for _ in cell.cubes(D, r, t, q, len(q))): return
            yield q
            return
        i, b = blocks[bi]
        for q in cell.cubes(D, r, t, pre, len(pre) + len(b)):
            new = q[len(pre):]; C2 = Counter(C); C2.subtract(new)
            if min(C2.values()) < 0: continue
            ds = tuple(sorted(new, reverse=True))
            P = (3, dk[i]) + ds if len(b) == 2 else (len(b) + 1,) + tuple(sorted(ds + (dk[i],), reverse=True))
            yield from rec(q, bi + 1, known + Counter({P: 1}), C2)
    yield from rec((), 0, base, C0)


def walk(cell):
    for D in cell.block_seqs():
        r = cell.root(D); L = list(cell.types(D, r))
        if not L: continue
        K = Counting(cell, D); Rs = multisets(cell, K, D)
        for t in L:
            for R in Rs:
                for q in full(cell, K, D, r, t, R): yield D, r, t, q


if __name__ == "__main__":
    from multiprocessing import Pool
    m, n, e = map(int, sys.argv[1:4]); lim = float(sys.argv[4]) if len(sys.argv) > 4 else 1e9
    c = Cell(m, n, e); J = [(D, t) for D in c.block_seqs() for t in c.types(D, c.root(D))]; KK = {}

    def f(j):
        D, t = j; t0 = time.time(); r = c.root(D)
        if D not in KK: K = Counting(c, D); KK[D] = (K, multisets(c, K, D))
        K, Rs = KK[D]; N = Counter()
        for R in Rs:
            for q in full(c, K, D, r, t, R):
                N[" ".join("%d^%d" % x for x in sorted(Counter(R).items(), reverse=True))] += 1
                if time.time() - t0 > lim: return j, N, True, len(K.pool)
        return j, N, False, len(K.pool)
    tot = 0
    with Pool(4) as p:
        for j, N, cut, pl in p.imap(f, J):
            tot += sum(N.values()); print(dict(Counter(j[0])), "|".join(",".join(map(str, x)) for x in j[1]), sum(N.values()), dict(N), "CUT" if cut else "", "pool", pl, flush=True)
    print("total", tot)
