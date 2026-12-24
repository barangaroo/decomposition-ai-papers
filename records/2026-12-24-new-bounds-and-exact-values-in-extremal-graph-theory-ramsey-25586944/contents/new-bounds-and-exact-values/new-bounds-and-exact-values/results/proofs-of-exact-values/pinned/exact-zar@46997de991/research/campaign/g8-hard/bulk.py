#!/usr/bin/env python3
"""Refute, in parallel, the given root types of given pairs with a long limit; verified rows go to ad_m_n_e.csv, for adaptive.py to use.
Usage: bulk.py m n e timeout jobs FILE     FILE lines: pair side(row|col) D type"""
import os, sys, tempfile, json
from multiprocessing import Pool
import bounds
from run_rooted import pairs, run
from adaptive import append
m, n, e, T, J = map(int, sys.argv[1:6]); rq = bounds.table(m, n, e); rt = [list(x) for x in zip(*rq)]; P = pairs(m, n, e)
def job(l):
    line, side, D, *t = l.split(); line = int(line); R, C = P[line]
    ty = tuple((int(x.split(':')[0]), tuple(map(int, x.split(':')[1].split('.')))) for x in t)
    return (line, side, int(D)) + ((R, C, ty, rq) if side == 'row' else (C, R, ty, rt))
if __name__ == '__main__':
    L = [l.strip() for l in open(sys.argv[6]) if l.strip()]
    with tempfile.TemporaryDirectory(dir=os.environ.get('SCR')) as tmp, Pool(J) as p:
        for r in p.imap_unordered(run, [(job(l), tmp, T, os.environ.get('OPT', 'b')) for l in L], chunksize=1):
            if r[7] == 's VERIFIED UNSAT': append('%s/ad_%d_%d_%d.csv' % (bounds.HERE, m, n, e), ','.join(map(str, r)))
            else: append(os.environ['SCR'] + '/../hard_%d_%d_%d.txt' % (m, n, e), json.dumps(['%d %s %d %s' % (r[0], r[1][0], r[2], r[3]), T]))
            print(r[0], r[1], r[2], r[3], r[7], r[8], r[6], flush=True)
