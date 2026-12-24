#!/usr/bin/env python3
"""Planner, NOT a proof: assuming the published values in exact_table.csv as goals, process cells by m+n and print, for each
cell a<=b, the cheapest route to ex(a,b) <= goal: deletion only, or a run_types.py command (rows, columns, e, colmin,
rowmin, number of types) in the orientation with fewer types.  Cells without a table value get the deletion bound only.
Every bound printed must be certified in this order before it may be cited.  Usage: plan.py AMIN AMAX BMAX"""
import csv, os, sys
from functools import lru_cache
H = os.path.dirname(os.path.abspath(__file__)); lo, hi, bm = map(int, sys.argv[1:4])
T = {(int(r['m']), int(r['n'])): int(r['ex']) for r in csv.DictReader(open(H + '/../../results/bipartite-girth8-rect/exact_table.csv'))}
T[15, 21] = 53
@lru_cache(None)
def np(t, k, mx):   # partitions of t into <= k parts, each <= mx
    if t == 0: return 1
    if k == 0 or mx == 0: return 0
    return np(t, k, mx - 1) + (np(t - mx, k - 1, mx) if t >= mx else 0)
U = {}
def step(prev, size):   # max e with e - floor(e/size) <= prev
    e = prev
    while e + 1 - (e + 1) // size <= prev: e += 1
    return e
for s in range(2, hi + bm + 1):
    for a in range(1, s // 2 + 1):
        b = s - a
        if b > bm: continue
        if a <= 2: U[a, b] = b if a == 1 else b + 1; continue
        pb = U[a, b - 1] if b > a else U[b - 1, a]     # delete from the b-side
        pa = U[a - 1, b]                               # delete from the a-side
        d = min(step(pb, b), step(pa, a)); g = T.get((a, b), d); U[a, b] = min(d, g)
        if not lo <= a <= hi: continue
        if d <= g: print('(%d,%d)<=%d  deletion only%s' % (a, b, d, '' if (a, b) in T else '  [no table value]'))
        else:
            e = g + 1; cb, ca = max(0, e - pb), max(0, e - pa)
            o = min((np(e - cb * b, b, a - cb), 0, a, b, cb, ca), (np(e - ca * a, a, b - ca), 1, b, a, ca, cb))
            print('(%d,%d)<=%d  run_types.py %d %d %d %d --rowmin %d   # %d types' % (a, b, g, o[2], o[3], e, o[4], o[5], o[0]))
