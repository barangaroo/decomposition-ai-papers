#!/usr/bin/env python3
"""Smallest sets of refutations still missing for given target cells.  Bookkeeping only, not a proof.
missing.py EXTDIR m,n ...   EXTDIR/*.json: proved cells of g10-theory (fields m,n,ex).  Bounds with proved inputs: the shared
ledgers, EXTDIR, and one-step deletions, closed.  A cell whose table value is not reached that way is OPEN.  An open cell can be closed by deletion from
one neighbour at its table value (when that suffices), or by a refutation that needs all of the plan's 'assumes' cells."""
import glob, json, sys, os
from functools import lru_cache
import plan as PL
key = PL.key; ext = {(r['m'], r['n']): r['ex'] for r in (json.load(open(f)) for f in glob.glob(sys.argv[1] + '/*.json')) if r.get('complete')}
P = dict(PL.PROVED); P.update({k: min(v, P.get(k, 999)) for k, v in ext.items()}); V = {}
for s in range(2, 72):
    for a in range(max(1, s - 40), s // 2 + 1):
        b = s - a
        V[a, b] = b if a == 1 else b + 1 if a == 2 else min(PL.step(V[key(a, b - 1)], b) if b > a or True else 999, PL.step(V[a - 1, b], a), P.get((a, b), 999))
        assert V[a, b] >= PL.U[a, b], (a, b)
done = lambda c: V[c] <= PL.U[c]


@lru_cache(None)
def sets(c):
    """minimal sets of cells that must still be refuted to reach the table value of c"""
    if done(c): return (frozenset(),)
    m, n = c; e = PL.U[c]; out = set()
    for d, k in ((key(m, n - 1), n), (key(m - 1, n), m)):
        if PL.step(PL.U[d], k) <= e: out |= set(sets(d))
    if not out:
        acc = {frozenset([c])}
        for d in min(PL.plan(m, n), key=PL.cost)['assumes']:
            acc = {x | y for x in acc for y in sets(d)}; acc = {x for x in acc if not any(y < x for y in acc)}
        out = acc
    out = {x for x in out if not any(y < x for y in out)}
    return tuple(sorted(out, key=lambda x: (len(x), sorted(x)))[:40])


if __name__ == '__main__':
    for t in sys.argv[2:]:
        c = tuple(map(int, t.split(','))); S = sets(c); k = min(map(len, S)); B = [sorted(x, key=lambda c: (sum(c), c)) for x in S if len(x) == k]
        p = PL.plan(*c); r = 'refute' if min(len(q['profiles']) for q in p) else 'deletion' if PL.by_deletion(*c, PL.U[c] + 1) else 'count'
        print(c, PL.U[c], 'last step:', r, '| missing', k, B[:3], '(+%d alternatives)' % (len(B) - 3) if len(B) > 3 else '')
