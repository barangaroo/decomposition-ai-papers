#!/usr/bin/env python3
"""Referee U: canonical keys of all confU cases (pickled), and, for patterns without cases, a check that confU's own root has no valid labelling.
usage: U_keys.py y M mark smin"""
import sys, os, pickle, itertools, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/..'); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
y, M, mark, smin = map(int, sys.argv[1:5]); lo = 2 if mark else 3; hi = 5; cap = M - 20
import U_canon, confU
U_canon.setup(y); t0 = time.time()
pc = lambda m: bin(m).count('1'); mk = lambda S: tuple(sorted(sum(1 << l for l in s) for s in S))
C = confU.cases(M, y, mark=bool(mark), smin=smin); keys = set()
for S, r, rd in C:
    at = [sum(1 << l for l in s) for s in S if r in s]; k = len(at); keys.add(U_canon.ckey(mk(S), r, list(zip(at, rd[:k])), rd[k:]))
print(len(C), 'cases', len(keys), 'keys', round(time.time() - t0), flush=True)
pickle.dump(keys, open('/tmp/claude-0/s/346483691501/scratchpad/refU/keys_%d_%d_%d.pkl' % (y, M, mark), 'wb'))
have = {k[0] for k in keys}; bad = 0; n0 = 0
for S in confU.meets(y, hi, cap if mark else cap - 1):
    P = mk(S); cP = U_canon.canon(P)[0]
    if cP in have: continue
    n0 += 1; fan = lambda l: sum(len(s) - 1 for s in S if l in s)
    roots = [max(range(y), key=lambda l: (fan(l), -l))] if not smin else range(y)
    for r in roots:                                   # my own feasibility test of the root line
        at = [s for s in S if r in s]; k = len(at); f = fan(r)
        for a in itertools.product(*[range(max(lo, len(s)), hi + 1) for s in at]):
            for b in itertools.combinations_with_replacement(range(lo, hi + 1), 4 - k):
                ds = a + b; two = ds.count(2); sc = f + sum(2 * (d - 3) for d in ds)
                if two <= 1 and sc + two <= cap and (not smin or sc >= smin): bad += 1; print('FEASIBLE BUT NO CASE', S, r, ds, flush=True)
print('patterns without cases', n0, 'of which with a feasible labelling of confU root:', bad, round(time.time() - t0), flush=True)
