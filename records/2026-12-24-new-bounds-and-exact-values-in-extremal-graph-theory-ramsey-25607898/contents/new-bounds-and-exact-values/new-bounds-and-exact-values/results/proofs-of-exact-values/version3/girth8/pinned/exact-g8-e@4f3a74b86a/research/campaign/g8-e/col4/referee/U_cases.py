#!/usr/bin/env python3
"""Referee U: compare confU.meets / confU.cases with an independent case enumeration (U_enum.py patterns), up to isomorphism.
usage: U_cases.py y M mark smin"""
import itertools, sys, time, pickle, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/..')
import numpy as np
y, M, mark, smin = map(int, sys.argv[1:5]); lo = 2 if mark else 3; hi = 5; cap = M - 20
sys.argv = sys.argv[:1] + [str(y), str(M), str(mark), str(smin)]
PERMS = np.array(list(itertools.permutations(range(y))), dtype=np.int64); NP = len(PERMS)
TAB = np.zeros((NP, 1 << y), dtype=np.int64)
for l in range(y): TAB |= (((np.arange(1 << y) >> l) & 1)[None, :]) << PERMS[:, l][:, None]
def canon(P):
    if not P: return (), np.arange(NP)
    im = np.sort(TAB[:, list(P)], axis=1); o = np.lexsort(im[:, ::-1].T); best = im[o[0]]
    return tuple(int(x) for x in best), np.nonzero(np.all(im == best, axis=1))[0]
pc = lambda m: bin(m).count('1')
mine = pickle.load(open('/tmp/claude-0/s/346483691501/scratchpad/refU/pat_%d_%d_%d.pkl' % (y, M, mark), 'rb')); mineset = set(mine)
def ckey(P, r, lab, other):
    """canonical form of a case: P masks, root r, lab = list of (member mask, degree), other = degrees of the other root points"""
    cP, idx = canon(P); best = None
    for k in idx:
        key = (int(PERMS[k][r]), tuple(sorted((int(TAB[k][m]), d) for m, d in lab)), tuple(sorted(other)))
        if best is None or key < best: best = key
    return (cP,) + best
def expected(P, r):
    """all valid degree labellings of root r of pattern P (masks), canonicalised"""
    at = [s for s in P if s >> r & 1]; k = len(at); fan = sum(pc(s) - 1 for s in at); out = set()
    for a in itertools.product(*[range(max(lo, pc(s)), hi + 1) for s in at]):
        for b in itertools.combinations_with_replacement(range(lo, hi + 1), 4 - k):
            ds = a + b; two = ds.count(2); sc = fan + sum(2 * (d - 3) for d in ds)
            if two > 1 or sc + two > cap: continue
            if smin and sc < smin: continue
            out.add(ckey(P, r, list(zip(at, a)), b))
    return out
import confU
t0 = time.time()
mk = lambda S: tuple(sorted(sum(1 << l for l in s) for s in S))
theirs = confU.meets(y, hi, cap if mark else cap - 1); print(len(theirs), 'confU patterns', round(time.time() - t0), flush=True)
tc = [canon(mk(S))[0] for S in theirs]
print('distinct classes among confU patterns', len(set(tc)), 'mine', len(mineset), 'equal sets', set(tc) == mineset, flush=True)
C = confU.cases(M, y, mark=bool(mark), smin=smin); print(len(C), 'confU cases', round(time.time() - t0), flush=True)
from collections import defaultdict
got = defaultdict(list); roots = defaultdict(set)
for S, r, rd in C:
    P = mk(S); at = [sum(1 << l for l in s) for s in S if r in s]; k = len(at)
    key = ckey(P, r, list(zip(at, rd[:k])), rd[k:]); got[key[0]].append(key); roots[key[0]].add((P, r))
dup = sum(len(v) - len(set(v)) for v in got.values()); print('duplicate cases (isomorphic) in confU list:', dup, flush=True)
miss = extra = 0; nexp = 0
for cP in mine:
    if smin: exp = set().union(*[expected(cP, r) for r in range(y)])
    else:
        rs = roots[cP]
        if len(rs) == 0:
            exp = set().union(*[expected(cP, r) for r in range(y)])
            if exp: print('PATTERN WITHOUT CASES in confU but with valid labellings', cP, len(exp)); miss += len(exp)
            continue
        P, r = next(iter(rs)); exp = expected(P, r)
    nexp += len(exp); g = set(got[cP])
    if exp - g: miss += len(exp - g); print('MISSING', cP, sorted(exp - g)[:5], flush=True)
    if g - exp: extra += len(g - exp)
print('expected cases', nexp, 'missing', miss, 'extra in confU', extra, 'confU total', len(C), round(time.time() - t0), flush=True)
