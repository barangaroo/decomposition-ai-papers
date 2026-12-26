#!/usr/bin/env python3
"""Referee U: independent enumeration of meeting patterns and cases, compared with confU up to isomorphism.
Canonical form = min over ALL y! renamings (numpy brute force), nothing taken from confU.
usage: U_enum.py y M mark smin"""
import itertools, sys, time, pickle
import numpy as np
y, M, mark, smin = map(int, sys.argv[1:5]); lo = 2 if mark else 3; hi = 5
fancap = M - 19 if mark else M - 20
PERMS = np.array(list(itertools.permutations(range(y))), dtype=np.int64)       # PERMS[k][l] = image of line l
NP = len(PERMS)
TAB = np.zeros((NP, 1 << y), dtype=np.int64)                                    # TAB[k][mask] = image mask
for l in range(y):
    TAB |= (((np.arange(1 << y) >> l) & 1)[None, :]) << PERMS[:, l][:, None]
def canon(P):
    """P: tuple of masks.  returns (canonical sorted tuple, array of perm indices attaining it)"""
    if not P: return (), np.arange(NP)
    im = np.sort(TAB[:, list(P)], axis=1)
    keys = im[:, ::-1].T                                                        # lexsort uses last key as primary
    o = np.lexsort(keys); best = im[o[0]]
    eq = np.all(im == best, axis=1)
    return tuple(int(x) for x in best), np.nonzero(eq)[0]
pc = lambda m: bin(m).count('1')
def valid(P):
    for a, b in itertools.combinations(P, 2):
        if pc(a & b) > 1: return False
    for l in range(y):
        on = [s for s in P if s >> l & 1]
        if len(on) > 4: return False
        if sum(pc(s) - 1 for s in on) > fancap: return False
    pair = lambda a, b: any((s >> a & 1) and (s >> b & 1) for s in P)
    for a, b, c in itertools.combinations(range(y), 3):
        if pair(a, b) and pair(b, c) and pair(a, c):
            t = (1 << a) | (1 << b) | (1 << c)
            if not any(s & t == t for s in P): return False
    return True
subs = [m for m in range(1 << y) if 2 <= pc(m) <= hi]
t0 = time.time(); lev = {()}; allp = []
while lev:
    allp += sorted(lev); nx = set(); seenraw = set()
    for P in lev:
        for s in subs:
            if s in P: continue
            Q = tuple(sorted(P + (s,)))
            if Q in seenraw: continue
            seenraw.add(Q)
            if valid(Q): nx.add(canon(Q)[0])
    print('level', len(allp), len(nx), round(time.time() - t0), flush=True); lev = nx
print(len(allp), 'patterns', flush=True)
pickle.dump(allp, open('/tmp/claude-0/s/346483691501/scratchpad/refU/pat_%d_%d_%d.pkl' % (y, M, mark), 'wb'))
