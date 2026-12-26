#!/usr/bin/env python3
"""All arrangements of the y size-4 lines of a pair (row degrees R, columns 3^x 4^y, all degrees >= 3).  See PROOF4.md.
Arrangement = (D, S): S = sorted ((lines), degree) for the points on >= 2 size-4 lines; D[l] = sorted degrees of all four points of line l."""
import itertools, sys
from collections import Counter
def meets(y, dmax):
    """sets of meeting points on lines 0..y-1, up to renaming: two share at most one line; three lines that meet pairwise share a point; at most 4 points on a line"""
    subs = [s for r in range(2, min(y, dmax) + 1) for s in itertools.combinations(range(y), r)]; perms = list(itertools.permutations(range(y)))
    def good(S):
        E = {e: t for t in S for e in itertools.combinations(t, 2)}
        return all(not (a in E and b in E and c in E) or len({E[a], E[b], E[c]}) == 1 for i, j, k in itertools.combinations(range(y), 3) for a, b, c in [((i, j), (i, k), (j, k))])
    canon = lambda S: min(tuple(sorted(tuple(sorted(q[l] for l in s)) for s in S)) for q in perms); level = {()}; out = []
    while level:
        out += sorted(level); nxt = set(); raw = set()
        for S in level:
            for s in subs:
                if any(len(set(s) & set(t)) > 1 for t in S): continue
                T = tuple(sorted(S + (s,)))
                if T in raw or any(sum(l in t for t in T) > 4 for l in range(y)): continue
                raw.add(T)
                if good(T): nxt.add(canon(T))                                 # a triangle stays when members are added
        level = nxt
    return out
def fan(S, l): return sum(len(s) - 1 for s in S if l in s)
def score(c, l): return sum(2 * (d - 3) for d in c[0][l]) + sum(len(s) - 1 for s, d in c[1] if l in s)
def configs(R, y):
    cR = Counter(R); degs = sorted(cR); M = len(R); cap = (M - 4) - 16; res = []           # ball: 4 + sum 2(d-1)+f = 20 + score <= M
    for S in meets(y, max(R)):
        f = [fan(S, l) for l in range(y)]; auts = [q for q in itertools.permutations(range(y)) if tuple(sorted(tuple(sorted(q[l] for l in s)) for s in S)) == S]; seen = set()
        for E in itertools.product(degs, repeat=len(S)):
            if any(len(s) > d for s, d in zip(S, E)): continue
            opt = []
            for l in range(y):
                on = [d for s, d in zip(S, E) if l in s]
                opt.append([o for o in itertools.combinations_with_replacement(degs, 4 - len(on)) if f[l] + sum(2 * (d - 3) for d in list(o) + on) <= cap])
            def go(l, cur, left):
                if l == y:
                    c = min((tuple(x for _, x in sorted((q[i], tuple(sorted(cur[i] + tuple(d for s, d in zip(S, E) if i in s)))) for i in range(y))), tuple(sorted((tuple(sorted(q[i] for i in s)), d) for s, d in zip(S, E)))) for q in auts)
                    if c not in seen: seen.add(c); res.append(c)
                    return
                for o in opt[l]:
                    if tw[l] is not None and o < cur[tw[l]]: continue
                    n = left - Counter(o)
                    if all(Counter(o)[d] <= left[d] for d in o): go(l + 1, cur + [o], n)
            SE = sorted(zip(S, E)); tw = [max([i for i in range(l) if sorted((tuple(sorted({i: l, l: i}.get(x, x) for x in s)), d) for s, d in SE) == SE], default=None) for l in range(y)]   # twins: only sorted degrees
            left = cR - Counter(E)
            if all(Counter(E)[d] <= cR[d] for d in E): go(0, [], left)
    return res
if __name__ == '__main__':
    from run4 import degs
    for a in sys.argv[1:]:
        r, y = a.split('@'); C = configs(degs(r), int(y)); print(a, len(C), Counter(max(score(c, l) for l in range(int(y))) for c in C)); 
