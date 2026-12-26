#!/usr/bin/env python3
"""Split one degree-sequence pair (D,R) by the isomorphism type of the ball around a root vertex.
Usage: ball.py count m n D R                      number of ball types for every root class and depth 2, 3
       ball.py cnf m n D R ROOT IDX out.cnf       ROOT like r2d3 (a row of degree 2, depth 3) or c4d2; IDX = position in types()

Soundness.  Let G have girth >= 8 and degree sequences (D,R), and let v be ANY vertex of the root class (non-empty by choice).
The vertices at distance <= L <= 3 from v form a tree: two different paths of length <= 3 from v to one vertex, or an edge inside a
level (impossible, bipartite), would give a cycle of length <= 6.  Label each vertex of the tree with its degree.  A vertex of
degree d at distance < L has d-1 children (the root has d), all on the other side.  types() lists all such labelled trees up to
isomorphism (children sorted), except those that use some degree class more often than it has members.  So G's ball is on the list.
Vertices of one class are interchangeable, so G can be relabelled to give the ball's vertices the first unused index of their
class in a fixed traversal order.  Every vertex at distance < L then has its complete neighbourhood known: units() fixes that whole
line of the matrix.  The remaining freedom permutes, within classes, the rows outside the ball and the columns outside the ball.
These permutations leave all fixed entries true (a fixed line has 0 at every vertex outside the ball).  Taking the image
with lexicographically largest row-major string gives: consecutive unused rows of one class are lex non-increasing, and so are
consecutive unused columns of one class (swap argument of encode_type.py)."""
import itertools, sys
from collections import Counter
from encode_type import parse

class TooMany(Exception): pass

def types(D, R, root, cap=10**9):
    side, rest = root[0], root[1:]; deg, L = map(int, rest.split('d')); assert L in (2, 3)
    cls = {'r': Counter(R), 'c': Counter(D)}; opp = {'r': 'c', 'c': 'r'}; assert cls[side][deg] > 0
    def fits(cnt): return all(v <= cls[s][d] for (s, d), v in cnt.items())
    memo = {}
    def sub(s, d, depth, isroot):       # subtrees rooted at a vertex of side s, degree d with `depth` levels below it: [(tree, usage)]
        k = (s, d, depth, isroot)
        if k in memo: return memo[k]
        if depth == 0: memo[k] = [((d, ()), Counter({(s, d): 1}))]; return memo[k]
        ch = [x for e in sorted(cls[opp[s]], reverse=True) if e > 0 for x in sub(opp[s], e, depth - 1, False)]
        need = d if isroot else d - 1; out = []
        def rec(i, left, acc, cnt):
            if left == 0:
                out.append(((d, tuple(acc)), cnt))
                if len(out) > cap: raise TooMany
                return
            for z in range(i, len(ch)):
                c = cnt + ch[z][1]
                if fits(c): rec(z, left - 1, acc + [ch[z][0]], c)
        c0 = Counter({(s, d): 1})
        if fits(c0): rec(0, need, [], c0)
        memo[k] = out; return out
    return [t for t, _ in sub(side, deg, L, True)], side, L

def units(m, n, D, R, tree, side, L):
    nxt = {('r', d): R.index(d) for d in set(R)}; nxt.update({('c', d): D.index(d) for d in set(D)})
    used = {'r': set(), 'c': set()}; N = {}; opp = {'r': 'c', 'c': 'r'}
    def take(s, d): v = nxt[s, d]; nxt[s, d] += 1; assert (R if s == 'r' else D)[v] == d; used[s].add(v); return v
    level = [(side, take(side, tree[0]), tree, None)]
    for depth in range(L):
        new = []
        for s, v, t, par in level:
            nb = [] if par is None else [par]
            for c in t[1]: w = take(opp[s], c[0]); nb.append(w); new.append((opp[s], w, c, v))
            assert len(nb) == t[0]; N[s, v] = set(nb)
        level = new
    u = {}
    for (s, v), nb in N.items():
        for w in range(n if s == 'r' else m):
            i, j = (v, w) if s == 'r' else (w, v); val = w in nb
            assert u.setdefault((i, j), val) == val
    return [(i * n + j + 1) * (1 if x else -1) for (i, j), x in sorted(u.items())], used['r'], used['c']

def choose(D, R):
    """heuristic root (any choice is sound): fewest types at depth 3 if at most 300, else the depth-2 root with most types up to 400, else fewest"""
    c3, c2 = [], []
    for s, A in (('r', R), ('c', D)):
        for d in sorted(set(A)):
            for L, acc, cap in ((3, c3, 300), (2, c2, 5000)):
                try: acc.append((len(types(D, R, '%s%dd%d' % (s, d, L), cap)[0]), '%s%dd%d' % (s, d, L)))
                except TooMany: pass
    if c3: return min(c3)
    ok = [x for x in c2 if x[0] <= 400]
    return max(ok) if ok else min(c2)

if __name__ == '__main__':
    m, n = int(sys.argv[2]), int(sys.argv[3]); D, R = parse(sys.argv[4]), parse(sys.argv[5])
    if sys.argv[1] == 'count':
        for s, A in (('r', R), ('c', D)):
            for d in sorted(set(A)):
                for L in (2, 3): print('%s%dd%d' % (s, d, L), len(types(D, R, '%s%dd%d' % (s, d, L))[0]), flush=True)
    else:
        from encode_loc import build
        T, side, L = types(D, R, sys.argv[6]); t = T[int(sys.argv[7])]
        nv, cl = build(m, n, D, 0, R, True, units(m, n, D, R, t, side, L))
        with open(sys.argv[8], 'w') as f:
            f.write('c girth8 ball m=%d n=%d D=%s R=%s root=%s idx=%s tree=%s\np cnf %d %d\n' % (m, n, sys.argv[4], sys.argv[5], sys.argv[6], sys.argv[7], str(t).replace(' ', ''), nv, len(cl)))
            for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
