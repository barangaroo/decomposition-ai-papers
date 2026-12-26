"""Does the 112-vertex graph published for R(C4,K_{1,102}) = 113 (Waddle, GitHub zach7036/ramsey-c4-stars-102-103: ER_11 with the
polarity x.y = 0 minus the 21 points below, as listed there) give a graph on 111 vertices with minimum degree 10 by deleting one vertex,
or one on 110 by deleting two?  If yes, R(C4,K_{1,101}) >= 112 would follow from it at once.  Standard library only.   usage: python3 prior_graphs_check.py"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import itertools
q = 11
P = [(1, a, b) for a in range(q) for b in range(q)] + [(0, 1, b) for b in range(q)] + [(0, 0, 1)]
D = {(1,1,1),(1,1,10),(1,2,0),(1,2,2),(1,2,3),(1,2,8),(1,2,9),(1,3,7),(1,4,3),(1,5,0),(1,5,4),(1,5,5),(1,5,6),(1,7,5),(1,7,6),(1,8,9),(1,9,4),(1,9,7),(1,10,1),(0,1,1),(0,1,10)}
V = [p for p in P if p not in D]; N = [{j for j, r in enumerate(V) if r != p and sum(x * y for x, y in zip(p, r)) % q == 0} for p in V]
deg = [len(a) for a in N]
assert len(V) == 112 and min(deg) == 10 and max(len(N[i] & N[j]) for i in range(len(V)) for j in range(i)) <= 1
one = [v for v in range(len(V)) if all(deg[u] >= 11 for u in N[v])]
two = [(v, w) for v, w in itertools.combinations(range(len(V)), 2) if all(deg[u] - (u in N[v]) - (u in N[w]) >= 10 for u in set(range(len(V))) - {v, w})]
print('published graph: %d vertices, %d edges, minimum degree %d, C4-free' % (len(V), sum(deg) // 2, min(deg)))
print('single vertices whose deletion keeps minimum degree 10: %d; pairs: %d' % (len(one), len(two)))
assert not one and not two
print('RESULT: PASS (the 111-vertex witness does not come from this graph by deleting vertices)')
