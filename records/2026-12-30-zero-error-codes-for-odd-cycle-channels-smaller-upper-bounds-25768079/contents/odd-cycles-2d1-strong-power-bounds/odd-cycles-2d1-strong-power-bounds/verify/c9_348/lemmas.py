"""Shared data for the bridge lemma: points, adjacency, templates, T0 = {x1 + 2x2 + 4x3 = 0} and the other 71 templates."""
import itertools, sys, c9lib as L
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
P3 = L.pts(3); idx = {p: i + 1 for i, p in enumerate(P3)}
T72 = L.templates3()
EDGES = [(p, q) for i, p in enumerate(P3) for q in P3[i + 1:] if L.adj(p, q)]
NB = {p: [q for q in P3 if L.adj(p, q)] for p in P3}
T0 = frozenset(p for p in P3 if (p[0] + 2 * p[1] + 4 * p[2]) % 9 == 0)
assert T0 in T72
OTHERS = [T for T in T72 if T != T0]
