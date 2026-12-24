"""Finite part of the three-axis lemma: templates T_a on coordinates {0,1,2,3}\\{a}, a in {0,1,2}.
For a pair a<b: P_ab(T_a) = projection onto coords {0..3}\\{a,b} of {t in T_a: t_b in {0,1}}.
Check: overlap sizes |P_ab(T_a) cap P_ba(T_b)| over all template pairs, and no triple with all three overlaps >= 10."""
import itertools, sys, collections, c9lib as L
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
T72 = L.templates3()
def proj(T, a, b):
    coords = [c for c in range(4) if c != a]          # T's coordinates in increasing order
    keep = [c for c in range(4) if c not in (a, b)]
    return frozenset(tuple(t[coords.index(k)] for k in keep) for t in T if t[coords.index(b)] in (0, 1))
sizes = collections.Counter(); big = {}
for a, b in ((0, 1), (0, 2), (1, 2)):
    PA = [proj(T, a, b) for T in T72]; PB = [proj(T, b, a) for T in T72]
    assert all(len(x) == 18 for x in PA + PB)
    big[a, b] = set()
    for i in range(72):
        for j in range(72):
            s = len(PA[i] & PB[j]); sizes[s] += 1
            if s >= 10: big[a, b].add((i, j))
print('overlap sizes', dict(sorted(sizes.items())))
assert set(sizes) == {0, 3, 4, 6, 9, 18} and sum(sizes.values()) == 3 * 72 * 72
bad = [(i, j, k) for (i, j) in big[0, 1] for k in range(72) if (i, k) in big[0, 2] and (j, k) in big[1, 2]]
print('triples with all three overlaps >= 10:', len(bad)); assert not bad
