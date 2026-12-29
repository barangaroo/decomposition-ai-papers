"""Exhaustive enumeration (2026-12-24) of the possible outlier sets of a rigid window of C_9^3, for T = T0.
V: independent, outside T0, |V| <= 6, f(V) = |N(V) cap T0| - |V| <= 3   (N = open neighbourhood).
Overlap graph on outside points: p ~ p' iff N(p), N(p') meet inside T0. f is additive over overlap components.
Rooted enumeration: the 81 translations t with t.(1,2,4) = 0 mod 9 fix T0 and act on the 648 outside points with 8 orbits
(one per residue r = x+2y+4z); every overlap-connected set is a translate of one containing an orbit representative.
Prefix bound: |N(C')| <= 9 for every prefix C' (N is monotone, final |N| <= |V| + 3 <= 9)."""
import sys, itertools, collections, json, c9lib as L
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
P3 = L.pts(3)
w = (1, 2, 4)
r_of = lambda p: (p[0] + 2 * p[1] + 4 * p[2]) % 9
T0 = frozenset(p for p in P3 if r_of(p) == 0)
OUT = [p for p in P3 if p not in T0]
tid = {q: i for i, q in enumerate(sorted(T0))}
NBM = {p: sum(1 << tid[q] for q in P3 if q in T0 and L.adj(p, q)) for p in OUT}
byT = collections.defaultdict(list)
for p in OUT:
    for q in T0:
        if NBM[p] >> tid[q] & 1: byT[q].append(p)
KER = [t for t in itertools.product(range(9), repeat=3) if (t[0] + 2 * t[1] + 4 * t[2]) % 9 == 0]
assert len(KER) == 81
ROOTS = [min(p for p in OUT if r_of(p) == r) for r in range(1, 9)]
pc = lambda m: bin(m).count('1')
def enum_rooted():
    found = {}
    for root in ROOTS:
        seen = {frozenset([root])}; frontier = [frozenset([root])]
        while frontier:
            nxt = []
            for C in frontier:
                N = 0
                for p in C: N |= NBM[p]
                f = pc(N) - len(C)
                if f <= 3: found[C] = f
                if len(C) == 6: continue
                cand = set()
                for q in T0:
                    if N >> tid[q] & 1: cand.update(byT[q])
                for p in cand - C:
                    if any(L.adj(p, v) for v in C): continue
                    N2 = N | NBM[p]
                    if pc(N2) > 9: continue
                    D = C | {p}
                    if D in seen: continue
                    seen.add(D); nxt.append(D)
            frontier = nxt
    return found
def translates(V):
    return {frozenset(tuple((p[a] + t[a]) % 9 for a in range(3)) for p in V) for t in KER}
if __name__ == '__main__':
    F = enum_rooted()
    print('rooted overlap-connected sets with f <= 3:', len(F), 'min f =', min(F.values()))
    print('by (size, f):', dict(sorted(collections.Counter((len(C), f) for C, f in F.items()).items())))
    assert min(F.values()) >= 2      # so any V with >= 2 overlap components has f >= 4: every outlier set is connected
    FULL = set()
    for C in F: FULL |= translates(C)
    print('all outlier sets (nonempty, all translates):', len(FULL))
    T72 = L.templates3()
    P27 = [T for T in T72 if T != T0 and len(T & T0) == 27]
    assert len(P27) == 3
    # Lemma 4 (a)
    worst = collections.Counter()
    for V in FULL:
        for T2 in P27:
            k = len(V & T2)
            worst[(k, len(V))] += 1
            assert k <= 1, ('Lemma 4(a) fails', sorted(V))
            assert not (k == 1 and len(V) > 4), ('Lemma 4(a) second part fails', sorted(V))
    print('Lemma 4 (a) holds; (|V cap T2|, |V|) occurrences:', dict(sorted(worst.items())))
    sharp41 = any(len(V & T2) == 1 and len(V) == 4 for V in FULL for T2 in P27)
    # Lemma 4 (b)
    best = 0
    for V in FULL:
        for d in range(3):
            cnt = collections.Counter(p[d] for p in V)
            top2 = sum(sorted(cnt.values(), reverse=True)[:2])
            best = max(best, len(V) + top2)
    print('Lemma 4 (b): max over V, axis, two slices of |V| + |V in the two slices| =', best); assert best <= 10
    print('sharpness: Lemma 4 (a) witness with |V|=4, |V cap T2|=1 exists:', sharp41)
    json.dump({'rooted_sets': len(F), 'all_sets': len(FULL), 'lemma42_max': best}, open('logs/outliers_summary.json', 'w'))
