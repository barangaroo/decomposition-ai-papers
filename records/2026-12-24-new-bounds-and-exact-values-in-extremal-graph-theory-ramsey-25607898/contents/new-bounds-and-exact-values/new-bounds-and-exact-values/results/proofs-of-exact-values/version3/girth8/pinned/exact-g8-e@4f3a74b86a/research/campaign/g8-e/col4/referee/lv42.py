"""Referee's own model: one variable per CANDIDATE LINE (not per join), own totalizers.  Shares no code with enc4.
Ball of a size-4 line with type ty = ((d,f),..); the remaining lines are 2-/3-/4-subsets of the non-root points (size-2 lines, triples (d,f,h))."""
import itertools
class CNF:
    def __init__(s): s.n = 0; s.c = []
    def new(s): s.n += 1; return s.n
    def tot(s, xs, cap):
        """o[k] <-> at least k+1 of xs, k < cap+1 (both directions; sums saturated at cap+1)"""
        if len(xs) <= 1: return list(xs)
        h = len(xs) // 2; A = s.tot(xs[:h], cap); B = s.tot(xs[h:], cap); m = min(len(A) + len(B), cap + 1); o = [s.new() for _ in range(m)]
        for i in range(len(A) + 1):
            for j in range(len(B) + 1):
                if i + j: s.c.append(([-A[i-1]] if i else []) + ([-B[j-1]] if j else []) + [o[min(i + j, m) - 1]])
                if i + j < m: s.c.append(([A[i]] if i < len(A) else []) + ([B[j]] if j < len(B) else []) + [-o[i + j]])
        return o
class Model:
    def __init__(s, M, ty, maxdeg, sb=False):
        s.M = M; C = s.C = CNF(); grp = {}; blk = {}; s.ball = [(0, 1, 2, 3)]; v = 4; s.rootlines = [[] for _ in ty]
        for g, (d, f, h) in enumerate(ty):
            for i in range(d - 1):
                k = 3 if i < f else 2 if i < d - 1 - h else 1; b = tuple(range(v, v + k)); v += k; s.ball.append((g,) + b); s.rootlines[g].append(b)
                for x in b: grp[x] = g; blk[x] = len(s.ball) - 1
        assert v <= M; pts = range(4, M); s.outer = list(range(v, M)); s.L = {}
        for r in (2, 3, 4):
            for l in itertools.combinations(pts, r):
                gs = [grp[x] for x in l if x in grp]
                if len(set(gs)) == len(gs): s.L[l] = C.new()
        thr = {}; two = {}; th3 = {}
        for l, x in s.L.items():
            for u in l: thr.setdefault(u, []).append(x)
            for e in itertools.combinations(l, 2): two.setdefault(e, []).append(x)
            for e in itertools.combinations(l, 3): th3.setdefault(e, []).append(x)
        s.J = {}
        for e in itertools.combinations(pts, 2):
            if e in two:                       # J <-> exactly one line through the pair
                j = s.J[e] = C.new(); o = C.tot(two[e], 1); C.c += [[-j, o[0]], [j, -o[0]]] + ([[-o[1]]] if len(o) > 1 else [])
        def J(a, b):                           # True / None / var
            if a in blk and b in blk and blk[a] == blk[b]: return True
            return s.J.get((min(a, b), max(a, b)))
        for t in itertools.combinations(pts, 3):  # three pairwise joined points lie on one line
            js = [J(a, b) for a, b in itertools.combinations(t, 2)]
            if None in js or js.count(True) == 3: continue
            C.c.append([-j for j in js if j is not True] + th3.get(t, []))
        s.deg = {}                             # s.deg[v][k] <-> deg v >= k   (k=1..)
        for u in pts:
            o = C.tot(thr[u], maxdeg); base = 1 if u in blk else 0; D = {}
            for k in range(base + 1, maxdeg + 2): D[k] = o[k - base - 1]
            s.deg[u] = D
            for k in D:
                if k <= 3: C.c.append([D[k]])
            C.c.append([-D[maxdeg + 1]])
        s.pts = list(pts); s.ns = C.tot([x for l, x in s.L.items() if len(l) == 2], 6); s.nl = C.tot([x for l, x in s.L.items() if len(l) == 4], M)
        s.cnt = {k: C.tot([s.deg[u][k] for u in pts], M) for k in range(4, maxdeg + 1)}
        if sb:                                 # sort by degree inside a further line, then equal-size lines of a root by their first point
            geq = lambda a, b: [C.c.append([s.deg[a][k], -s.deg[b][k]]) for k in range(4, maxdeg + 1)]
            for bs in s.rootlines:
                for b in bs:
                    for a, z in zip(b, b[1:]): geq(a, z)
                for a, z in zip(bs, bs[1:]):
                    if len(a) == len(z): geq(a[0], z[0])
            for a, z in zip(s.outer, s.outer[1:]): geq(a, z)
    def exact(s, o, b):
        return ([o[b - 1]] if b else []) + ([-o[b]] if b < len(o) else [])
    def lines(s, val): return s.ball + [l for l, x in s.L.items() if val[x - 1] > 0]
def girth8(M, L):
    """from the definition: no two lines share 2 points, no three lines pairwise meeting in distinct points"""
    S = [frozenset(l) for l in L]
    for a, b in itertools.combinations(S, 2):
        if len(a & b) > 1: return False
    for a, b in itertools.combinations(S, 2):
        i = a & b
        if i:
            for c in S:
                if c is not a and c is not b and not (i & c) and c & a and c & b: return False
    return True
