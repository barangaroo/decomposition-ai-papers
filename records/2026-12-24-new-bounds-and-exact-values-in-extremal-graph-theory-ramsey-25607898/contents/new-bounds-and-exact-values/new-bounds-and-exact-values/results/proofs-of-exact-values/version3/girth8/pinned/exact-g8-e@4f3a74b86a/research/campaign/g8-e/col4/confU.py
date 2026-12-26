#!/usr/bin/env python3
"""Cases (S, r, rd) of encU.py, one per class under renaming of the size-4 lines."""
import itertools
from collections import defaultdict
fan = lambda S, l: sum(len(s) - 1 for s in S if l in s)
def classes(S, y):
    """ordered partition of the lines by an invariant colour (refined 5 times); a renaming that maps S to S' maps classes to classes"""
    col = [0] * y
    for _ in range(5):
        sig = [(col[l], tuple(sorted((len(s), tuple(sorted(col[x] for x in s))) for s in S if l in s))) for l in range(y)]; o = sorted(set(sig)); n = [o.index(x) for x in sig]
        if n == col: break
        col = n
    C = defaultdict(list)
    for l in range(y): C[col[l]].append(l)
    return [C[k] for k in sorted(C)]
def perms(S, y):
    """the renamings that number the classes in order; every isomorphism class of patterns has the same set of images under them"""
    cl = classes(S, y); pos = []; i = 0
    for c in cl: pos.append(range(i, i + len(c))); i += len(c)
    for ps in itertools.product(*[itertools.permutations(p) for p in pos]):
        q = [0] * y
        for c, p in zip(cl, ps):
            for l, t in zip(c, p): q[l] = t
        yield q
img = lambda S, q: tuple(sorted(tuple(sorted(q[l] for l in s)) for s in S))
def canon(S, y):
    used = sorted({l for s in S for l in s}); ix = {l: i for i, l in enumerate(used)}; T = [tuple(ix[l] for l in s) for s in S]     # lines that meet no other come last
    return min(img(T, q) for q in perms(T, len(used))) if T else ()
def meets(y, dmax, cap):
    """patterns up to renaming: at most 4 members on a line, two members share at most one line, no triangle, fan <= cap+1"""
    subs = [s for r in range(2, min(dmax, y) + 1) for s in itertools.combinations(range(y), r)]; lev = [()]; out = []
    while lev:
        out += sorted(lev); nx = set(); raw = set()
        for S in lev:
            nb = defaultdict(set)
            for t in S:
                for a in t: nb[a] |= set(t) - {a}
            for s in subs:
                if any(len(set(s) & set(t)) > 1 for t in S): continue
                T = tuple(sorted(S + (s,)))
                if T in raw: continue
                raw.add(T)
                if any(sum(l in t for t in T) > 4 or fan(T, l) > cap + 1 for l in s) or any(nb[a] & nb[b] for a, b in itertools.combinations(s, 2)): continue
                nx.add(canon(T, y))
        lev = nx
    return out
def auts(S, y):
    """all renamings that fix S"""
    used = sorted({l for s in S for l in s})
    if not used: return []
    T = defaultdict(list)
    for q in perms_used(S, y, used): T[img(S, q)].append(q)
    G = next(iter(T.values())); inv = [0] * y
    for a, b in enumerate(G[0]): inv[b] = a
    return [[inv[q[l]] for l in range(y)] for q in G]                           # up to renamings of the lines outside S, which do not matter
def cases(M, y, hi=5, mark=True, smin=0):
    """smin = 0: for each pattern one root, a line of largest fan, with all degrees.  smin > 0 (mark = False only): for each pattern every line as root (one per orbit), with the degrees that give score >= smin"""
    assert not (mark and smin); cap = M - 20; lo = 2 if mark else 3; out = []
    for S in meets(y, hi, cap if mark else cap - 1):
        A = auts(S, y); lone = [l for l in range(y) if not any(l in s for s in S)]; roots = [max(range(y), key=lambda l: (fan(S, l), -l))]
        if smin: roots = sorted({min([p[l] for p in A] or [l]) for l in range(y) if l not in lone}) + lone[:1]
        for r in roots:
            at = [s for s in S if r in s]; k = len(at); seen = set(); G = {tuple(at.index(tuple(sorted(p[l] for l in s))) for s in at) for p in A if p[r] == r} or {tuple(range(k))}
            for a in itertools.product(range(lo, hi + 1), repeat=k):
                if any(d < len(s) for d, s in zip(a, at)): continue
                a = min(tuple(a[p[i]] for i in range(k)) for p in G)
                if a in seen: continue
                seen.add(a)
                for b in itertools.combinations_with_replacement(range(lo, hi + 1), 4 - k):
                    two = (a + b).count(2)                                      # points of H-degree 2 are marked, and marked points are not joined
                    if two <= 1 and smin <= (sc := fan(S, r) + sum(2 * (d - 3) for d in a + b)) + (100 if not smin else 0) and sc + two <= cap: out.append((S, r, a + b))
    return out
def perms_used(S, y, used):
    ix = {l: i for i, l in enumerate(used)}; rest = [l for l in range(y) if l not in ix]
    for p in perms([tuple(ix[l] for l in s) for s in S], len(used)):
        q = [0] * y
        for l in used: q[l] = p[ix[l]]
        for i, l in enumerate(rest): q[l] = len(used) + i
        yield q
if __name__ == '__main__':
    import sys, time
    t = time.time(); print(len(meets(8, 5, 6)), 'patterns', round(time.time() - t)); C = cases(26, 8); print(len(C), 'cases', round(time.time() - t))
