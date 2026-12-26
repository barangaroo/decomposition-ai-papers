#!/usr/bin/env python3
"""CNF for one arrangement (conf6.py) of the size-4 lines of a pair, rooted at one of them.  See PROOF4.md."""
import itertools, enc4, conf6
def root(c, y):
    """the line of largest score, then of largest number of meetings, then first"""
    return max(range(y), key=lambda l: (conf6.score(c, l), conf6.fan([s for s, d in c[1]], l), -l))
def place(c, y, r):
    """root type; for each size-4 ball line (in ball order) its line of c; the outside lines, equal roles adjacent, and their role numbers"""
    D, S = c; at = [(d, tuple(l for l in s if l != r)) for s, d in S if r in s]; left = list(D[r])
    for d, _ in at: left.remove(d)
    pts = sorted(at + [(d, ()) for d in left], key=lambda p: (-p[0], -len(p[1]), p[1])); ball = [l for d, s in pts for l in s]; out = [l for l in range(y) if l != r and l not in ball]
    def twin(a, b):
        q = {a: b, b: a}; return D[a] == D[b] and tuple(sorted((tuple(sorted(q.get(l, l) for l in s)), d) for s, d in S)) == S
    cls = []
    for l in out:
        for C in cls:
            if twin(C[0], l): C.append(l); break
        else: cls.append([l])
    return tuple((d, len(s)) for d, s in pts), ball, [l for C in cls for l in C], [i for i, C in enumerate(cls) for _ in C]
def build(R, y, c, units=None, sb=True, r=None, more=None):
    r = root(c, y) if r is None else r; ty, ball, out, lab = place(c, y, r); D, S = c; M = len(R); B = enc4.Ball(M, ty); hi = max(R); full = [l for l in range(y) if l != r and 20 + conf6.score(c, l) == M]
    big = [(g, L) for g, L in B.lines if len(L) == 3]; assert len(big) == len(ball)
    def keep(p, _): return all(p[g] == g and {p[v] for v in L} == set(L) for g, L in big)
    def hook(rest, NL, X, _S, P, ge, cl, new, card):
        assert NL == len(out); ix = {l: i for i, l in enumerate(out)}; blk = {l: L for l, (g, L) in zip(ball, big)}; rt = {l: g for l, (g, L) in zip(ball, big)}
        def deg_is(v, d): return ([[ge[v, d]]] if d > min(R) else []) + ([[-ge[v, d + 1]]] if d < hi else [])   # unit clauses saying deg v = d
        for l in range(y):                                                      # degrees of the points of line l
            if l == r: continue
            for k in range(min(R) + 1, hi + 1):
                w = sum(d >= k for d in D[l])
                if l in blk: card('equals', [ge[v, k] for v in blk[l]], w - (ty[rt[l]][0] >= k))
                else:
                    O = []
                    for v in rest: z = new(); O.append(z); cl.extend([[-z, X[ix[l], v]], [-z, ge[v, k]], [z, -X[ix[l], v], -ge[v, k]]])
                    card('equals', O, w)
        by = {q: d for s, d in S for q in itertools.combinations(s, 2)}
        for l, h in itertools.combinations([l for l in range(y) if l != r], 2):
            if l in blk and h in blk: continue                                  # two ball lines: fixed by the ball
            d = by.get((l, h)); W = []
            if l in blk: l, h = h, l                                            # now l is outside
            for v in (blk[h] if h in blk else rest):
                a = [X[ix[l], v]] + ([] if h in blk else [X[ix[h], v]])
                if d is None: cl.append([-x for x in a]); continue
                w = new(); W.append(w); cl.extend([-w, x] for x in a); cl.extend([-x for x in a] + u for u in deg_is(v, d))
            if d is not None: cl.append(W)
        for s, d in S:                                                          # three or more lines through one point
            if r in s: continue
            for t in itertools.permutations(s, 3):
                a, b, e = t
                if a > b: continue
                on = lambda l, v: (True if v in blk[l] else None) if l in blk else X[ix[l], v]
                for v in rest:
                    x = [on(l, v) for l in t]
                    if x[0] is None or x[1] is None: continue
                    cl.append([-z for z in x[:2] if z is not True] + ([] if x[2] is None else [x[2]] if x[2] is not True else [x[2], None]))
                    if None in cl[-1]: cl.pop()
        for l in full:                                                          # every point off l is joined to a point of l
            if l in blk:
                Q = [rt[l]] + blk[l]; cl.extend([P[v, u] for u in Q] for v in range(M) if v not in Q); continue
            for v in range(M):
                W = [X[ix[l], v]] if v >= 4 else []
                for u in rest:
                    if u != v: w = new(); W.append(w); cl.extend([[-w, X[ix[l], u]], [-w, P[v, u]]])
                cl.append(W)
    def both(*a):
        hook(*a)
        if more: more(ty, *a)                                                  # further clauses, invariant under renumbering (encU.py)
    return enc4.build(R, y, ty, sb, units, lab, both, keep)
