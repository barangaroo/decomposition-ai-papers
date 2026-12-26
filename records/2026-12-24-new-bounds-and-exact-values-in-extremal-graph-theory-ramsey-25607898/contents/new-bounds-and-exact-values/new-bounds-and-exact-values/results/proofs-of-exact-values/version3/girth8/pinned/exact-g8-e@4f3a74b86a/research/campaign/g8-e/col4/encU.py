#!/usr/bin/env python3
"""Coarse arrangement split with a marked pair.  H = G minus its only size-2 column {u,v}: columns 3^x 4^y; u, v are not joined in H, no point is joined to both, and they
lose one degree each.  The row degrees are left free: 3..5 in G, with a given number of edges and at most top5 rows of degree 5, so one run covers all such degree pairs with the same columns.
Case = (S, r, rd): S = meeting pattern of the size-4 lines (sets of lines through a common point, no degrees), r = root line, rd = degrees of its four points
(first those of the members of S through r, in the order of S, then the other points, sorted).  See PROOF5.md."""
import itertools, enc4
def place(S, y, r, rd):
    at = [tuple(l for l in s if l != r) for s in S if r in s]; at += [()] * (4 - len(at)); pts = sorted(zip(rd, at), key=lambda p: (-p[0], -len(p[1]), p[1])); ball = [l for d, s in pts for l in s]; out = [l for l in range(y) if l != r and l not in ball]
    def twin(a, b):
        q = {a: b, b: a}; return tuple(sorted(tuple(sorted(q.get(l, l) for l in s)) for s in S)) == tuple(sorted(S))
    cls = []
    for l in out:
        for C in cls:
            if twin(C[0], l): C.append(l); break
        else: cls.append([l])
    return tuple((d, len(s)) for d, s in pts), ball, [l for C in cls for l in C], [i for i, C in enumerate(cls) for _ in C]
def build(M, y, edges, top5, c, units=None, sb=True, mark=True, hi=5):
    """M points, edges of H, at most top5 points of G-degree hi; G-degrees lie in 3..hi.  mark=False: no size-2 column, H = G"""
    lo = 2 if mark else 3
    S, r, rd = c; ty, ball, out, lab = place(S, y, r, rd); B = enc4.Ball(M, ty)
    big = [(g, L) for g, L in B.lines if len(L) == 3]; assert len(big) == len(ball)
    def keep(p, _): return all(p[g] == g and {p[v] for v in L} == set(L) for g, L in big)
    def hook(rest, NL, X, _S, P, ge, cl, new, card):
        assert NL == len(out); ix = {l: i for i, l in enumerate(out)}; blk = {l: L for l, (g, L) in zip(ball, big)}; by = {q for s in S for q in itertools.combinations(s, 2)}
        for l, h in itertools.combinations([l for l in range(y) if l != r], 2):
            if l in blk and h in blk: continue                                  # two ball lines: fixed by the ball
            meet = (l, h) in by; W = []
            if l in blk: l, h = h, l                                            # now l is outside
            for v in (blk[h] if h in blk else rest):
                a = [X[ix[l], v]] + ([] if h in blk else [X[ix[h], v]])
                if not meet: cl.append([-x for x in a]); continue
                w = new(); W.append(w); cl.extend([-w, x] for x in a)
            if meet: cl.append(W)
        for s in S:                                                             # three or more lines through one point: a point on two of them is on the third
            if r in s: continue
            for t in itertools.permutations(s, 3):
                if t[0] > t[1]: continue
                for v in rest:
                    x = [(v in blk[l]) if l in blk else X[ix[l], v] for l in t]
                    if x[0] is False or x[1] is False or x[2] is True: continue
                    cl.append([-z for z in x[:2] if z is not True] + ([] if x[2] is False else [x[2]]))
        hd = lambda v, k: (True if ty[v][0] >= k else False) if v < 4 else True if k <= lo else ge[v, k]    # H-degree of v is >= k
        if mark:
            m = {(w, v): new() for w in (0, 1) for v in range(M)}; n = {q: new() for q in m}   # m[w,v]: v is the marked point w;  n[w,v]: v is joined to it (forced true then)
            for w in (0, 1): card('equals', [m[w, v] for v in range(M)], 1)
            for a, b in itertools.combinations(range(M), 2): cl.append([-m[0, b], -m[1, a]])     # the first marked point has the smaller number
            for w in (0, 1):
                for a, b in itertools.permutations(range(M), 2): cl.append([-m[w, a], -P[a, b], n[w, b]])
            for v in range(M):
                cl.extend([[-m[0, v], -m[1, v]], [-n[0, v], -n[1, v]], [-n[0, v], -m[1, v]], [-n[1, v], -m[0, v]]])
                t = hd(v, 3)                                                        # only marked points have H-degree 2
                if t is not True: cl.append(([] if t is False else [t]) + [m[0, v], m[1, v]])
                t = hd(v, hi)                                                       # a marked point has G-degree <= hi, so H-degree < hi
                if t is not False: cl.extend([-m[w, v]] + ([] if t is True else [-t]) for w in (0, 1))
        fixed = sum(d - lo for d, f in ty); card('equals', list(ge.values()), edges - lo * M - fixed)     # number of edges of H
        five = []                                                               # points of G-degree hi: H-degree hi, or marked with H-degree hi-1
        for v in range(M):
            t = hd(v, hi); s1 = hd(v, hi - 1)
            if t is True: five.append(None); continue
            z = new(); five.append(z)
            if t is not False: cl.append([-t, z])
            if mark and s1 is not False: cl.extend([-m[w, v], z] + ([] if s1 is True else [-s1]) for w in (0, 1))
        k = top5 - five.count(None); five = [z for z in five if z]
        if k < 0: cl.append([])
        elif k < len(five): card('atmost', five, k)
    return enc4.build([hi] + [lo] * (M - 1), y, ty, sb, units, lab, hook, keep, False)
