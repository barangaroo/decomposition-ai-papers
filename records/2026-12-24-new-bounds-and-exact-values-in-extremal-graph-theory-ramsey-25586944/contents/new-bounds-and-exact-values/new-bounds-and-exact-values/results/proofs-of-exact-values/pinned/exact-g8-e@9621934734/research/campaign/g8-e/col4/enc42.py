#!/usr/bin/env python3
"""Extension of enc4.py to columns 2^z 3^x 4^y (y>=1), rooted at a size-4 column.  See PROOF2.md.
Points = rows, lines = columns.  A root type is a tuple of 4 triples (d,f,h): root row of degree d with f further size-4 and h size-2 lines (non-increasing)."""
import itertools
from collections import Counter
from pysat.card import CardEnc, EncType
def types(R, y, z):
    """all types of a size-4 column that fit: 4 + sum(2(d-1)+f-h) <= len(R), at most y-1 further size-4 and z size-2 lines, degree multiplicities"""
    c = Counter(R); rows = [(d, f, h) for d in sorted(c, reverse=True) for f in range(min(d - 1, y - 1), -1, -1) for h in range(min(d - 1 - f, z), -1, -1)]; out = []
    for t in itertools.combinations_with_replacement(rows, 4):
        dc = Counter(d for d, f, h in t)
        if all(dc[d] <= c[d] for d in dc) and sum(f for d, f, h in t) <= y - 1 and sum(h for d, f, h in t) <= z and 4 + sum(2 * (d - 1) + f - h for d, f, h in t) <= len(R): out.append(t)
    return out
class Ball:
    """numbering: root rows 0..3; then, root row by root row, the further lines (size-4 ones first, size-2 ones last), each a block of consecutive points; then outer"""
    def __init__(s, M, ty):
        s.M = M; s.ty = ty; s.lines = []; s.par = {}; s.root = {}; v = 4
        for g, (d, f, h) in enumerate(ty):
            for i in range(d - 1):
                k = 3 if i < f else 2 if i < d - 1 - h else 1; L = list(range(v, v + k)); v += k; s.lines.append((g, L))
                for x in L: s.par[x] = len(s.lines) - 1; s.root[x] = g
        s.second = list(range(4, v)); s.outer = list(range(v, M))
    def generators(s):
        G = []
        def inv(ps):
            p = list(range(s.M))
            for a, b in ps: p[a] = b; p[b] = a
            G.append(p)
        for g, L in s.lines:
            for a, b in itertools.combinations(L, 2): inv([(a, b)])
        for (g, A), (h, B) in itertools.combinations(s.lines, 2):
            if g == h and len(A) == len(B):
                for q in itertools.permutations(B): inv(list(zip(A, q)))
        for g, h in itertools.combinations(range(4), 2):
            if s.ty[g] == s.ty[h]:
                X = [L for r, L in s.lines if r == g]; Y = [L for r, L in s.lines if r == h]
                for q in itertools.permutations(range(len(Y))):
                    if any(len(X[i]) != len(Y[q[i]]) for i in range(len(X))): continue
                    inv([(g, h)] + [z for i in range(len(X)) for z in zip(X[i], Y[q[i]])])
        for a, b in itertools.combinations(s.outer, 2): inv([(a, b)])
        return G
def build(R, y, z, ty, sb=True, units=None):
    """R: row degrees; y: number of size-4 columns; z: number of size-2 columns; ty: root type.  units: optional complete assignment of joins (set of pairs), for tests"""
    M = len(R); B = Ball(M, ty); cR = Counter(R); hi, lo = max(R), min(R); NL = y - 1 - sum(f for d, f, h in ty); NH = z - sum(h for d, f, h in ty); top = 0; cl = []; P = {}; T = {}
    def new():
        nonlocal top; top += 1; return top
    def card(kind, lits, b):
        nonlocal top
        c = getattr(CardEnc, kind)(lits=lits, bound=b, top_id=top, encoding=EncType.seqcounter); cl.extend(c.clauses); top = max(top, c.nv)
    pts = list(range(M)); rest = B.second + B.outer
    for i, j in itertools.combinations(pts, 2): P[i, j] = P[j, i] = new()
    for t in itertools.combinations(pts, 3):
        v = T[t] = new(); i, j, h = t; cl += [[-v, P[i, j]], [-v, P[i, h]], [-v, P[j, h]], [v, -P[i, j], -P[i, h], -P[j, h]]]
    tri = lambda *x: T[tuple(sorted(x))]
    X = {(l, v): new() for l in range(NL) for v in rest}                       # size-4 lines outside the ball
    S = {}
    for l in range(NL):
        card('equals', [X[l, v] for v in rest], 4)
        for u, v in itertools.combinations(rest, 2):
            s = S[l, u, v] = new(); cl += [[-s, X[l, u]], [-s, X[l, v]], [s, -X[l, u], -X[l, v]], [-s, P[u, v]]]
            for w in rest:
                if w != u and w != v: cl.append([-s, -tri(u, v, w), X[l, w]])
            for w in range(4): cl.append([-s, -tri(u, v, w)])
    for l, h in itertools.combinations(range(NL), 2):
        for u, v in itertools.combinations(rest, 2): cl.append([-S[l, u, v], -S[h, u, v]])
        e = None                                                               # the labels of these lines: X[l] >=lex X[h]
        if h == l + 1:
            for i, v in enumerate(rest):
                pre = [] if e is None else [-e]; cl.append(pre + [X[l, v], -X[h, v]]); n = new(); cl += [pre + [X[l, v], n], pre + [-X[h, v], n]]; e = n
    big = {}; short = set(); H = {}
    if NH:                                                                     # H: joined by a size-2 line outside the ball
        for u, v in itertools.combinations(rest, 2): H[u, v] = new(); cl.append([-H[u, v], P[u, v]])
        card('equals', list(H.values()), NH)
    for Q in [[0, 1, 2, 3]] + [[g] + L for g, L in B.lines]:
        for u, v in itertools.combinations(Q, 2):
            big[u, v] = len(Q) == 4
            if len(Q) == 2: short.add((u, v))
            for w in pts:                                                      # a point off a line is joined to at most one of its points
                if w not in Q: cl.append([-tri(u, v, w)])
    for u, v in itertools.combinations(pts, 2):
        oth = [w for w in pts if w != u and w != v]; 
        if (u, v) not in short: cl.append([-P[u, v]] + [tri(u, v, w) for w in oth] + ([H[u, v]] if (u, v) in H else []))
        if (u, v) in H: cl += [[-H[u, v], -tri(u, v, w)] for w in oth]
        if big.get((u, v)): continue                                           # on a size-4 ball line: its points are fixed below
        ex = [S[l, u, v] for l in range(NL)] if (u, v) not in big and u >= 4 else []
        for a, b in itertools.combinations(oth, 2): cl.append([-tri(u, v, a), -tri(u, v, b)] + ex)
    for u, v in itertools.combinations(pts, 2):                                # joins fixed by the ball
        if (u, v) in big: cl.append([P[u, v]])
        elif u < 4 or (u in B.root and v in B.root and B.root[u] == B.root[v]): cl.append([-P[u, v]])
    ge = {(v, k): new() for v in rest for k in range(lo + 1, hi + 1)}; dup = {q: new() for q in ge}
    for q in ge: cl += [[-ge[q], dup[q]], [ge[q], -dup[q]]]
    for v in rest:
        for k in range(lo + 1, hi): cl.append([-ge[v, k + 1], ge[v, k]])
        bv = len(B.lines[B.par[v]][1]) - 2 if v in B.par else 0                  # joins = 2 deg + (size-4 lines on v) - (size-2 lines on v)
        card('equals', [P[v, u] for u in pts if u != v] + [-X[l, v] for l in range(NL)] + [q for e, q in H.items() if v in e] + [-g[v, k] for g in (ge, dup) for k in range(lo + 1, hi + 1)], 2 * hi + NL + bv)
    for k in range(lo + 1, hi + 1):
        card('equals', [ge[v, k] for v in rest], sum(c for d, c in cR.items() if d >= k) - sum(d >= k for d, f, h in ty))
    if units is not None:
        for u, v in itertools.combinations(pts, 2): cl.append([P[u, v] if (u, v) in units else -P[u, v]])
    if sb:
        order = [('g', v, k) for k in range(hi, lo, -1) for v in rest] + list(itertools.combinations(pts, 2)); var = lambda q: ge[q[1], q[2]] if q[0] == 'g' else P[q]
        for p in B.generators():
            im = lambda q: ('g', p[q[1]], q[2]) if q[0] == 'g' else tuple(sorted((p[q[0]], p[q[1]])))
            seen = set(); seq = []; e = None
            for q in order:
                r = im(q)
                if r == q or (r, q) in seen: continue
                seen.add((q, r)); seq.append((var(q), var(r)))
            for i, (a, b) in enumerate(seq):
                pre = [] if e is None else [-e]; cl.append(pre + [a, -b])
                if i < len(seq) - 1: n = new(); cl += [pre + [a, n], pre + [-b, n]]; e = n
    return top, cl
def write(f, top, cl): open(f, 'w').write('p cnf %d %d\n' % (top, len(cl)) + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))
def score(ty): return sum(2 * (d - 3) + f for d, f, h in ty)
def smin(R, y):
    """every graph of the pair has a size-4 column of score >= smin (PROOF.md, Lemma 2); needs all row degrees >= 3"""
    assert min(R) >= 3; c3 = R.count(3); tot = 2 * max(0, 4 * y - c3); return -(-tot // y)
def roots(R, y, z): return [t for t in types(R, y, z) if score(t) >= smin(R, y)]
