#!/usr/bin/env python3
"""Referee U: an independent CNF for one case (S, r, rd), written from the statement only (no enc4/encU code).
Incidence model of G itself: points 0..M-1; named size-4 lines A_0..A_{y-1}; x size-3 lines B_j; z2 (0 or 1) size-2 line Z.
  * line sizes exact; two lines share <= 1 point; no three lines meeting pairwise in three different points (girth >= 8)
  * G-degrees in [dlo, dhi]; at most top5 points of degree dhi
  * case: A_r = {0,1,2,3}; root point i < k lies on the lines of the i-th member through r (S order), and on no other A-line;
    root points have H-degree rd[i] (H = G minus Z); two A-lines meet iff some member contains both; every member has a common point
  * symmetry: points 4..M-1 are interchangeable and the B-lines are interchangeable: rows 4..M-1 and B-columns in non-increasing lex order (double lex)
usage as module: build(M, y, x, z2, top5, case, dlo=3, dhi=5) -> (nvars, clauses)"""
import itertools
from pysat.card import CardEnc, EncType
def build(M, y, x, z2, top5, case, dlo=3, dhi=5, sb=True, units=None):
    S, r, rd = case; cl = []; top = [0]
    def new():
        top[0] += 1; return top[0]
    def card(kind, lits, b):
        c = getattr(CardEnc, kind)(lits=lits, bound=b, top_id=top[0], encoding=EncType.seqcounter); cl.extend(c.clauses); top[0] = max(top[0], c.nv)
    nl = y + x + z2; size = [4] * y + [3] * x + [2] * z2
    inc = [[new() for _ in range(nl)] for _ in range(M)]
    for l in range(nl): card('equals', [inc[p][l] for p in range(M)], size[l])
    both = {}
    for l1, l2 in itertools.combinations(range(nl), 2):
        cs = []
        for p in range(M):
            c = new(); both[l1, l2, p] = c; cs.append(c); cl += [[-c, inc[p][l1]], [-c, inc[p][l2]], [c, -inc[p][l1], -inc[p][l2]]]
        card('atmost', cs, 1)
    meet = {}
    for l1, l2 in itertools.combinations(range(nl), 2):
        m = meet[l1, l2] = meet[l2, l1] = new()
        for p in range(M): cl.append([-both[l1, l2, p], m])
        cl.append([-m] + [both[l1, l2, p] for p in range(M)])
    for t in itertools.combinations(range(nl), 3):
        for a, b, c in ((t[0], t[1], t[2]), (t[0], t[2], t[1]), (t[1], t[2], t[0])):      # a,b meet at p and c meets both -> c through p
            for p in range(M): cl.append([-both[a, b, p], -meet[a, c], -meet[b, c], inc[p][c]])
    for p in range(M):
        lits = inc[p]; card('atleast', lits, dlo); card('atmost', lits, dhi)
    d5 = [new() for _ in range(M)]
    for p in range(M): card('atmost', inc[p] + [-d5[p]], dhi)                         # deg p >= dhi -> d5[p]
    card('atmost', d5, top5)
    # the case
    for p in range(M): cl.append([inc[p][r]] if p < 4 else [-inc[p][r]])
    at = [s for s in S if r in s]; k = len(at)
    for i in range(4):
        on = set(at[i]) if i < k else {r}
        for l in range(y): cl.append([inc[i][l]] if l in on else [-inc[i][l]])
        if rd is not None: card('equals', [inc[i][l] for l in range(y + x)], rd[i])    # H-degree: lines other than Z (rd None: all degrees at once)
    pairs = {q for s in S for q in itertools.combinations(sorted(s), 2)}
    for l1, l2 in itertools.combinations(range(y), 2): cl.append([meet[l1, l2]] if (l1, l2) in pairs else [-meet[l1, l2]])
    for s in S:
        w = []
        for p in range(M):
            v = new(); w.append(v); cl.extend([-v, inc[p][l]] for l in s)
        cl.append(w)
    if sb:
        def lexge(A, B):                                                               # A >=lex B
            e = None
            for i, (a, b) in enumerate(zip(A, B)):
                pre = [] if e is None else [-e]; cl.append(pre + [a, -b])
                if i < len(A) - 1: n = new(); cl.extend([pre + [a, n], pre + [-b, n]]); e = n
        for p in range(4, M - 1): lexge(inc[p], inc[p + 1])
        for j in range(y, y + x - 1): lexge([inc[p][j] for p in range(M)], [inc[p][j + 1] for p in range(M)])
    if units is not None:
        for p in range(M):
            for l in range(nl): cl.append([inc[p][l]] if (p, l) in units else [-inc[p][l]])
    return top[0], cl
def write(f, n, cl): open(f, 'w').write('p cnf %d %d\n' % (n, len(cl)) + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))
