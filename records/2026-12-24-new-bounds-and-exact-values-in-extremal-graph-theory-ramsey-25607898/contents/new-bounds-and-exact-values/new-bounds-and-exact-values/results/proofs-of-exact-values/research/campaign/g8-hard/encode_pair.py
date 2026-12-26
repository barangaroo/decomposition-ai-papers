#!/usr/bin/env python3
"""CNF: is there an m x n 0/1 matrix, bipartite girth >= 8, whose row i has degree exactly R[i] and column j exactly C[j]?
Usage: encode_pair.py R C out.cnf [--req FILE.json] [--sb both|none] [--reach 0|1]      R, C like 5x7,4x11,3x5
Base clauses (C4, C6, exact column degrees, lex symmetry breaking) are those of g8-b/encode_type.py.  Additions:
 * exact row degrees; rows are lex non-increasing only inside classes of equal R (same soundness proof: the admissible
   permutations are the ones that preserve R and C; take the admissible image with the largest row-major string).
 * --req: table req[a][b] with the meaning "every set of a rows and b columns meets at least req[a][b] edges" (from deletion:
   e - U(m-a,n-b)).  a rows A, b columns B meet sum R(A)+sum C(B)-e(A,B) edges.  If a connected pattern on (A,B) has
   sum R + sum C - (number of pattern edges) < req[a][b], the pattern is forbidden by one clause.  Patterns: one edge; two or three
   rows on a common column; two or three columns on a common row; paths row-col-row-col.
 * --reach 1: distance-3 count.  For a column w of size k, sum_{i in w} sum_{c through i} (C(c)-1) <= m+k(k-2) (girth >= 8), and row i of degree
   d has at least s_i = sum of the d smallest C-1.  A set of <= 3 rows of one column j with sum s_i over all of w forced above the limit
   (other rows of w counted with the smallest s) is forbidden; the same with rows and columns exchanged.
"""
import argparse, itertools, json
from pysat.card import CardEnc, EncType

def parse(D):
    r = []
    for t in D.split(','):
        a, b = t.split('x'); r += [int(a)] * int(b)
    return r

def build(R, C, req=None, sb='both', reach=1):
    m, n = len(R), len(C); assert sum(R) == sum(C)
    top = m * n; cl = []; X = lambda i, j: i * n + j + 1; K = {}; P = {}
    for a, b in itertools.combinations(range(m), 2):
        for j in range(n): top += 1; K[a, b, j] = top
        top += 1; P[a, b] = top
        for j in range(n):
            c = K[a, b, j]; cl += [[-c, X(a, j)], [-c, X(b, j)], [c, -X(a, j), -X(b, j)], [-c, P[a, b]]]
        cl.append([-P[a, b]] + [K[a, b, j] for j in range(n)])
        for j, k in itertools.combinations(range(n), 2): cl.append([-K[a, b, j], -K[a, b, k]])
    pp = lambda u, v: P[min(u, v), max(u, v)]
    for t in itertools.combinations(range(m), 3):
        for w in t:
            u, v = [z for z in t if z != w]
            for j in range(n): cl.append([-K[u, v, j], -pp(u, w), -pp(v, w), X(w, j)])
    def lex(a, b):
        nonlocal top
        prev = None
        for t in range(len(a)):
            pre = [] if prev is None else [-prev]
            cl.append(pre + [a[t], -b[t]])
            if t < len(a) - 1:
                top += 1; cl.append(pre + [-a[t], -b[t], top]); cl.append(pre + [a[t], b[t], top]); prev = top
    if sb == 'both':
        for i in range(m - 1):
            if R[i] == R[i + 1]: lex([X(i, j) for j in range(n)], [X(i + 1, j) for j in range(n)])
        for j in range(n - 1):
            if C[j] == C[j + 1]: lex([X(i, j) for i in range(m)], [X(i, j + 1) for i in range(m)])
    for j in range(n):
        e = CardEnc.equals(lits=[X(i, j) for i in range(m)], bound=C[j], top_id=top, encoding=EncType.seqcounter); cl += e.clauses; top = max(top, e.nv)
    for i in range(m):
        e = CardEnc.equals(lits=[X(i, j) for j in range(n)], bound=R[i], top_id=top, encoding=EncType.seqcounter); cl += e.clauses; top = max(top, e.nv)
    bad = set()
    def forbid(cells):
        s = frozenset(cells)
        if not any(frozenset(q) in bad for r in range(1, len(s)) for q in itertools.combinations(s, r)): bad.add(s)
    # stars, by increasing size, so that only minimal ones are kept
    for s in (1, 2, 3):
        for j in range(n):
            if C[j] >= s:
                for A in itertools.combinations(range(m), s):
                    if req and sum(R[i] for i in A) + C[j] - s < req[s][1]: forbid((i, j) for i in A)
        for i in range(m):
            if R[i] >= s:
                for B in itertools.combinations(range(n), s):
                    if req and sum(C[j] for j in B) + R[i] - s < req[1][s]: forbid((i, j) for j in B)
        if reach:
            sr = [sum(sorted(c - 1 for c in C)[:d]) for d in R]; sc = [sum(sorted(r - 1 for r in R)[:k]) for k in C]
            for j in range(n):
                if C[j] >= s:
                    for A in itertools.combinations(range(m), s):
                        if sum(sr[i] for i in A) + (C[j] - s) * min(sr) > m + C[j] * (C[j] - 2): forbid((i, j) for i in A)
            for i in range(m):
                if R[i] >= s:
                    for B in itertools.combinations(range(n), s):
                        if sum(sc[j] for j in B) + (R[i] - s) * min(sc) > n + R[i] * (R[i] - 2): forbid((i, j) for j in B)
    if req:
        for a, b in itertools.permutations(range(m), 2):
            for j, l in itertools.permutations(range(n), 2):
                if R[a] + R[b] + C[j] + C[l] - 3 < req[2][2]: forbid(((a, j), (b, j), (b, l)))
    for s in sorted(map(sorted, bad)): cl.append([-X(i, j) for i, j in s])
    return top, cl

if __name__ == '__main__':
    ap = argparse.ArgumentParser(); ap.add_argument('R'); ap.add_argument('C'); ap.add_argument('out')
    ap.add_argument('--req'); ap.add_argument('--sb', default='both', choices=['both', 'none']); ap.add_argument('--reach', type=int, default=1)
    a = ap.parse_args()
    nv, cl = build(parse(a.R), parse(a.C), json.load(open(a.req)) if a.req else None, a.sb, a.reach)
    with open(a.out, 'w') as f:
        f.write('p cnf %d %d\n' % (nv, len(cl)))
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
