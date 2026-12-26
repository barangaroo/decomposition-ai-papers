#!/usr/bin/env python3
"""CNF: is there an m x n 0/1 matrix (rows = points, columns = blocks) whose bipartite graph has
girth >= 8 and whose column j has degree EXACTLY D[j] (D given, non-increasing)?

Stdlib + python-sat.  Usage: encode_type.py m n D out.cnf [--rowmin a] [--sb both|none]
D is written like 3x13,2x5.

Variables: x(i,j)=i*n+j+1.  For rows a<b: c(a,b,j) <-> x(a,j)&x(b,j);  p(a,b) <-> OR_j c(a,b,j).
Girth >= 8 is encoded by
  C4: for every a<b, at most one c(a,b,j) is true (pairwise clauses).
  C6: for rows a<b<c and each of the three choices of a pair {u,v} with third row w:
      c(u,v,j) & p(u,w) & p(v,w) -> x(w,j).
  Exactness.  A 4-cycle is two rows with two common columns.  Given no 4-cycle, a 6-cycle is three rows
  pairwise joined by three DISTINCT columns; the clause forbids it, since w lies on j would give (no C4)
  that all three columns equal j.  Conversely, in a girth >= 8 graph three pairwise joined rows are
  joined through one common column, so the clause holds.
Symmetry breaking 'both': rows are lexicographically non-increasing; columns j,j+1 with D[j]=D[j+1] are
  lexicographically non-increasing.
  Soundness.  Call a permutation admissible if it permutes rows arbitrarily and columns within classes of
  equal D.  It preserves girth and the prescribed degrees.  Among all admissible images of a solution take
  one whose row-major 0/1 string is lexicographically largest.  If row i+1 >lex row i, swapping them makes
  the string larger; if D[j]=D[j+1] and column j+1 >lex column j, swapping them leaves the rows above the
  first difference r unchanged and makes row r larger.  Both contradict maximality.
--rowmin a: every row has degree >= a (needs an external deletion bound).
"""
import argparse, itertools
from pysat.card import CardEnc, EncType


def parse(D):
    r = []
    for t in D.split(','):
        a = t.split('x'); r += [int(a[0])] * (int(a[1]) if len(a) > 1 else 1)
    return r


def build(m, n, D, rowmin=0, sb='both'):
    assert len(D) == n and all(D[i] >= D[i + 1] for i in range(n - 1)) and D[0] <= m
    top = m * n; cl = []
    X = lambda i, j: i * n + j + 1
    C = {}; P = {}
    for a, b in itertools.combinations(range(m), 2):
        for j in range(n):
            top += 1; C[a, b, j] = top
        top += 1; P[a, b] = top
        for j in range(n):
            c = C[a, b, j]
            cl += [[-c, X(a, j)], [-c, X(b, j)], [c, -X(a, j), -X(b, j)], [-c, P[a, b]]]
        cl.append([-P[a, b]] + [C[a, b, j] for j in range(n)])
        for j, k in itertools.combinations(range(n), 2):
            cl.append([-C[a, b, j], -C[a, b, k]])
    pp = lambda u, v: P[min(u, v), max(u, v)]
    for t in itertools.combinations(range(m), 3):
        for w in t:
            u, v = [z for z in t if z != w]
            for j in range(n):
                cl.append([-C[u, v, j], -pp(u, w), -pp(v, w), X(w, j)])

    def lex(a, b):  # a >=lex b
        nonlocal top
        prev = None
        for t in range(len(a)):
            pre = [] if prev is None else [-prev]
            cl.append(pre + [a[t], -b[t]])
            if t < len(a) - 1:
                top += 1
                cl.append(pre + [-a[t], -b[t], top]); cl.append(pre + [a[t], b[t], top])
                prev = top
    if sb == 'both':
        for i in range(m - 1):
            lex([X(i, j) for j in range(n)], [X(i + 1, j) for j in range(n)])
        for j in range(n - 1):
            if D[j] == D[j + 1]:
                lex([X(i, j) for i in range(m)], [X(i, j + 1) for i in range(m)])
    for j in range(n):
        e = CardEnc.equals(lits=[X(i, j) for i in range(m)], bound=D[j], top_id=top, encoding=EncType.seqcounter)
        cl += e.clauses; top = max(top, e.nv)
    if rowmin == 1:
        cl += [[X(i, j) for j in range(n)] for i in range(m)]
    elif rowmin > 1:
        for i in range(m):
            e = CardEnc.atleast(lits=[X(i, j) for j in range(n)], bound=rowmin, top_id=top, encoding=EncType.seqcounter)
            cl += e.clauses; top = max(top, e.nv)
    return top, cl


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('m', type=int); ap.add_argument('n', type=int); ap.add_argument('D'); ap.add_argument('out')
    ap.add_argument('--rowmin', type=int, default=0); ap.add_argument('--sb', default='both', choices=['both', 'none'])
    a = ap.parse_args()
    nv, cl = build(a.m, a.n, parse(a.D), a.rowmin, a.sb)
    with open(a.out, 'w') as f:
        f.write('c girth8 type m=%d n=%d D=%s rowmin=%d sb=%s\np cnf %d %d\n' % (a.m, a.n, a.D, a.rowmin, a.sb, nv, len(cl)))
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
