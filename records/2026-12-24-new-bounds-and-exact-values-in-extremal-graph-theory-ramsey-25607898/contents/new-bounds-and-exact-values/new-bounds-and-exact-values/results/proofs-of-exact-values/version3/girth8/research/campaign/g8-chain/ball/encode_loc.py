#!/usr/bin/env python3
"""encode_type.py plus (a) optional exact row degrees R and (b) redundant distance-3 counting constraints.
Usage: encode_loc.py m n D out.cnf [--rowmin a] [--rows R] [--noloc]      (D, R like 4x1,3x22, non-increasing)

Base part: identical variables and clauses to encode_type.build, except that with --rows the row lex ordering is imposed only
between rows i,i+1 with R[i] = R[i+1], and each row i has degree exactly R[i].
  Soundness with --rows: number the rows so that degrees are non-increasing.  Call a permutation admissible if it permutes rows
  within classes of equal R and columns within classes of equal D.  The admissible image with lexicographically largest
  row-major string satisfies all imposed orderings, by the swap argument in encode_type.py.

Counting constraints: consequences of girth >= 8 by the distance-3 LEMMA in pairs.py (r_i = degree of row i):
  extra variables d(i,t), forced true when r_i >= t (one direction only; t <= TCAP);  q(w,j), forced true when columns w != j share a
  row;  v(i,w,t), forced true when x(i,w) & d(i,t);  u(i,k,t), forced true when p(i,k) & d(k,t).  A girth-8 graph satisfies everything below
  when each such variable is set to the truth value of its defining statement.
  A (column w): sum_{i in w} sum_{j in N(i)-w} (D_j-1) <= m - D_w.  With g = min D - 1 >= 1 the left side is >= g * sum_{i in w}(r_i-1), so
     sum_i sum_{t>=2} v(i,w,t) <= floor((m-D_w)/g).
  B (row i): sum_{k: p(i,k)} (r_k-1) <= n - r_i, i.e. sum_k sum_{t>=2} u(i,k,t) + sum_{t>=1} d(i,t) <= n.
     With --rows: sum_k (R_k-1) p(i,k) <= n - R_i.
  C (column w): w meets column j in at most one row, so sum_{j != w} (D_j-1) q(w,j) <= m - D_w.
  E (--rows only, row i): the rows joined to i number sum_{j in N(i)} (D_j-1) >= g R_i (they are distinct), so sum_k p(i,k) >= g R_i.
  Truncating t at TCAP drops terms from the left sides, which only weakens the constraints.
"""
import argparse, itertools
from functools import reduce
from math import gcd
from pysat.card import CardEnc, EncType
from encode_type import parse, build as base

TCAP = 7


def build(m, n, D, rowmin=0, R=None, loc=True, ball=None):
    top, cl = base(m, n, D, rowmin if R is None else 0, 'both')
    X = lambda i, j: i * n + j + 1
    # variable layout of encode_type: for each pair a<b in lexicographic order: n variables c(a,b,.) and then p(a,b)
    P = {}
    for z, (a, b) in enumerate(itertools.combinations(range(m), 2)): P[a, b] = P[b, a] = m * n + z * (n + 1) + n + 1
    if R is not None:
        assert len(R) == m and sum(R) == sum(D) and all(R[i] >= R[i + 1] for i in range(m - 1))
        cl = rebuild_rows(m, n, D, R, ball)
        top, cl = cl

    def atmost(L, b):
        nonlocal top
        if b >= len(L): return
        if b < 0: cl.append([]); return
        e = CardEnc.atmost(lits=L, bound=b, top_id=top, encoding=EncType.totalizer if b > 0 else EncType.pairwise)
        cl.extend(e.clauses); top = max(top, e.nv)

    def weighted(W, b):   # sum of weight*literal <= b
        g = reduce(gcd, (w for w, _ in W)); atmost([l for w, l in W for _ in range(w // g)], b // g)
    if not loc: return top, cl
    g = min(D) - 1
    if R is None:
        T = min(TCAP, n); d = {}
        for i in range(m):
            prev = {}
            for j in range(n):
                cur = {}
                for t in range(1, min(T, j + 1) + 1):
                    top += 1; cur[t] = top
                    if t in prev: cl.append([-prev[t], top])
                    cl.append([-X(i, j), top] if t == 1 else [-X(i, j), -prev[t - 1], top])
                prev = cur
            for t in prev: d[i, t] = prev[t]
        if g >= 1:
            for w in range(n):
                L = []
                for i in range(m):
                    for t in range(2, T + 1):
                        if t <= rowmin: L.append(X(i, w)); continue
                        top += 1; cl.append([-X(i, w), -d[i, t], top]); L.append(top)
                atmost(L, (m - D[w]) // g)
        for i in range(m):
            L = [d[i, t] for t in range(1, T + 1)]
            for k in range(m):
                if k == i: continue
                for t in range(2, T + 1):
                    if t <= rowmin: L.append(P[i, k]); continue
                    top += 1; cl.append([-P[i, k], -d[k, t], top]); L.append(top)
            atmost(L, n)
    else:
        for w in range(n):
            W = [(R[i] - 1, X(i, w)) for i in range(m) if R[i] > 1]
            if g >= 1 and W: weighted(W, (m - D[w]) // g)
        for i in range(m):
            W = [(R[k] - 1, P[i, k]) for k in range(m) if k != i and R[k] > 1]
            if W: weighted(W, n - R[i])
            need = g * R[i]
            if need > m - 1: cl.append([])
            elif need > 0:
                e = CardEnc.atleast(lits=[P[i, k] for k in range(m) if k != i], bound=need, top_id=top, encoding=EncType.totalizer)
                cl.extend(e.clauses); top = max(top, e.nv)
    q = {}
    for a, b in itertools.combinations(range(n), 2):
        top += 1; q[a, b] = q[b, a] = top
        for i in range(m): cl.append([-X(i, a), -X(i, b), top])
    for w in range(n):
        W = [(D[j] - 1, q[w, j]) for j in range(n) if j != w and D[j] > 1]
        if W: weighted(W, m - D[w])
    return top, cl


def rebuild_rows(m, n, D, R, ball=None):
    """base encoding without symmetry breaking, then class-wise lex on rows and columns, and exact row degrees"""
    top, cl = base(m, n, D, 0, 'none'); X = lambda i, j: i * n + j + 1

    def lex(a, b):
        nonlocal top
        prev = None
        for t in range(len(a)):
            pre = [] if prev is None else [-prev]
            cl.append(pre + [a[t], -b[t]])
            if t < len(a) - 1:
                top += 1
                cl.append(pre + [-a[t], -b[t], top]); cl.append(pre + [a[t], b[t], top]); prev = top
    ur = uc = frozenset()
    if ball is not None:      # see ball.py: units fix the ball, lex only among vertices outside it
        units, ur, uc = ball
        cl += [[l] for l in units]
        fr = [i for i in range(m) if i not in ur]; fc = [j for j in range(n) if j not in uc]
        for i, k in zip(fr, fr[1:]):
            if R[i] == R[k]: lex([X(i, j) for j in range(n)], [X(k, j) for j in range(n)])
        for j, k in zip(fc, fc[1:]):
            if D[j] == D[k]: lex([X(i, j) for i in range(m)], [X(i, k) for i in range(m)])
    for i in range(m - 1 if ball is None else 0):
        if R[i] == R[i + 1]: lex([X(i, j) for j in range(n)], [X(i + 1, j) for j in range(n)])
    for j in range(n - 1 if ball is None else 0):
        if D[j] == D[j + 1]: lex([X(i, j) for i in range(m)], [X(i, j + 1) for i in range(m)])
    for i in range(m):
        e = CardEnc.equals(lits=[X(i, j) for j in range(n)], bound=R[i], top_id=top, encoding=EncType.seqcounter)
        cl += e.clauses; top = max(top, e.nv)
    return top, cl


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('m', type=int); ap.add_argument('n', type=int); ap.add_argument('D'); ap.add_argument('out')
    ap.add_argument('--rowmin', type=int, default=0); ap.add_argument('--rows'); ap.add_argument('--noloc', action='store_true')
    a = ap.parse_args()
    nv, cl = build(a.m, a.n, parse(a.D), a.rowmin, parse(a.rows) if a.rows else None, not a.noloc)
    with open(a.out, 'w') as f:
        f.write('c girth8 loc m=%d n=%d D=%s rowmin=%d rows=%s loc=%s\np cnf %d %d\n' % (a.m, a.n, a.D, a.rowmin, a.rows, not a.noloc, nv, len(cl)))
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
