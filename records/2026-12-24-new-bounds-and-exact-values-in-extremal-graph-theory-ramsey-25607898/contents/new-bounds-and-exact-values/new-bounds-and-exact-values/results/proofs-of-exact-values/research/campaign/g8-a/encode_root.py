#!/usr/bin/env python3
"""Rooted CNF encoder for: 'some m x n bipartite graph of girth >= 8 (no C4, no C6)
has >= k edges'.  The proof that the family of cubes below covers every such graph is
in README.md ("Rooted encoding").  Needs only the stdlib and python-sat.

Rows are 0..m-1, columns 0..n-1, x(i,j) = i*n+j+1.
A cube is a nonincreasing tuple P = (p_0..p_{d-1}), p_j >= 0, sum P = s:
  row 0 is the root, its neighbours are columns 0..d-1, column j has degree p_j + 1,
  its other neighbours are the rows of block B_j (consecutive rows, sizes p_j),
  rows 1..s are the rows at distance 2 from the root, rows s+1.. are the others.

Usage: encode_root.py m n k P [-o out] [--rowmin a] [--colmin b] [--sub d1,d2,..]
       P like 2,2,1   (write 'x' for the empty tuple)
"""
import argparse, itertools, sys
from pysat.card import CardEnc, EncType


def build(m, n, k, P, rowmin=0, colmin=0, sub=None, maxroot=True, sb=True,
          edgesum=0, rcr=0, ball=None):
    X = lambda i, j: i * n + j + 1
    d, s = len(P), sum(P)
    assert s <= m - 1 and d <= n and list(P) == sorted(P, reverse=True)
    top = m * n
    cl = []

    def new():
        nonlocal top
        top += 1
        return top

    def card(kind, lits, b):
        nonlocal top
        c = getattr(CardEnc, kind)(lits=lits, bound=b, top_id=top, encoding=EncType.totalizer)
        cl.extend(c.clauses)
        top = max(top, c.nv)

    # --- tree layers -------------------------------------------------------
    for j in range(n):
        cl.append([X(0, j)] if j < d else [-X(0, j)])
    blocks, r = [], 1
    for j, p in enumerate(P):
        B = list(range(r, r + p)); r += p
        blocks.append(B)
        for i in range(1, m):
            cl.append([X(i, j)] if i in B else [-X(i, j)])
    # --- C4, C6 via common-neighbour variables ------------------------------
    c, p = {}, {}
    for a, b in itertools.combinations(range(m), 2):
        cs = []
        for j in range(n):
            v = c[a, b, j] = new(); cs.append(v)
            cl += [[-v, X(a, j)], [-v, X(b, j)], [v, -X(a, j), -X(b, j)]]
        for u, v in itertools.combinations(cs, 2):
            cl.append([-u, -v])
        q = p[a, b] = p[b, a] = new()
        cl.append([-q] + cs)
        cl += [[q, -v] for v in cs]
    for t in itertools.combinations(range(m), 3):
        for e in t:
            a, b = [y for y in t if y != e]
            for j in range(n):
                cl.append([-c[a, b, j], -p[a, e], -p[b, e], X(e, j)])
    # --- minimum degrees (deletion lemma) -----------------------------------
    for lines, dd in (([[X(i, j) for j in range(n)] for i in range(m)], rowmin),
                      ([[X(i, j) for i in range(m)] for j in range(n)], colmin)):
        for ls in lines if dd > 0 else ():
            card('atleast', ls, dd)
    # --- root maximises the number of rows at distance 2 ---------------------
    if maxroot:
        for i in range(1, m):
            if s < m - 1:
                card('atmost', [p[i, b] for b in range(m) if b != i], s)
    # --- symmetry breaking ---------------------------------------------------
    def lex_geq(a, b):
        prev = []
        for t in range(len(a)):
            cl.append(prev + [a[t], -b[t]])
            if t < len(a) - 1:
                e = new()
                cl.append(prev + [-a[t], -b[t], e])
                cl.append(prev + [a[t], b[t], e])
                prev = [-e]
    # exact unary counters for the distance-2 rows (columns >= d), capped
    cap = 7
    cnt = {}
    for i in range(1, s + 1):
        row = []
        for j in range(d, n):
            nr = [new() for _ in range(cap)]
            for t in range(cap):
                # nr[t] <-> (count over prefix incl. j) >= t+1
                old = row[t] if row else None
                oldm = (row[t - 1] if row else None) if t else True
                x = X(i, j)
                if old is not None: cl.append([-old, nr[t]])
                if oldm is True: cl.append([-x, nr[t]])
                elif oldm is not None: cl.append([-x, -oldm, nr[t]])
                cl.append([-nr[t], x] + ([old] if old is not None else []))
                if oldm is None: cl.append([-nr[t]] + ([old] if old is not None else []))
                elif oldm is not True:
                    cl.append([-nr[t], oldm] + ([old] if old is not None else []))
            row = nr
        cnt[i] = row
    if sb:
        for j in range(d, n - 1):
            lex_geq([X(i, j) for i in range(1, m)], [X(i, j + 1) for i in range(1, m)])
        for i in range(s + 1, m - 1):
            lex_geq([X(i, j) for j in range(d, n)], [X(i + 1, j) for j in range(d, n)])
        for B in blocks:
            for u, v in zip(B, B[1:]):
                cl += [[-cnt[v][t], cnt[u][t]] for t in range(cap)] if d < n else []
        for j in range(d - 1):
            if P[j] == P[j + 1] and P[j] > 0 and d < n:
                u, v = blocks[j][0], blocks[j + 1][0]
                cl += [[-cnt[v][t], cnt[u][t]] for t in range(cap)]
    if sub:   # sub-cube: row i has q non-parent neighbours (q >= cap means ">= cap")
        for i, q in enumerate(sub, 1):
            if q > 0: cl.append([cnt[i][min(q, cap) - 1]])
            if q < cap: cl.append([-cnt[i][q]])
    # --- extra deletion constraints (README, "Neighbourhood bounds") ----------
    if edgesum or rcr or ball:
        def unary(lits, cap):
            """two-sided totalizer: out[t] <-> at least t+1 of lits, t < cap"""
            if len(lits) == 1: return list(lits)
            h = len(lits) // 2
            A, B = unary(lits[:h], cap), unary(lits[h:], cap)
            o = [new() for _ in range(min(cap, len(lits)))]
            ge = lambda Z, t, size: True if t <= 0 else (False if t > size else Z[t - 1])
            for i in range(len(A) + 1):
                for j in range(len(B) + 1):
                    # A >= i and B >= j  ->  o >= i+j   (capped)
                    if i + j > 0:
                        cl.append(([-A[i - 1]] if i else []) + ([-B[j - 1]] if j else []) + [o[min(i + j, len(o)) - 1]])
                    # A <= i and B <= j  ->  o <= i+j ; an operand at its cap has no upper bound
                    if i + j < len(o) and (i < len(A) or i == h) and (j < len(B) or j == len(lits) - h):
                        cl.append(([A[i]] if i < len(A) else []) + ([B[j]] if j < len(B) else []) + [-o[i + j]])
            return o
        CAP = 9
        dr = [unary([X(i, j) for j in range(n)], CAP) for i in range(m)]
        dc = [unary([X(i, j) for i in range(m)], CAP) for j in range(n)]
        for D in dr + dc:
            for a, b in zip(D, D[1:]): cl.append([-b, a])
        ge = lambda D, t: [] if t > len(D) else [D[t - 1]]      # literal 'degree >= t' (t >= 1)
        if edgesum:
            assert edgesum <= CAP
            for i in range(m):
                for j in range(n):          # x -> not (deg_i <= t and deg_j <= edgesum-1-t)
                    for t in range(1, edgesum - 1):
                        cl.append([-X(i, j)] + ge(dr[i], t + 1) + ge(dc[j], edgesum - t))
        if rcr:
            assert rcr <= CAP + 2
            for (a, b, j), v in c.items():  # c -> not (deg_j <= u, deg_a <= t, deg_b <= rcr-1-u-t)
                for u in range(2, rcr - 2):
                    for t in range(1, rcr - 1 - u):
                        cl.append([-v] + ge(dc[j], u + 1) + ge(dr[a], t + 1) + ge(dr[b], rcr - u - t))
        for t, v in (ball or {}).items():   # deg_i = t -> |D2(i)| >= v
            assert t < CAP
            if v <= 0: continue
            for i in range(m):
                q = unary([p[i, b] for b in range(m) if b != i], m) if (i, 'q') not in cnt else cnt[i, 'q']
                cnt[i, 'q'] = q
                cl.append(([-dr[i][t - 1]] if t else []) + ge(dr[i], t + 1) + ge(q, v))
    # --- edges ----------------------------------------------------------------
    card('atleast', [X(i, j) for i in range(m) for j in range(n)], k)
    return top, cl


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('m', type=int); ap.add_argument('n', type=int); ap.add_argument('k', type=int)
    ap.add_argument('P')
    ap.add_argument('-o', '--out', default='/dev/stdout')
    ap.add_argument('--rowmin', type=int, default=0); ap.add_argument('--colmin', type=int, default=0)
    ap.add_argument('--sub', default='')
    ap.add_argument('--edgesum', type=int, default=0); ap.add_argument('--rcr', type=int, default=0)
    ap.add_argument('--ball', default='', help='t:v,... : a row of degree t has >= v rows at distance 2')
    a = ap.parse_args()
    ball = dict(tuple(map(int, q.split(':'))) for q in a.ball.split(',')) if a.ball else None
    P = () if a.P == 'x' else tuple(map(int, a.P.split(',')))
    sub = [int(t) for t in a.sub.split(',')] if a.sub else None
    nv, cl = build(a.m, a.n, a.k, P, a.rowmin, a.colmin, sub,
                   edgesum=a.edgesum, rcr=a.rcr, ball=ball)
    with open(a.out, 'w') as f:
        f.write('p cnf %d %d\n' % (nv, len(cl)))
        f.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))


if __name__ == '__main__':
    main()
