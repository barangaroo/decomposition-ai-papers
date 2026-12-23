#!/usr/bin/env python3
"""Independent CNF encoder for: exists an m x n 0/1 matrix X with no 3x4 all-ones
submatrix (3 rows x 4 columns) and sum(X) >= k (or == k with --exact).

Variables x[r][c] = r*n + c + 1.
K34-free (gadget 'direct'): for each 3-set R of rows and 4-set C of columns, clause
   OR_{r in R, c in C} -x[r][c].
K34-free (gadget 'aux'): for each 4-set C of columns and row r, y_{C,r} <- AND_{c in C} x[r][c]
   (one clause), and AtMost2 over y_{C,0..m-1} (sequential counter, Sinz).
Symmetry (all justified in NOTE.md):
  'none'
  'dlex'   : rows lex non-increasing AND columns lex non-increasing (double-lex)
  'rdlex'  : row degrees non-increasing; equal-degree adjacent rows lex non-increasing;
             columns lex non-increasing (row 0 most significant)
Extra options:
  --rowmin v  : every row degree >= v   (justified separately, e.g. from z(m-1,n) bound)
  --d0 v      : first row degree == v  (only meaningful with rdlex; used for case splits)
  --rowdegs a,b,..: exact row degree profile (with rdlex, for case splits)
"""
import itertools, sys, argparse
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

class Enc:
    def __init__(s, nv0):
        s.top = nv0; s.cls = []
    def new(s):
        s.top += 1; return s.top
    def add(s, c): s.cls.append(list(c))

def unary_counter(E, xs):
    """Return u[0..len(xs)] with u[j] <-> (sum xs >= j); u[0] is a true literal.
    Full-equivalence sequential counter."""
    T = E.new(); E.add([T])
    F = -T
    prev = [T] + [F]*len(xs)   # counts over empty prefix
    for i, x in enumerate(xs):
        cur = [T]
        for j in range(1, i+2):
            s = E.new()
            a, b = prev[j], prev[j-1]  # sum_{<i} >= j, sum_{<i} >= j-1
            # s <-> a or (b and x)
            E.add([-a, s]); E.add([-b, -x, s])
            E.add([-s, a, b]); E.add([-s, a, x])
            cur.append(s)
        cur += [F]*(len(xs)-i-1)
        prev = cur
    return prev

def lex_ge(E, A, B, cond=None):
    """A >=lex B (index 0 most significant). If cond given, only enforced when cond true."""
    L = len(A)
    act = [E.new() for _ in range(L)]
    E.add([act[0]] if cond is None else [-cond, act[0]])
    for i in range(L):
        E.add([-act[i], A[i], -B[i]])
        if i+1 < L:
            E.add([-act[i], -A[i], -B[i], act[i+1]])
            E.add([-act[i], A[i], B[i], act[i+1]])

def build(m, n, k, gadget='aux', symm='rdlex', exact=False, rowmin=0, d0=None, rowdegs=None, card='totalizer', overlap=None):
    x = [[r*n + c + 1 for c in range(n)] for r in range(m)]
    E = Enc(m*n)
    if gadget == 'direct':
        for R in itertools.combinations(range(m), 3):
            for C in itertools.combinations(range(n), 4):
                E.add([-x[r][c] for r in R for c in C])
    else:
        for C in itertools.combinations(range(n), 4):
            ys = []
            for r in range(m):
                y = E.new(); ys.append(y)
                E.add([-x[r][c] for c in C] + [y])
            # Sinz sequential counter AtMost2 over ys
            pool = IDPool(start_from=E.top+1)
            enc = CardEnc.atmost(ys, bound=2, vpool=pool, encoding=EncType.seqcounter)
            E.top = max(E.top, pool.top)
            for cl in enc.clauses: E.add(cl)
    allx = [v for row in x for v in row]
    pool = IDPool(start_from=E.top+1)
    et = {'totalizer': EncType.totalizer, 'seqcounter': EncType.seqcounter, 'mtotalizer': EncType.mtotalizer}[card]
    enc = (CardEnc.equals if exact else CardEnc.atleast)(allx, bound=k, vpool=pool, encoding=et)
    E.top = max(E.top, pool.top)
    for cl in enc.clauses: E.add(cl)
    cols = [[x[r][c] for r in range(m)] for c in range(n)]
    need_u = symm == 'rdlex' or rowmin or d0 is not None or rowdegs
    U = [unary_counter(E, x[r]) for r in range(m)] if need_u else None
    if symm == 'dlex':
        for r in range(m-1): lex_ge(E, x[r], x[r+1])
        for c in range(n-1): lex_ge(E, cols[c], cols[c+1])
    elif symm == 'rdlex':
        for r in range(m-1):
            for j in range(1, n+1): E.add([-U[r+1][j], U[r][j]])   # d_r >= d_{r+1}
            # e_r forced true when d_r == d_{r+1}
            e = E.new(); gs = []
            for j in range(1, n+1):
                g = E.new(); gs.append(g)
                E.add([-g, U[r][j]]); E.add([-g, -U[r+1][j]])
            E.add([e] + gs)
            lex_ge(E, x[r], x[r+1], cond=e)
        for c in range(n-1): lex_ge(E, cols[c], cols[c+1])
    if rowmin:
        for r in range(m): E.add([U[r][rowmin]])
    if d0 is not None:
        E.add([U[0][d0]])
        if d0 < n: E.add([-U[0][d0+1]])
    if rowdegs:
        for r, d in enumerate(rowdegs):
            if d > 0: E.add([U[r][d]])
            if d < n: E.add([-U[r][d+1]])
    if overlap is not None:
        # |row0 AND row1| == overlap ; z_c <-> x0c & x1c (full equivalence)
        zs = []
        for c in range(n):
            z = E.new(); zs.append(z)
            E.add([-z, x[0][c]]); E.add([-z, x[1][c]]); E.add([z, -x[0][c], -x[1][c]])
        pool = IDPool(start_from=E.top+1)
        enc = CardEnc.equals(zs, bound=overlap, vpool=pool, encoding=EncType.totalizer)
        E.top = max(E.top, pool.top)
        for cl in enc.clauses: E.add(cl)
    return E, x

def write(E, f):
    with open(f, 'w') as o:
        o.write(f"p cnf {E.top} {len(E.cls)}\n")
        for c in E.cls: o.write(' '.join(map(str, c)) + ' 0\n')

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('m', type=int); ap.add_argument('n', type=int); ap.add_argument('k', type=int)
    ap.add_argument('out')
    ap.add_argument('--gadget', default='aux'); ap.add_argument('--symm', default='rdlex')
    ap.add_argument('--exact', action='store_true'); ap.add_argument('--rowmin', type=int, default=0)
    ap.add_argument('--d0', type=int); ap.add_argument('--rowdegs')
    ap.add_argument('--card', default='totalizer'); ap.add_argument('--overlap', type=int)
    a = ap.parse_args()
    rd = list(map(int, a.rowdegs.split(','))) if a.rowdegs else None
    E, x = build(a.m, a.n, a.k, a.gadget, a.symm, a.exact, a.rowmin, a.d0, rd, a.card, a.overlap)
    write(E, a.out)
    print(f"wrote {a.out}: vars={E.top} clauses={len(E.cls)}")
