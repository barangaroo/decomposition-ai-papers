#!/usr/bin/env python3
"""CNF encoder: does an m x n bipartite graph with no C4 and no C6 (girth >= 8)
have at least k edges?

Standalone: needs only the Python standard library and python-sat (pysat).

Variables
  x(i,j) = i*n + j + 1   (0 <= i < m rows, 0 <= j < n columns) means that
  row-vertex i is adjacent to column-vertex j.  Auxiliary variables follow.

Constraints
  C4 : for rows i1<i2 and columns j1<j2:  NOT(x[i1][j1] & x[i1][j2] & x[i2][j1] & x[i2][j2])
  C6 : for rows r1<r2<r3 and every ORDERED triple (j1,j2,j3) of distinct columns,
       NOT(x[r1][j1] & x[r2][j1] & x[r2][j2] & x[r3][j2] & x[r3][j3] & x[r1][j3]).
       (column j1 joins r1,r2; j2 joins r2,r3; j3 joins r3,r1.  The 3! orderings
       give the 6 distinct Hamiltonian cycles of K_{3,3} on those rows/columns,
       so every 6-cycle of K_{m,n} is forbidden exactly once.)
  card: sum x >= k   (pysat CardEnc, default totalizer)
  symmetry breaking (default 'doublelex'): rows are lexicographically
       NON-INCREASING (row i >=lex row i+1, column 0 most significant) AND
       columns are lexicographically NON-INCREASING (column j >=lex column j+1,
       row 0 most significant).

Soundness of doublelex (every isomorphism class contains such a matrix):
  read the matrix row-major as a binary string S (x[0][0] first, most
  significant).  If two rows i<i' have row i' >lex row i, swapping them makes
  S strictly larger (rows before i unchanged, row i grows).  If two columns
  j<j' have column j' >lex column j, let r be the first row where they differ
  (so x[r][j]=0, x[r][j']=1); swapping the columns leaves rows < r unchanged
  and makes row r strictly larger, so S strictly increases.  S takes finitely
  many values, so repeatedly swapping out-of-order adjacent rows/columns
  terminates, at a matrix whose rows and columns are both non-increasing.
  Row/column permutations are graph isomorphisms preserving the sides, edge
  count and girth, so the restricted CNF is satisfiable iff the unrestricted
  one is.  (This is the standard double-lex argument of Lubiw 1987 /
  Flener et al. 2002.)  The lex encoding below is satisfied by every
  lex-ordered matrix (set e_k = "prefix of length k equal"), and forces lex
  order on every model, so it is an exact encoding of the ordering.

Optional --rowmin a / --colmin b add "every row has degree >= a" / "every column
has degree >= b".  These are NOT implied by the problem; they are used only with
the deletion lemma: if ex(m-1,n) <= U is already certified, then in any graph with
e >= k edges every row has degree >= e - U >= k - U (delete it).  Same for columns.

Usage
  encode.py m n k [-o out.cnf] [--sb doublelex|rowlex|none] [--rowmin a] [--colmin b]
                  [--card totalizer|seqcounter|kmtotalizer|sortnetwrk|cardnetwrk]
"""
import argparse
import itertools
import sys

from pysat.card import CardEnc, EncType


def cycle_clauses(m, n):
    """C4 then C6 clauses (generator, so large instances need little memory)."""
    X = lambda i, j: i * n + j + 1
    # C4
    for i1, i2 in itertools.combinations(range(m), 2):
        for j1, j2 in itertools.combinations(range(n), 2):
            yield [-X(i1, j1), -X(i1, j2), -X(i2, j1), -X(i2, j2)]
    # C6
    for r1, r2, r3 in itertools.combinations(range(m), 3):
        for j1, j2, j3 in itertools.permutations(range(n), 3):
            yield [-X(r1, j1), -X(r2, j1), -X(r2, j2),
                   -X(r3, j2), -X(r3, j3), -X(r1, j3)]


def n_cycle_clauses(m, n):
    c2 = lambda x: x * (x - 1) // 2
    c3 = lambda x: x * (x - 1) * (x - 2) // 6
    return c2(m) * c2(n) + c3(m) * n * (n - 1) * (n - 2)


def build(m, n, k, sb="doublelex", card="totalizer", rowmin=0, colmin=0):
    top, rest = build_rest(m, n, k, sb, card, rowmin, colmin)
    return top, list(cycle_clauses(m, n)) + rest


def build_rest(m, n, k, sb="doublelex", card="totalizer", rowmin=0, colmin=0):
    """Symmetry-breaking, min-degree and cardinality clauses (they follow the
    cycle clauses in the CNF; auxiliary variables start at m*n+1)."""
    X = lambda i, j: i * n + j + 1
    clauses = []
    top = m * n

    def lex_geq(a, b):
        """vector a >=lex vector b (index 0 most significant)."""
        nonlocal top
        L = len(a)
        e = []  # e[t] true => a[0..t-1] == b[0..t-1] (e[0] is implicit true)
        for t in range(L):
            if t == 0:
                eprev = None
            else:
                eprev = e[t - 1]
            pre = [] if eprev is None else [-eprev]
            # prefix equal -> a[t] >= b[t]
            clauses.append(pre + [a[t], -b[t]])
            if t < L - 1:
                top += 1
                et = top
                e.append(et)
                # prefix equal & a[t]==b[t] -> e(t+1)
                clauses.append(pre + [-a[t], -b[t], et])
                clauses.append(pre + [a[t], b[t], et])

    if sb in ("doublelex", "rowlex"):
        for i in range(m - 1):
            lex_geq([X(i, j) for j in range(n)], [X(i + 1, j) for j in range(n)])
    if sb == "doublelex":
        for j in range(n - 1):
            lex_geq([X(i, j) for i in range(m)], [X(i, j + 1) for i in range(m)])

    enc = getattr(EncType, card)
    # optional minimum degrees (only used with an external justification, see README)
    for lines, d in (([[X(i, j) for j in range(n)] for i in range(m)], rowmin),
                     ([[X(i, j) for i in range(m)] for j in range(n)], colmin)):
        if d <= 0:
            continue
        for ls in lines:
            if d == 1:
                clauses.append(list(ls))
                continue
            c = CardEnc.atleast(lits=ls, bound=d, top_id=top, encoding=enc)
            clauses.extend(c.clauses)
            top = max(top, c.nv)

    lits = [X(i, j) for i in range(m) for j in range(n)]
    cnf = CardEnc.atleast(lits=lits, bound=k, top_id=top, encoding=enc)
    clauses.extend(cnf.clauses)
    top = max(top, cnf.nv)
    return top, clauses


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("m", type=int)
    ap.add_argument("n", type=int)
    ap.add_argument("k", type=int, help="require at least k edges")
    ap.add_argument("-o", "--out", default="-")
    ap.add_argument("--sb", default="doublelex", choices=["doublelex", "rowlex", "none"])
    ap.add_argument("--card", default="totalizer")
    ap.add_argument("--rowmin", type=int, default=0, help="every row has degree >= this")
    ap.add_argument("--colmin", type=int, default=0, help="every column has degree >= this")
    a = ap.parse_args()
    nv, rest = build_rest(a.m, a.n, a.k, a.sb, a.card, a.rowmin, a.colmin)
    f = sys.stdout if a.out == "-" else open(a.out, "w")
    f.write("c girth>=8 bipartite m=%d n=%d atleast=%d sb=%s card=%s\n"
            % (a.m, a.n, a.k, a.sb, a.card))
    if a.rowmin or a.colmin:
        f.write("c min row degree %d, min column degree %d\n" % (a.rowmin, a.colmin))
    f.write("p cnf %d %d\n" % (nv, n_cycle_clauses(a.m, a.n) + len(rest)))
    for c in itertools.chain(cycle_clauses(a.m, a.n), rest):
        f.write(" ".join(map(str, c)) + " 0\n")
    if f is not sys.stdout:
        f.close()


if __name__ == "__main__":
    main()
