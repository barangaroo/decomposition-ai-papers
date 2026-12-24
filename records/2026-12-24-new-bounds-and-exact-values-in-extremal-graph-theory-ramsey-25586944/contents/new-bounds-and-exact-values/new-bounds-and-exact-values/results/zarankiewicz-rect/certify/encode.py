#!/usr/bin/env python3
"""CNF encoder for the Zarankiewicz problem z(m,n;2,2) (bipartite C4-free).

Usage:  python3 encode.py M N K out.cnf [--symm dlex|rowlex|none] [--card totalizer|seqcounter]

The CNF is satisfiable iff there is an M x N 0/1 matrix with at least K ones
and no 2x2 all-ones submatrix (= a C4-free bipartite graph with sides M, N and
>= K edges), subject to the symmetry-breaking constraints below, which are
sound (see README.md): every 0/1 matrix can be permuted so that rows AND
columns are both lexicographically non-increasing ("dlex").

Variables: x[i][j] = i*N + j + 1 (i < M rows, j < N columns).
Only stdlib + python-sat (pysat.card) are used.
"""
import sys, argparse
from itertools import combinations
from pysat.card import CardEnc, EncType


def var(i, j, N):
    return i * N + j + 1


def lex_geq(a, b, top, clauses):
    """Constrain vector a >=lex b (a, b lists of literals, index 0 most significant).
    e_k means 'a[0..k-1] == b[0..k-1]' (only the direction needed is enforced:
    e_k is forced true when the prefix is equal; e_0 is true).
    Clauses:  e_k -> (a_k or not b_k);  e_k & not a_k -> e_{k+1};  e_k & b_k -> e_{k+1}.
    Any pair with a >=lex b satisfies these with e_k := [prefix equal]."""
    L = len(a)
    e = None  # None means 'true' (e_0)
    for k in range(L):
        pre = [] if e is None else [-e]
        clauses.append(pre + [a[k], -b[k]])
        if k == L - 1:
            break
        top += 1
        en = top
        clauses.append(pre + [a[k], en])
        clauses.append(pre + [-b[k], en])
        e = en
    return top


def encode(M, N, K, symm='dlex', card='totalizer'):
    clauses = []
    nx = M * N
    # no 2x2 all-ones submatrix
    for i1, i2 in combinations(range(M), 2):
        for j1, j2 in combinations(range(N), 2):
            clauses.append([-var(i1, j1, N), -var(i1, j2, N), -var(i2, j1, N), -var(i2, j2, N)])
    top = nx
    # symmetry breaking
    if symm in ('dlex', 'rowlex'):
        for i in range(M - 1):
            top = lex_geq([var(i, j, N) for j in range(N)], [var(i + 1, j, N) for j in range(N)], top, clauses)
    if symm == 'dlex':
        for j in range(N - 1):
            top = lex_geq([var(i, j, N) for i in range(M)], [var(i, j + 1, N) for i in range(M)], top, clauses)
    # cardinality: sum x >= K
    et = {'totalizer': EncType.totalizer, 'seqcounter': EncType.seqcounter}[card]
    cnf = CardEnc.atleast(lits=list(range(1, nx + 1)), bound=K, top_id=top, encoding=et)
    clauses.extend(cnf.clauses)
    top = max(top, cnf.nv)
    return top, clauses


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('M', type=int); ap.add_argument('N', type=int); ap.add_argument('K', type=int)
    ap.add_argument('out')
    ap.add_argument('--symm', default='dlex', choices=['dlex', 'rowlex', 'none'])
    ap.add_argument('--card', default='totalizer', choices=['totalizer', 'seqcounter'])
    a = ap.parse_args()
    nv, cls = encode(a.M, a.N, a.K, a.symm, a.card)
    with open(a.out, 'w') as f:
        f.write(f'c zarankiewicz z({a.M},{a.N};2,2) >= {a.K}? symm={a.symm} card={a.card}\n')
        f.write(f'c x[i][j] = i*{a.N}+j+1\n')
        f.write(f'p cnf {nv} {len(cls)}\n')
        for c in cls:
            f.write(' '.join(map(str, c)) + ' 0\n')


if __name__ == '__main__':
    main()
