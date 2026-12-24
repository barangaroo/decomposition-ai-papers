#!/usr/bin/env python3
"""Independent referee encoder (written from scratch, no pysat).

usage: referee_encode.py m n E fam out.cnf [rowdeg coldeg] [--nolex]

Satisfiable iff there is an m x n 0/1 matrix X with
  * no 2x2 all-ones submatrix (C4 in the bipartite incidence graph);
  * if fam == 46: also no 6-cycle in the bipartite incidence graph;
  * at least E ones;
  * (unless --nolex) rows lexicographically non-increasing (column 0 most
    significant) and columns lexicographically non-increasing (row 0 most
    significant);
  * every row sum >= rowdeg and every column sum >= coldeg.
Cardinality: Sinz sequential counter for "at most N-k of the negations".
Lex: fully defined prefix-equality variables.
"""
import sys
from itertools import combinations, permutations


class F:
    def __init__(self):
        self.nv = 0
        self.cl = []

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, c):
        self.cl.append(list(c))

    def at_most(self, lits, K):
        """Sinz LTseq: at most K of lits are true."""
        N = len(lits)
        if K >= N:
            return
        if K < 0:
            self.add([])
            return
        if K == 0:
            for y in lits:
                self.add([-y])
            return
        s = [[self.new() for _ in range(K)] for _ in range(N - 1)]
        self.add([-lits[0], s[0][0]])
        for j in range(1, K):
            self.add([-s[0][j]])
        for i in range(1, N - 1):
            y = lits[i]
            self.add([-y, s[i][0]])
            self.add([-s[i - 1][0], s[i][0]])
            for j in range(1, K):
                self.add([-y, -s[i - 1][j - 1], s[i][j]])
                self.add([-s[i - 1][j], s[i][j]])
            self.add([-y, -s[i - 1][K - 1]])
        self.add([-lits[N - 1], -s[N - 2][K - 1]])

    def at_least(self, lits, k):
        if k <= 0:
            return
        self.at_most([-l for l in lits], len(lits) - k)

    def lex_geq(self, a, b):
        """a >=lex b, index 0 most significant."""
        prev = None  # literal: prefix a[0..t) == b[0..t)  (None = true)
        for t in range(len(a)):
            g = [] if prev is None else [-prev]
            self.add(g + [a[t], -b[t]])          # prefix equal -> a_t >= b_t
            if t == len(a) - 1:
                break
            e = self.new()                        # e <-> prev & (a_t == b_t)
            if prev is not None:
                self.add([-e, prev])
            self.add([-e, -a[t], b[t]])
            self.add([-e, a[t], -b[t]])
            self.add(g + [-a[t], -b[t], e])
            self.add(g + [a[t], b[t], e])
            prev = e


def six_cycles(m, n):
    """All 6-cycles of K_{m,n} as sets of (row,col) cells, deduplicated."""
    seen = set()
    for R in combinations(range(m), 3):
        for C in combinations(range(n), 3):
            # cycle r_a - c_x - r_b - c_y - r_c - c_z - r_a ; fix R order, permute columns
            for cx, cy, cz in permutations(C):
                ra, rb, rc = R
                cyc = frozenset([(ra, cx), (rb, cx), (rb, cy), (rc, cy), (rc, cz), (ra, cz)])
                if len(cyc) == 6:
                    seen.add(cyc)
    return seen


def build(m, n, E, fam, rowdeg=0, coldeg=0, lex=True):
    f = F()
    X = [[f.new() for _ in range(n)] for _ in range(m)]
    for i, k in combinations(range(m), 2):
        for j, l in combinations(range(n), 2):
            f.add([-X[i][j], -X[i][l], -X[k][j], -X[k][l]])
    if fam == '46':
        for cyc in six_cycles(m, n):
            f.add([-X[i][j] for i, j in sorted(cyc)])
    if lex:
        for i in range(m - 1):
            f.lex_geq(X[i], X[i + 1])
        cols = [[X[i][j] for i in range(m)] for j in range(n)]
        for j in range(n - 1):
            f.lex_geq(cols[j], cols[j + 1])
    for i in range(m):
        f.at_least(X[i], rowdeg)
    for j in range(n):
        f.at_least([X[i][j] for i in range(m)], coldeg)
    f.at_least([X[i][j] for i in range(m) for j in range(n)], E)
    return f, X


def write(f, path):
    with open(path, 'w') as o:
        o.write(f'p cnf {f.nv} {len(f.cl)}\n')
        for c in f.cl:
            o.write(' '.join(map(str, c)) + ' 0\n')


if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    lex = '--nolex' not in sys.argv
    m, n, E, fam, out = int(args[0]), int(args[1]), int(args[2]), args[3], args[4]
    rd = int(args[5]) if len(args) > 5 else 0
    cd = int(args[6]) if len(args) > 6 else 0
    f, _ = build(m, n, E, fam, rd, cd, lex)
    write(f, out)
    print(out, f.nv, len(f.cl))
