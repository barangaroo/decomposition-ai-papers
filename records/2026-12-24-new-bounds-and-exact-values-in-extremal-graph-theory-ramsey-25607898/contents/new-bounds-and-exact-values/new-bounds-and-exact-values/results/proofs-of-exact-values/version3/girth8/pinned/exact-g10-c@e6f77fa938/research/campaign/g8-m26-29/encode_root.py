#!/usr/bin/env python3
"""CNF for one case of shapes.py: M x N 0/1 matrix (rows, columns), bipartite girth >= 8, exactly E ones,
column 0 (the root) with a prescribed radius-3 ball and all other column sizes prescribed.  Proofs: README.md.

Shape: one block per row of the root, listing the sizes of the further columns through that row, in
base-36 digits, e.g. 443/433/43.  Sizes: sizes of the columns not meeting the root ('-' if none).
Usage: encode_root.py M N E r2 c2 SHAPE SIZES out.cnf [COUNTS]   (COUNTS like 1.2: sub-case of Lemma 6)
Variables: x(a,j) = a*N+j+1; c(a,b,j) <-> x(a,j)&x(b,j); p(a,b) <-> OR_j c(a,b,j)  (as in g8-b's encoder).
"""
import functools
import itertools
import sys
from pysat.card import CardEnc, EncType
from shapes import show, wt


def parse(s):
    return tuple(tuple(int(ch, 36) for ch in t) for t in s.split('/'))


class Enc:
    def __init__(self, nv=0):
        self.nv, self.cl = nv, []

    def new(self):
        self.nv += 1
        return self.nv

    def card(self, kind, lits, k):
        if kind == 'atleast' and k <= 0 or kind == 'atmost' and k >= len(lits):
            return
        if kind != 'atmost' and k > len(lits):
            self.cl.append([])
            return
        c = getattr(CardEnc, kind)(lits=lits, bound=k, top_id=self.nv, encoding=EncType.seqcounter)
        self.nv = max(self.nv, c.nv)
        self.cl += c.clauses

    def lex(self, a, b):                       # a >=lex b
        prev = None
        for t in range(len(a)):
            pre = [] if prev is None else [-prev]
            self.cl.append(pre + [a[t], -b[t]])
            if t < len(a) - 1:
                e = self.new()
                self.cl += [pre + [-a[t], -b[t], e], pre + [a[t], b[t], e]]
                prev = e


@functools.lru_cache(2)
def girth_part(m, n):
    """(clauses, number of variables, p) of the girth >= 8 constraints; x(a,j) = a*n+j+1"""
    x = lambda a, j: a * n + j + 1
    enc = Enc(m * n)
    cl, C, P = enc.cl, {}, {}
    for a, b in itertools.combinations(range(m), 2):
        p = P[a, b] = P[b, a] = enc.new()
        cs = [enc.new() for _ in range(n)]
        for j, c in enumerate(cs):
            C[a, b, j] = c
            cl += [[-c, x(a, j)], [-c, x(b, j)], [c, -x(a, j), -x(b, j)], [-c, p]]
        cl.append([-p] + cs)
        for c, d in itertools.combinations(cs, 2):
            cl.append([-c, -d])
    for t in itertools.combinations(range(m), 3):
        for w in t:
            u, v = [z for z in t if z != w]
            for j in range(n):
                cl.append([-C[u, v, j], -P[u, w], -P[v, w], x(w, j)])
    return cl, enc.nv, P


def dimacs(cl):
    return ''.join(' '.join(map(str, c + [0])) + '\n' for c in cl)


@functools.lru_cache(2)
def girth_text(m, n):
    return dimacs(girth_part(m, n)[0])


def layout(shape):
    """columns meeting the root {j: set of rows}, leaves of each child column, #labelled rows, first free column"""
    k0 = len(shape)
    cols, leaves, r, j = {0: set(range(k0))}, [], k0, 1
    for i, t in enumerate(shape):
        for k in t:
            leaves.append(list(range(r, r + k - 1)))
            cols[j] = {i} | set(leaves[-1])
            r += k - 1
            j += 1
    return cols, leaves, r, j


def at_least(enc, vec, top):
    """literals ge[t], t = 1..top, implied by "at least t of vec are true" (one direction)"""
    prev = [None] * (top + 1)
    for v in vec:
        cur = [None]
        for t in range(1, top + 1):
            y = enc.new()
            if prev[t]:
                enc.cl.append([-prev[t], y])
            if t == 1:
                enc.cl.append([-v, y])
            elif prev[t - 1]:
                enc.cl.append([-v, -prev[t - 1], y])
            cur.append(y)
        prev = cur
    return prev


def weighted(enc, terms, bound):
    """sum of weight over true literals <= bound (weights are repeated through fresh implied copies)"""
    lits = []
    for y, k in terms:
        if k > bound:
            enc.cl.append([-y])
            continue
        lits.append(y)
        for _ in range(k - 1):
            z = enc.new()
            enc.cl.append([-y, z])
            lits.append(z)
    if len(lits) > bound:
        c = CardEnc.atmost(lits=lits, bound=bound, top_id=enc.nv, encoding=EncType.seqcounter)
        enc.nv = max(enc.nv, c.nv)
        enc.cl += c.clauses


def build(m, n, E, r2, c2, shape, sizes, order=True):
    """clauses besides girth_part(m,n); returns (Enc, x)"""
    _, nv, P = girth_part(m, n)
    enc = Enc(nv)
    cl = enc.cl
    x = [[a * n + j + 1 for j in range(n)] for a in range(m)]
    cols, leaves, used, free = layout(shape)
    k0, w0 = len(shape), wt(shape)
    size = [len(cols[j]) for j in range(free)] + list(sizes)
    assert used <= m and len(size) == n and sum(size) == E and list(sizes) == sorted(sizes, reverse=True)
    # columns meeting the root are fixed; the others avoid the root and have their prescribed sizes
    for j, rows in cols.items():
        for a in range(m):
            cl.append([x[a][j] if a in rows else -x[a][j]])
    for i in range(k0):
        for j in range(free, n):
            cl.append([-x[i][j]])
    for j in range(free, n):
        enc.card('equals', [x[a][j] for a in range(k0, m)], size[j])
    # rows: degree >= 3, except at most `spare` rows of degree 2 (flag f); degree <= kr
    spare = r2 - sum(len(t) == 1 for t in shape)
    kr = (n + 2 * c2 + r2) // 5
    assert spare in (0, 1)
    flags = []
    for a in range(k0, m):
        if spare:
            f = enc.new()
            flags.append(f)
            enc.card('atleast', x[a], 2)
            enc.card('atleast', x[a] + [f], 3)
        else:
            enc.card('atleast', x[a], 3)
        enc.card('atmost', x[a], kr)
    for f, g in itertools.combinations(flags, 2):
        cl.append([-f, -g])
    # w(c) <= cap, counted over the columns met: q(c,j) is implied by "c and j share a row"
    q = {}
    for c, j in itertools.combinations(range(n), 2):
        v = q[c, j] = q[j, c] = enc.new()
        for a in range(m):
            cl.append([-x[a][c], -x[a][j], v])
    for c in range(1, n):
        cap = min(m - size[c], w0 if size[c] >= k0 else w0 - 1)
        weighted(enc, [(q[c, j], size[j] - 1) for j in range(n) if j != c], cap)
    # rows: d_a + sum over the rows b sharing a column with a of (d_b - 1) <= n
    ge = [at_least(enc, x[a], kr) for a in range(m)]
    for a in range(m):
        lits = [(ge[a][t], 1) for t in range(1, kr + 1)]
        for b in range(m):
            if b != a:
                for t in range(2, kr + 1):
                    v = enc.new()
                    cl.append([-P[a, b], -ge[b][t], v])
                    lits.append((v, 1))
        weighted(enc, lits, n)
    if order:      # the free part (all rows x free columns, read row by row) is lexicographically largest
        part = lambda rows: [x[a][j] for a in rows for j in range(free, n)]
        if free < n:
            for cls in leaves + [list(range(used, m))]:      # rows with the same parent column; other rows
                for a, b in zip(cls, cls[1:]):
                    enc.lex(part([a]), part([b]))
            c, blocks = 0, []
            for t in shape:
                blocks.append(leaves[c:c + len(t)])
                c += len(t)
            for t, bl in zip(shape, blocks):                 # equal children of one root row
                for p in range(len(t) - 1):
                    if t[p] == t[p + 1]:
                        enc.lex(part(bl[p]), part(bl[p + 1]))
            for i in range(k0 - 1):                          # root rows with equal child sizes
                if shape[i] == shape[i + 1]:
                    enc.lex(part(sum(blocks[i], [])), part(sum(blocks[i + 1], [])))
        for j in range(free, n - 1):                         # free columns of equal size
            if size[j] == size[j + 1]:
                enc.lex([x[a][j] for a in range(m)], [x[a][j + 1] for a in range(m)])
    return enc, x


def split_rows(n, r2, c2, shape, sizes):
    """Lemma 6: all possible free parts of the first leaf row, as tuples of counts per class of equal
    free column sizes (classes in the order of `sizes`)"""
    kr = (n + 2 * c2 + r2) // 5
    spare = r2 - sum(len(t) == 1 for t in shape)
    mult = [sizes.count(k) for k in sorted(set(sizes), reverse=True)]
    return [t for t in itertools.product(*(range(min(kr - 1, u) + 1) for u in mult))
            if (1 if spare else 2) <= sum(t) <= kr - 1]


def fix_first_leaf(enc, x, shape, sizes, counts):
    """unit clauses: in each class of equal free columns the first leaf row has its ones first"""
    free, row = layout(shape)[3], x[len(shape)]
    for k, t in zip(sorted(set(sizes), reverse=True), counts):
        js = [free + i for i, v in enumerate(sizes) if v == k]
        enc.cl += [[row[j]] if i < t else [-row[j]] for i, j in enumerate(js)]


def write(m, n, enc, path):
    with open(path, 'w') as f:
        f.write('p cnf %d %d\n' % (enc.nv, len(girth_part(m, n)[0]) + len(enc.cl)))
        f.write(girth_text(m, n))
        f.write(dimacs(enc.cl))


if __name__ == '__main__':
    M, N, E, r2, c2 = map(int, sys.argv[1:6])
    q = () if sys.argv[7] == '-' else tuple(int(ch, 36) for ch in sys.argv[7])
    enc, x = build(M, N, E, r2, c2, parse(sys.argv[6]), q)
    if len(sys.argv) > 9:
        fix_first_leaf(enc, x, parse(sys.argv[6]), q, tuple(map(int, sys.argv[9].split('.'))))
    write(M, N, enc, sys.argv[8])
