#!/usr/bin/env python3
"""Independent check of the lower bound R(K_{2,5}, K_{2,8}) >= 22 (standard library only).

Colour convention (same as the solver encoding, src/enc.py): the forbidden graphs are a RED K_{2,8}
and a BLUE K_{2,5}.  A colour class G contains K_{2,m} iff some pair u != v has at least m common
G-neighbours (the colour of uv itself does not matter).  So a 2-colouring of K_n has neither
iff for every pair u != v:
    red codegree  r(u,v) = |N_R(u) & N_R(v)| <= 7    (no red K_{2,8})
    blue codegree b(u,v) = |N_B(u) & N_B(v)| <= 4    (no blue K_{2,5})

Input: circ21.txt (comment lines start with '#'; first data line n; then one RED edge "u v" per
line; every other pair is BLUE).  The script also rebuilds the circulant C_21(S),
S = {1,3,4,5,6,9,12,15,16,17,18,20}, from its definition and checks that the file is exactly it.

Usage: python3 check_lower.py [circ21.txt]
"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import sys
from itertools import combinations
from os.path import dirname, join

S = {1, 3, 4, 5, 6, 9, 12, 15, 16, 17, 18, 20}
RMAX, BMAX = 7, 4   # largest allowed red / blue codegree


def read_colouring(path):
    rows = []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if line and not line.startswith('#'):
                rows.append(line.split())
    n = int(rows[0][0])
    assert len(rows[0]) == 1, 'first data line must be n'
    red = [[False] * n for _ in range(n)]
    seen = set()
    for r in rows[1:]:
        assert len(r) == 2, 'bad edge line %r' % (r,)
        u, v = int(r[0]), int(r[1])
        assert 0 <= u < n and 0 <= v < n and u != v, 'bad edge %d %d' % (u, v)
        e = (min(u, v), max(u, v))
        assert e not in seen, 'duplicate edge %r' % (e,)
        seen.add(e)
        red[u][v] = red[v][u] = True
    return n, red, seen


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else join(dirname(__file__) or '.', 'circ21.txt')
    n, red, edges = read_colouring(path)
    print('file: %s' % path)
    print('n = %d, red edges = %d, blue edges = %d' % (n, len(edges), n * (n - 1) // 2 - len(edges)))

    # 1. the file is the circulant C_21(S) (red iff (j - i) mod 21 in S); S must be symmetric
    assert all((-s) % 21 in S for s in S), 'S is not symmetric'
    circ = {(i, j) for i, j in combinations(range(21), 2) if (j - i) % 21 in S}
    is_circ = (n == 21 and edges == circ)
    print('file equals circulant C_21(S), S = %s: %s' % (sorted(S), is_circ))

    # 2. codegrees over all pairs
    max_r = max_b = 0
    arg_r = arg_b = None
    for u, v in combinations(range(n), 2):
        r = b = 0
        for w in range(n):
            if w == u or w == v:
                continue
            if red[u][w] and red[v][w]:
                r += 1
            elif not red[u][w] and not red[v][w]:
                b += 1
        if r > max_r:
            max_r, arg_r = r, (u, v)
        if b > max_b:
            max_b, arg_b = b, (u, v)
    rdeg = sorted({sum(red[v][w] for w in range(n) if w != v) for v in range(n)})
    print('red degrees: %s, blue degrees: %s' % (rdeg, sorted({n - 1 - d for d in rdeg})))
    print('max red codegree  = %d (attained at %s), allowed <= %d' % (max_r, arg_r, RMAX))
    print('max blue codegree = %d (attained at %s), allowed <= %d' % (max_b, arg_b, BMAX))
    ok = n == 21 and is_circ and max_r <= RMAX and max_b <= BMAX
    if ok:
        print('VALID: K_21 coloured with no red K_{2,8} and no blue K_{2,5}  =>  R(K_{2,5},K_{2,8}) >= 22')
    else:
        print('INVALID')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
