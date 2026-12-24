#!/usr/bin/env python3
"""check_chain.py : the logical skeleton of THEOREM.md, nothing else.
Start: the bounds that g8-d's chain has pinned (inputs/pinned_7391628c.csv, column strict_bound) and three pinned cells outside that table.
Then each result of STEPS is added only if every bound in its own recorded input list is already available (closed under deleting a vertex of least degree).
At the end the 31 splits of 63 are read off.  This program does not check any certificate; it checks that nothing is assumed that has not been derived before."""
import csv, os, sys
H = os.path.dirname(os.path.abspath(__file__)) + '/inputs/'
class U:
    """best available upper bounds for ex(m,n), closed under deletion: a graph with e edges has a vertex of degree <= floor(e/m) on the side of size m"""
    def __init__(s): s.p = {}; s.c = {}
    def add(s, m, n, b): k = (min(m, n), max(m, n)); s.p[k] = min(b, s.p.get(k, 10 ** 9)); s.c = {}
    def __call__(s, m, n):
        m, n = min(m, n), max(m, n)
        if m <= 0: return 0
        if (m, n) not in s.c:
            b = min(m * n, n + m * m // 4, m + n * n // 4, s.p.get((m, n), 10 ** 9)); A, B = s(m - 1, n), s(m, n - 1)      # Lemma 0 of THEOREM.md
            while b - b // m > A or b - b // n > B: b -= 1
            s.c[m, n] = b
        return s.c[m, n]
u = U()
PIN = sys.argv[1] if len(sys.argv) > 1 else 'pinned_7391628c.csv'      # or pinned_39e92db8.csv: all 182 cells pinned
for r in csv.DictReader(open(H + PIN)): u.add(int(r['m']), int(r['n']), int(r['strict_bound']))
for x in ((15, 21, 53), (22, 26, 78), (23, 25, 78)): u.add(*x)       # pinned, not in the table
STEPS = [(25, 34, 102), (26, 36, 109), (26, 30, 95), (28, 30, 100), (29, 29, 100), (27, 35, 110), (28, 34, 110), (29, 31, 105), (30, 30, 105), (29, 32, 107), (31, 31, 110), (27, 36, 112), (28, 35, 112), (29, 34, 112), (30, 33, 112), (31, 32, 112)]
bad = 0
for m, n, b in STEPS:
    A = [tuple(int(r[k]) for k in ('m', 'n', 'ex_at_most')) for r in csv.DictReader(open(H + '%d_%d.csv' % (m, n)))]
    own = [a for a in A if a[0] >= m and a[1] >= n]; miss = [(a, u(a[0], a[1])) for a in A if u(a[0], a[1]) > a[2]]
    print('(%d,%d) <= %d: %d inputs, %s' % (m, n, b, len(A), 'all available' if not miss and not own else 'MISSING %s OWN %s' % (miss, own))); bad += bool(miss or own)
    q = H + '%d_%d_lp.csv' % (m, n)                    # second proof (LP) of a counting cell: its inputs must be available at the same place
    if os.path.exists(q):
        A = [tuple(int(r[k]) for k in ('m', 'n', 'ex_at_most')) for r in csv.DictReader(open(q))]; miss2 = [(a, u(a[0], a[1])) for a in A if u(a[0], a[1]) > a[2]] + [a for a in A if a[0] >= m and a[1] >= n]
        print('      second proof by LP: %d inputs, %s' % (len(A), 'all available' if not miss2 else 'MISSING %s' % miss2)); bad += bool(miss2)
    if not miss and not own: u.add(m, n, b)
S = [(m, 63 - m, u(m, 63 - m)) for m in range(1, 32)]; print('splits', S); print('largest bound over the 31 splits:', max(x[2] for x in S))
e = 116; print('E(64): a graph with 116 edges on 64 vertices has a vertex of degree <= %d; deleting it leaves >= %d edges on 63 vertices' % (2 * e // 64, e - 2 * e // 64))
ok = not bad and max(x[2] for x in S) == 112; print('CHAIN COMPLETE' if ok else 'CHAIN INCOMPLETE'); sys.exit(not ok)
