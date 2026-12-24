"""Checks z(20,37;2,2) = 137 (Section 3 of the paper).  Standard library only, exact integers.   usage: python3 check_z_20_37.py
Lower bound: the matrix in z_20_37_e137.txt is 20 x 37, has 137 ones, and no two rows have ones in two common columns.
Upper bound: for every integer sequence of 37 column sums with total 138, sum of C(d,2) is at least 192 > C(20,2) = 190
(the balanced sequence minimises it; checked here also by dynamic programming over all sequences with entries 0..20)."""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import os
from itertools import combinations
H = os.path.dirname(os.path.abspath(__file__))
M = [l.strip() for l in open(os.path.join(H, 'z_20_37_e137.txt')) if l.strip() and not l.startswith('#')]
assert len(M) == 20 and all(len(r) == 37 and set(r) <= set('01') for r in M)
ones = sum(r.count('1') for r in M); assert ones == 137
for a, b in combinations(range(20), 2):
    assert sum(1 for j in range(37) if M[a][j] == M[b][j] == '1') <= 1, (a, b)
cols = [sum(int(M[i][j]) for i in range(20)) for j in range(37)]
pairs = sum(d * (d - 1) // 2 for d in cols)
print('matrix: 20 x 37, %d ones, no two rows share two columns; column pair count %d of C(20,2) = 190' % (ones, pairs))
INF = 10 ** 9; best = [0] + [INF] * 138          # least sum of C(d,2) over j columns with total t
for _ in range(37):
    best = [min((best[t - d] + d * (d - 1) // 2 for d in range(0, min(20, t) + 1) if best[t - d] < INF), default=INF) for t in range(139)]
assert best[138] == 192 > 190
print('upper bound: 138 ones need at least %d column pairs > 190, so z(20,37;2,2) <= 137' % best[138])
print('RESULT: PASS -> z(20,37;2,2) = 137')
