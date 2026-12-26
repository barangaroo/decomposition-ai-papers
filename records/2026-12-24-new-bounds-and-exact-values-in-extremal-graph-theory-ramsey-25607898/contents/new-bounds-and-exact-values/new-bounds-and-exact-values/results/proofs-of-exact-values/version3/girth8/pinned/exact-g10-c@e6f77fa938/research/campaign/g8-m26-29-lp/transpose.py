"""For a square cell (m = n): copy the SAT refutations of pair P to the transposed pair T.  Usage: transpose.py m e P T
Swapping rows and columns turns graphs with degrees (R,C) into graphs with (C,R), and the CNF of a row root for (R,C) is literally that of a column root for (C,R).
audit.py recomputes each CNF hash, so this need not be trusted.  The LP certificates are not copied: the LP counts 3-paths from the row side only,
so they have to be found again (adaptive.py does that without new SAT runs if the copied rows suffice)."""
import csv, sys
from run_rooted import pairs
m, e, P, T = map(int, sys.argv[1:5]); t = '%d_%d_%d' % (m, m, e); Q = pairs(m, m, e)
assert Q[P][0] == Q[T][1] and Q[P][1] == Q[T][0], 'not transposed pairs'
o = {'row': 'col', 'col': 'row'}
with open('ad_%s.csv' % t) as f: rows = list(csv.reader(f))
have = {(r[0], r[1], r[2], r[3]) for r in rows}
with open('ad_%s.csv' % t, 'a') as f:
    for r in rows[1:]:
        if r[0] == str(P) and r[7] == 's VERIFIED UNSAT' and (str(T), o[r[1]], r[2], r[3]) not in have: f.write(','.join([str(T), o[r[1]]] + r[2:]) + '\n')
print('SAT rows of pair', P, 'copied to pair', T, '; now run adaptive.py --lines', T)
