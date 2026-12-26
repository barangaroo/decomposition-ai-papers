#!/usr/bin/env python3
"""Girth-10 planner (README.md).  For every cell of exact_table.csv: the implication
   [bounds of smaller cells] => ex(m,n) <= table value,
by deletion alone or by refuting the listed degree profiles.  A plan is NOT a proof; the table values
of smaller cells are goals, named in the 'assumes' column.
Usage: plan.py [MMIN]        -> plan.csv and a summary on stdout
"""
import csv, os, sys
from functools import lru_cache
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from profiles import min_square_sum, parts
T = os.path.join(HERE, '../../results/bipartite-girth10-rect/')
key = lambda a, b: (min(a, b), max(a, b))
TABLE = {(int(r['m']), int(r['n'])): (int(r['ex']), r['new']) for r in csv.DictReader(open(T + 'exact_table.csv'))}
PROVED = {}
for f in ('certified_upper.csv', 'certify/aux_certified.csv'):
    for r in csv.DictReader(open(T + f)):
        assert r['cake_lpr_verdict'].startswith('s VERIFIED UNSAT')
        PROVED[int(r['m']), int(r['n'])] = int(r['ex'])


def step(p, s):
    """max e with e - floor(e/s) <= p: delete a vertex of minimum degree"""
    e = p
    while e + 1 - (e + 1) // s <= p: e += 1
    return e


def goals(nmax=45, override=None):
    """goal bound and origin for every cell: table value, else deletion from the goals"""
    U = {}
    for s in range(2, 2 * nmax + 1):
        for a in range(max(1, s - nmax), s // 2 + 1):
            b = s - a
            if a == 1: U[a, b] = b
            elif a == 2: U[a, b] = b + 1
            else: U[a, b] = min(step(U[key(a, b - 1)], b), step(U[a - 1, b], a))
            if (a, b) in TABLE: U[a, b] = min(U[a, b], TABLE[a, b][0])
    return U


U = goals()
# G10_WEAKER="25,27:72;26,26:72": use these larger (proved) bounds instead of the table values as inputs
for x in filter(None, os.environ.get('G10_WEAKER', '').split(';')):
    c, v = x.split(':'); c = tuple(map(int, c.split(','))); assert int(v) >= U[c]; U[c] = int(v)


def lows(sizes, m, rowmin, colmin):
    """componentwise lower bound for the nonincreasing vector (w_a): Lemma P2"""
    d = max(rowmin - 1, 0) * max(colmin - 1, 0)
    lo, cnt = [], 0
    big = sorted(sizes, reverse=True)
    for j, s in enumerate(big):
        c = min(m, sum(big[:j + 1]) - j * (j + 1) // 2)
        if c > len(lo): lo += [s - 1 + d] * (c - len(lo))
        if len(lo) >= m: break
        if j >= 6: break
    lo += [max(rowmin, 0) * max(colmin - 1, 0)] * (m - len(lo))
    return lo


def by_deletion(m, n, E): return (E - U[key(m, n - 1)]) * n > E or (E - U[key(m - 1, n)]) * m > E


def surviving(m, n, E, used=None):
    """(colmin, [(sizes, q, slack)]) for the columns; `used` collects the cells whose goal bound was used"""
    def ub(a, b):
        if min(a, b) <= 0: return 0
        if used is not None: used.add(key(a, b))
        return U[key(a, b)]
    colmin, rowmin = max(0, E - ub(m, n - 1)), max(0, E - ub(m - 1, n))
    out = []
    if colmin * n > E or rowmin * m > E: return colmin, rowmin, out
    R = E - colmin * n
    need = [E - U[key(m, n - k)] for k in range(1, n - 2)]
    for d in parts(R, R):
        h = sum(d.values())
        if h > n: continue
        a = [colmin] * (n - h) + sorted(colmin + k for k, c in d.items() for _ in range(c))
        if a[-1] > m: continue
        s = 0; bad = None
        for k in range(1, n - 2):                       # k smallest columns deleted together
            s += a[k - 1]
            if s < need[k - 1]: bad = k; break
        if bad:
            ub(m, n - bad); continue
        W = sum(x * (x - 1) for x in a); Q = sum(x * (x - 1) ** 2 for x in a)
        S = min_square_sum(W, lows(a, m, rowmin, colmin))
        if S is None or m + W + S - Q > m * m: continue
        q = W // m
        out.append((a, q, m * m - m - W + Q - ((2 * q + 1) * W - q * (q + 1) * m)))
    return colmin, rowmin, out


def show(a): return ' '.join('%d^%d' % (x, a.count(x)) for x in sorted(set(a)))


def plan(m, n):
    """list of dicts, one per orientation"""
    E = TABLE[m, n][0] + 1; res = []
    for M, N in ((m, n), (n, m)):
        used = set(); cm, rm, pr = surviving(M, N, E, used)
        res.append(dict(rows=M, cols=N, E=E, colmin=cm, rowmin=rm, profiles=pr, assumes=sorted(used, key=lambda c: (sum(c), c))))
        if M == N: break
    return res


def cost(p): return sum(1 + s for _, _, s in p['profiles'])


if __name__ == '__main__':
    lo = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    with open(os.path.join(HERE, 'plan.csv'), 'w') as f:
        w = csv.writer(f, lineterminator='\n')
        w.writerow('m,n,ex,new,status,route,rows,cols,E,colmin,rowmin,nprofiles,max_slack,assumes,profiles'.split(','))
        for (m, n), (e, new) in sorted(TABLE.items(), key=lambda c: (sum(c[0]), c[0])):
            if m < lo: continue
            p = min(plan(m, n), key=cost); k = len(p['profiles'])
            ass = ' '.join('(%d;%d)<=%d%s' % (*c, U[c], '' if PROVED.get(c, 99) <= U[c] else '?') for c in p['assumes'])
            row = [m, n, e, new, 'proved' if (m, n) in PROVED else 'open', 'profiles' if k else 'deletion' if by_deletion(m, n, e + 1) else 'deletion+count', p['rows'], p['cols'], p['E'],
                   p['colmin'], p['rowmin'], k, max([s for *_, s in p['profiles']] or [0]), ass, '; '.join('%s [%d]' % (show(a), s) for a, _, s in p['profiles'])]
            w.writerow(row)
            if row[4] == 'open': print('(%d,%d)<=%d %s %s %dx%d E=%d profiles=%d maxslack=%d' % (m, n, e, new[:3], row[5], p['rows'], p['cols'], p['E'], k, row[12]))
