#!/usr/bin/env python3
"""Recompute every elementary upper bound that equals a value marked 'new' in the rectangular tables.
Bounds: (1) star bound ex(m,n) <= n + f_k(m) (either orientation), f_3 = floor(m^2/4), f_4 = OEIS A006856;
(2) Zarankiewicz: integer Reiman counting bound + min-degree deletion z(m,n) <= floor(z(m-1,n)*m/(m-1));
(3) girth 8: published Afzaly-McKay totals E(N) (stated exact on their page) + min-degree deletion.
Uses no 'new' table value and no list-completeness claim."""
import csv, os, re
from math import comb
from functools import lru_cache
H = os.path.dirname(os.path.abspath(__file__)); R = os.path.dirname(H)
f4 = {int(a): int(b) for a, b in (l.split() for l in open(f'{H}/a006856.txt') if l.strip() and l[0] != '#')}
f3 = lambda m: m * m // 4
def load(t): return list(csv.DictReader(open(f'{R}/{t}/exact_table.csv')))
def isnew(r): return r['new'].strip().lower().startswith('yes')
def EN(t):
    E = {}
    for l in open(f'{R}/{t}/verification/VERIFY_independent.txt'):
        mt = re.match(r'\s+N=\s*(\d+)\s+E=\s*(\d+)\s+mark=', l)
        if mt: E[int(mt[1])] = int(mt[2])
    return E
def reiman(a, b):  # rows a, columns b
    e = 0
    while True:
        q, r = divmod(e + 1, b)
        if r * comb(q + 1, 2) + (b - r) * comb(q, 2) > comb(a, 2): return e
        e += 1
def make_U(base):
    @lru_cache(None)
    def U(m, n):
        if m == 0 or n == 0: return 0
        b = base(m, n)
        if m > 1: b = min(b, U(m - 1, n) * m // (m - 1))
        if n > 1: b = min(b, U(m, n - 1) * n // (n - 1))
        return b
    return U
out = {}
for t, f in [('bipartite-girth8-rect', f3), ('bipartite-girth10-rect', lambda m: f4[m])]:
    star = lambda m, n: min(n + f(m), m + f(n))
    out[t] = [(int(r['m']), int(r['n']), int(r['ex']), 'star') for r in load(t) if isnew(r) and star(int(r['m']), int(r['n'])) == int(r['ex'])]
Uz = make_U(lambda m, n: min(reiman(m, n), reiman(n, m)))
out['zarankiewicz-rect'] = [(int(r['m']), int(r['n']), int(r['ex']), 'reiman+deletion') for r in load('zarankiewicz-rect') if isnew(r) and Uz(int(r['m']), int(r['n'])) == int(r['ex'])]
E8 = EN('bipartite-girth8-rect')
U8 = make_U(lambda m, n: min(n + f3(m), m + f3(n), E8.get(m + n, 10**9)))
done = {(a, b) for a, b, _, _ in out['bipartite-girth8-rect']}
for r in load('bipartite-girth8-rect'):
    m, n, e = int(r['m']), int(r['n']), int(r['ex'])
    if isnew(r) and (m, n) not in done and U8(m, n) == e:
        out['bipartite-girth8-rect'].append((m, n, e, 'E(N)+deletion'))
# sanity: no bound below any table value
for t, U in [('zarankiewicz-rect', Uz), ('bipartite-girth8-rect', U8)]:
    for r in load(t): assert U(int(r['m']), int(r['n'])) >= int(r['ex']), (t, r['m'], r['n'])
for t, h in out.items():
    print(f'{t}: {len(h)} new rows settled'); [print('  ', x) for x in h]
print('(8,14)=28 (girth 8) needs the longer argument in chk_8_14.py')
