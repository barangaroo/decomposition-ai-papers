#!/usr/bin/env python3
"""Checks the bookkeeping of the certified rectangular values of Section 3 (Python standard library only).
For girth 8 (results/sat-certification) and girth 10 (results/bipartite-girth10-rect): every cell carries a
'VERIFIED UNSAT' verdict from cake_lpr; every degree, pair or tree bound used follows from smaller certified cells;
every value equals the table entry; and every girth-10 certificate graph has the stated sides, size and girth.
It does not re-run the SAT solver or cake_lpr."""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import csv, os, sys
H = os.path.dirname(os.path.abspath(__file__)); err = []
def rd(*p): return list(csv.DictReader(open(os.path.join(H, 'results', *p))))
def bad(*a): err.append(a); print('FAIL', *a)
# girth 8 and C4
C = {(r['fam'], int(r['m']), int(r['n'])): r for r in rd('sat-certification', 'certified_cells.csv')}
def V8(f, m, n):
    r = C.get((f, m, n)) or C.get((f, n, m)); return int(r['value']) if r else None
nb = 0
for (f, m, n), r in C.items():
    E = int(r['value']) + 1
    if 's VERIFIED UNSAT' not in r['check'] or int(r['unsat_at']) != E: bad('g8 verdict', f, m, n)
    for deg, a, b in ((int(r['rowdeg']), m-1, n), (int(r['coldeg']), m, n-1)):
        if deg > 0:
            nb += 1; u = V8(f, a, b)
            if u is None or deg > E - u: bad('g8 bound', f, m, n, deg)
new8 = 0
for fam, d in (('46', 'bipartite-girth8-rect'), ('4', 'zarankiewicz-rect')):
    for r in rd(d, 'exact_table.csv'):
        v = V8(fam, int(r['m']), int(r['n']))
        if v is not None:
            if v != int(r['ex']): bad('g8 table', r['m'], r['n'])
            new8 += r['new'].startswith('yes')
print('girth 8 and C4:', len(C), 'cells,', nb, 'bounds,', new8, 'new values')
# girth 10; shapes: rows removed, columns removed, edges inside the removed tree
SH = {'rowmin':(1,0,0),'colmin':(0,1,0),'edgesum':(1,1,1),'rowpair':(2,0,0),'colpair':(0,2,0),'rcr':(2,1,2),'crc':(1,2,2),
      'p4':(2,2,3),'star31':(3,1,3),'star13':(1,3,3),'p5r':(3,2,4),'p5c':(2,3,4),'chairr':(2,3,4),'chairc':(3,2,4),
      'star14':(1,4,4),'star41':(4,1,4)}
G = 'bipartite-girth10-rect'; D = {}
for p in (('certified_upper.csv',), ('certify', 'aux_certified.csv')):
    for r in rd(G, *p):
        if r['cake_lpr_verdict'].strip() != 's VERIFIED UNSAT': bad('g10 verdict', r['m'], r['n'])
        D[int(r['m']), int(r['n'])] = int(r['ex'])
def val(a, b): return D.get((a, b), D.get((b, a)))
def upper(a, b):
    """certified value, or one minimum-degree deletion from a certified neighbour"""
    if val(a, b) is not None: return val(a, b)
    out = []
    for c, d, s in ((a-1, b, a), (a, b-1, b)):
        v = val(c, d)
        if v is not None:
            e = 0
            while (e+1) - (e+1)//s <= v: e += 1
            out.append(e)
    return min(out) if out else None
A = {(int(r['m']), int(r['n']), int(r['E'])): r['encode_args'].split() for r in rd(G, 'certify', 'degree_bounds.csv')}; nb = 0
for (m, n), ex in D.items():
    for a in A.get((m, n, ex+1), []):
        name, t = a.lstrip('-').split('='); s, c, inner = SH[name]; u = upper(m-s, n-c); nb += 1
        if u is None or int(t) > ex + 1 + inner - u: bad('g10 bound', m, n, a)
def g6(s):
    b = [ord(ch)-63 for ch in s.strip()]
    if b[0] == 63: N = b[1] << 12 | b[2] << 6 | b[3]; b = b[4:]
    else: N = b[0]; b = b[1:]
    bit = [x >> i & 1 for x in b for i in range(5, -1, -1)]; adj = [set() for _ in range(N)]; i = 0
    for j in range(N):
        for h in range(j):
            if bit[i]: adj[j].add(h); adj[h].add(j)
            i += 1
    return adj
def girth(adj):
    best = 10**9
    for s in range(len(adj)):
        dist = {s: 0}; par = {s: -1}; Q = [s]
        for x in Q:
            for y in adj[x]:
                if y not in dist: dist[y] = dist[x]+1; par[y] = x; Q.append(y)
                elif par[x] != y: best = min(best, dist[x]+dist[y]+1)
    return best
T = {(int(r['m']), int(r['n'])): r for r in rd(G, 'exact_table.csv')}; new10 = 0
for (m, n), ex in D.items():
    r = T[m, n]; new10 += r['new'].startswith('yes')
    adj = g6(open(os.path.join(H, 'results', G, r['cert'])).read()); col = {}; sides = {0}; two = True
    for s in range(len(adj)):
        if s in col: continue
        col[s] = 0; Q = [s]; cnt = [1, 0]
        for x in Q:
            for y in adj[x]:
                if y not in col: col[y] = 1-col[x]; cnt[col[y]] += 1; Q.append(y)
                elif col[y] == col[x]: two = False
        sides = {z+c for z in sides for c in cnt}
    if not (two and len(adj) == m+n and m in sides and sum(map(len, adj)) == 2*ex == 2*int(r['ex']) and girth(adj) >= 10): bad('g10 certificate', m, n)
print('girth 10:', len(D), 'cells,', nb, 'bounds,', new10, 'new values')
# values with an elementary proof (Section 3.1) are certified too, but are not new
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.join(H, 'paper')); import elementary
hand = [(8,)+k for k in elementary.settled(os.path.join(H, 'results'), 8)[0]] + [(10,)+k for k in elementary.settled(os.path.join(H, 'results'), 10)[0]]
for g, m, n in hand:
    if (V8('46', m, n) if g == 8 else val(m, n)) is None: bad('elementary value not certified', g, m, n)
print('of these, elementary:', len(hand))
if (new8, new10, len(hand)) != (17, 45, 22): bad('counts', new8, new10, len(hand))
print('RESULT:', 'FAILED' if err else f'RECORDED VERDICTS AND DEPENDENCIES CONSISTENT ({new8 + new10 - len(hand)} new values proved by single refutations, which are not solved again here; the other methods are checked in results/proofs-of-exact-values)'); sys.exit(bool(err))
