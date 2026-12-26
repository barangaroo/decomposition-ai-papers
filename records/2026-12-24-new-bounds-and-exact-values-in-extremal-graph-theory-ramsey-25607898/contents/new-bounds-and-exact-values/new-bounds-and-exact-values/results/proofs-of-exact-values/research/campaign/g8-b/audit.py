#!/usr/bin/env python3
"""Audit the ledgers: (1) re-enumerate the column-degree types with a different algorithm (partitions of the excess
over colmin) and check that each types_*.csv lists exactly those, each 's VERIFIED UNSAT'; (2) regenerate every CNF
and compare its sha256; (3) check colmin = e - (cited bound) and re-derive the deletion steps; (4) check the
lower-bound graphs exactly.  Does not re-run solver or checker (run_types.py does)."""
import csv, hashlib, os, subprocess, sys, tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); ok = True
def parts(t, mx, k):          # partitions of t into at most k parts, each <= mx
    if t == 0: yield (); return
    if k == 0: return
    for a in range(min(t, mx), 0, -1):
        for r in parts(t - a, a, k - 1): yield (a,) + r
def bad(*a):
    global ok; ok = False; print('FAIL', *a)
def sha(m, n, D, tmp, rm=0):
    f = os.path.join(tmp, '%d_%d_%s.cnf' % (m, n, D.replace(',', '_')))
    subprocess.run([sys.executable, H + '/encode_type.py', str(m), str(n), D, f, '--rowmin', str(rm)], check=True)
    h = hashlib.sha256(open(f, 'rb').read()).hexdigest(); os.remove(f); return h
UB = {(13, 15): 39}           # ledger: results/bipartite-girth8-rect/certified_upper_derived.csv
def deletion(m, n, src, axis):  # ex(m,n) <= max e with e - floor(e/axis size) <= ex(src)
    e = UB[src]
    while e + 1 - (e + 1) // axis <= UB[src]: e += 1
    UB[m, n] = e; print('deletion ex(%d,%d)<=%d from ex%s<=%d' % (m, n, e, src, UB[src]))
def cell(n, e, m=15, left=None, rm=0):   # left = cell whose bound gives colmin (default (m,n-1))
    path = H + '/types_%d_%d_%d.csv' % (m, n, e); cm = e - UB[left or (m, n - 1)]
    want = {tuple(cm + (p[i] if i < len(p) else 0) for i in range(n)) for p in parts(e - cm * n, m - cm, n)}
    rows = [r for r in csv.DictReader(open(path)) if r['verdict'] == 's VERIFIED UNSAT']; got = {}
    for r in rows:
        D = []
        for t in r['type'].split(','): a, b = t.split('x'); D += [int(a)] * int(b)
        got[tuple(D)] = r
    if set(got) != want: bad('type set', n, len(got), len(want))
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(3) as ex:
        for r, h in zip(got.values(), ex.map(lambda r: sha(m, n, r['type'], tmp, rm), list(got.values()))):
            if h != r['cnf_sha']: bad('cnf sha', n, r['type'])
    UB[m, n] = e - 1; print('ex(%d,%d)<=%d: %d types, all listed, verified, CNF hashes regenerated; colmin %d' % (m, n, e - 1, len(want), cm), flush=True)
deletion(14, 15, (13, 15), 14); deletion(15, 15, (14, 15), 15)
cell(16, 47); cell(17, 48); cell(18, 49)
deletion(15, 19, (15, 18), 19); deletion(15, 20, (15, 19), 20); cell(21, 54)
cell(16, 48, 16, (15, 16), 48 - UB[15, 16])   # square: both min degrees from (15,16)
def graph(n, e, m=15):
    s = open(H + '/../../results/bipartite-girth8-rect/certs/b46_m%d_n%d_e%d.g6' % (m, n, e)).read().split()[0]
    b = [ord(c) - 63 for c in s]; N = b[0]; bits = ''.join(format(x, '06b') for x in b[1:]); t = 0; E = []
    for j in range(N):
        for i in range(j):
            if bits[t] == '1': E.append((i, j))
            t += 1
    return N, E
def check(N, E, n, m=15):
    adj = [set() for _ in range(N)]
    for i, j in E: adj[i].add(j); adj[j].add(i)
    for i, j in E:            # girth >= 8 iff for every edge, removing it leaves its ends at distance >= 7
        seen = {i}; fr = {i}
        for _ in range(6):
            fr = {v for u in fr for v in adj[u] if {u, v} != {i, j}} - seen; seen |= fr
        if j in seen: return False
    col = {}; sums = {0}; 
    for s in range(N):
        if s in col: continue
        col[s] = 0; q = [s]
        for u in q:
            for v in adj[u]:
                if v in col:
                    if col[v] == col[u]: return False
                else: col[v] = 1 - col[u]; q.append(v)
        c = Counter(col[u] for u in q); sums = {x + y for x in sums for y in (c[0], c[1])}
    return N == m + n and m in sums
for n, e in ((15, 45), (16, 46), (17, 47), (18, 48), (19, 50), (20, 52)):
    N, E = graph(n, e)
    if len(E) != e or not check(N, E, n) or UB[15, n] != e: bad('graph', n)
    else: print('witness (15,%d) %d edges, girth >= 8: ex(15,%d) = %d' % (n, e, n, e))
N, E = graph(16, 47, 16)
if len(E) != 47 or not check(N, E, 16, 16) or UB[16, 16] != 47: bad('graph 16')
else: print('witness (16,16) 47 edges, girth >= 8: ex(16,16) = 47')
N, E = graph(20, 52)          # pendant column; attach to a vertex of the 15-side
adj = [set() for _ in range(N)]
for i, j in E: adj[i].add(j); adj[j].add(i)
hit = [v for v in range(N) if check(N + 1, E + [(v, N)], 21)]
if not hit or UB[15, 21] != 53: bad('graph 21')
else: print('witness (15,21) 53 edges = (15,20) witness + pendant column at vertex', hit[0], ': ex(15,21) = 53')
print('ALL OK' if ok else 'FAILURES'); sys.exit(not ok)
