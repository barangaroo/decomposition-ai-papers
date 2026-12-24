#!/usr/bin/env python3
"""Independent referee encoder (no import from encode_type.py / run_types.py, no pysat).
Is there a bipartite graph, m rows x n columns, girth >= 8, column j of degree exactly D[j]?

Usage: referee_encode.py run m n e colmin [--sb row|rowcol] [--timeout s] [--jobs k] [--sel EXPR] [--slice a:b]
       referee_encode.py cnf m n D out.cnf [--sb ...]      (D like 3x13,2x5)

Differences from encode_type.py.
 * C6 is stated on COLUMNS: meet(j,k) is implied by x(i,j)&x(i,k); for columns j<k<l and every row i:
     x(i,j) & x(i,k) & meet(j,l) & meet(k,l) -> x(i,l)     (and the two rotations).
   meet is one-directional (only forced true), so every girth >= 8 graph extends (set meet = truth):
   three pairwise meeting columns with no 4- or 6-cycle share one point, and that point is the only common point of j,k.
   Conversely a 6-cycle has columns j,k,l and three distinct rows; row i on j,k is not on l unless there is a C4.
 * C4: direct 4-literal clauses on x.
 * Cardinality: hand-written counter s(t,c) <-> (at least c of the first t literals), both directions.
 * Symmetry: 'row' = rows lex non-increasing only (just sorts the rows; trivially sound).
   'rowcol' = in addition, columns of one degree class ordered by their FIRST (smallest) row index, non-decreasing.
   Soundness of rowcol: take the row-major lex-max matrix over row perms and class-preserving column perms. Rows are sorted.
   If equal-degree columns j,j+1 have first rows f(j) > f(j+1), swapping them raises row f(j+1) and leaves earlier rows alone.
   This is strictly weaker than lex order on columns.
"""
import argparse, itertools, os, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); CAD = os.path.join(HERE, '../../f42-work/bin/cadical')

def types(n, e, lo, m):
    """all multiplicity vectors: number of columns of each degree lo..m, by degree from the bottom"""
    res = []
    def rec(d, left, edges, acc):
        if d == m:
            if left * m == edges: res.append(acc + [(m, left)])
            return
        for k in range(left + 1):
            if k * d > edges: break
            rec(d + 1, left - k, edges - k * d, acc + [(d, k)])
    rec(lo, n, e, [])
    return [[d for d, k in reversed(r) for _ in range(k)] for r in res]

def show(D): return ','.join('%dx%d' % (d, D.count(d)) for d in sorted(set(D), reverse=True))

def encode(m, n, D, sb):
    cl = []; cnt = [m * n]
    x = lambda i, j: 1 + i + m * j
    def new(): cnt[0] += 1; return cnt[0]
    for a, b in itertools.combinations(range(m), 2):
        for j, k in itertools.combinations(range(n), 2):
            cl.append((-x(a, j), -x(b, j), -x(a, k), -x(b, k)))
    M = {}
    for j, k in itertools.combinations(range(n), 2):
        v = new(); M[j, k] = M[k, j] = v
        for i in range(m): cl.append((-x(i, j), -x(i, k), v))
    for T in itertools.combinations(range(n), 3):
        for r in range(3):
            j, k, l = T[r], T[(r + 1) % 3], T[(r + 2) % 3]
            for i in range(m): cl.append((-x(i, j), -x(i, k), -M[j, l], -M[k, l], x(i, l)))
    for j in range(n):
        L = [x(i, j) for i in range(m)]; K = D[j]; prev = {0: True}
        for t, y in enumerate(L, 1):
            cur = {0: True}
            for c in range(1, min(t, K + 1) + 1):
                s = new(); cur[c] = s
                up = prev.get(c, False); dn = prev.get(c - 1, False)
                # s <-> up or (dn and y)
                if up is not False: cl.append((-up, s))
                if dn is True: cl.append((-y, s))
                elif dn is not False: cl.append((-dn, -y, s))
                base = (-s,) + (() if up is False else (up,))
                cl.append(base + (y,))
                if dn is not True: cl.append(base + (() if dn is False else (dn,)))
            prev = cur
        if K > 0: cl.append((prev[K],))
        if K + 1 in prev: cl.append((-prev[K + 1],))
    for i in range(m - 1):                       # row i >=lex row i+1
        eq = None
        for j in range(n):
            g = () if eq is None else (-eq,)
            a, b = x(i, j), x(i + 1, j)
            cl.append(g + (a, -b))
            if j < n - 1:
                q = new(); cl.append(g + (-a, -b, q)); cl.append(g + (a, b, q)); eq = q
    if sb == 'rowcol':
        for j in range(n - 1):
            if D[j] == D[j + 1] and D[j] > 0:    # x(i,j+1) -> some x(i',j) with i' <= i
                for i in range(m): cl.append((-x(i, j + 1),) + tuple(x(h, j) for h in range(i + 1)))
    return cnt[0], cl

def write(path, nv, cl):
    with open(path, 'w') as f:
        f.write('p cnf %d %d\n' % (nv, len(cl))); f.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))

def girth_ok(adj):
    """no cycle of length < 8, by BFS from every vertex"""
    for s in adj:
        dist = {s: 0}; par = {s: None}; q = [s]
        for u in q:
            for v in adj[u]:
                if v not in dist: dist[v] = dist[u] + 1; par[v] = u; q.append(v)
                elif v != par[u] and dist[u] + dist[v] + 1 < 8: return False
    return True

def solve(m, n, D, sb, timeout, tmp):
    p = os.path.join(tmp, show(D).replace(',', '_') + '.cnf'); write(p, *encode(m, n, D, sb)); t = time.time()
    r = subprocess.run([CAD, '-q', '-t', str(timeout), p], capture_output=True, text=True); os.remove(p); t = time.time() - t
    if r.returncode == 20 and 's UNSATISFIABLE' in r.stdout: return 'UNSAT', t
    if r.returncode == 10:
        pos = {int(z) for l in r.stdout.splitlines() if l.startswith('v') for z in l.split()[1:]}
        adj = {('r', i): [] for i in range(m)}; adj.update({('c', j): [] for j in range(n)})
        for i in range(m):
            for j in range(n):
                if 1 + i + m * j in pos: adj['r', i].append(('c', j)); adj['c', j].append(('r', i))
        good = girth_ok(adj) and [len(adj['c', j]) for j in range(n)] == D
        return 'SAT-checked' if good else 'SAT-BADMODEL', t
    return 'UNFINISHED rc=%d' % r.returncode, t

if __name__ == '__main__':
    ap = argparse.ArgumentParser(); ap.add_argument('mode'); ap.add_argument('a', nargs='+')
    ap.add_argument('--sb', default='rowcol'); ap.add_argument('--timeout', type=int, default=250); ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--sel', default='True'); ap.add_argument('--slice', default=':')
    z = ap.parse_args(); m, n = int(z.a[0]), int(z.a[1])
    if z.mode == 'cnf':
        D = [int(t.split('x')[0]) for t in z.a[2].split(',') for _ in range(int(t.split('x')[1]))]
        write(z.a[3], *encode(m, n, D, z.sb)); sys.exit()
    e, lo = int(z.a[2]), int(z.a[3]); al = types(n, e, lo, m); L = [D for D in al if eval(z.sel, {'D': D, 'show': show, 'max': max, 'sum': sum})]
    s = z.slice.split(':'); L = L[int(s[0] or 0):int(s[1]) if s[1] else None]; tally = {}
    with tempfile.TemporaryDirectory(dir=os.environ.get('SCR')) as tmp, ThreadPoolExecutor(z.jobs) as ex:
        def go(D):
            v, t = solve(m, n, D, z.sb, z.timeout, tmp); print('%d %d %d %s %s %s %.1f' % (m, n, e, z.sb, show(D), v, t), flush=True); return v
        for v in ex.map(go, L): tally[v] = tally.get(v, 0) + 1
    print('TALLY (%d,%d) e=%d colmin=%d sb=%s: %d types in all, %d selected, %s' % (m, n, e, lo, z.sb, len(al), len(L), tally))
