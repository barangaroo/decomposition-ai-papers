"""Stress test for R(C4,K_{1,101}) = 112 (Section 2.1).  Standard library only.   usage: python3 stress.py
1. Independent recomputation from the adjacency matrix: the off-diagonal entries of A^2 (common neighbours) are at most 1
   (no C4), the row sums (degrees) are at least 10, and N = 111, so the complement has maximum degree at most 100 < 101.
2. Boundary cases: the polarity graph ER_11 itself (133 vertices, C4-free, degrees 11 and 12) passes the same test with
   minimum degree 11; the published 112-vertex graph for n = 102 has minimum degree 10 (f(102) >= 113 is consistent).
3. The upper bound in a small case: Parsons' bound at l = 1, f(2) <= 4, checked exhaustively: no C4-free graph on 4 vertices
   has minimum degree >= 2 (that would be the 4-cycle itself).
4. Corrupted witnesses are rejected by check.py: an edge removed at a vertex of degree 10; an edge added that closes a C4;
   a duplicated edge; a vertex count changed.  5. check.py refuses python -O."""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import itertools, os, re, shutil, subprocess, sys, tempfile
H = os.path.dirname(os.path.abspath(__file__))
def load(p):
    L = open(p).read().split(); n, m = int(L[0]), int(L[1]); return n, [(int(L[2 + 2 * i]), int(L[3 + 2 * i])) for i in range(m)]
def matrix_test(n, E):
    A = [[0] * n for _ in range(n)]
    for u, v in E: A[u][v] = A[v][u] = 1
    deg = [sum(r) for r in A]; cn = 0
    for i in range(n):
        for j in range(i + 1, n):
            cn = max(cn, sum(a * b for a, b in zip(A[i], A[j])))
    return min(deg), max(deg), cn
n, E = load(os.path.join(H, 'witness_N111_delta10.txt'))
d0, d1, cn = matrix_test(n, E); assert n == 111 and d0 == 10 and cn <= 1 and n - 1 - d0 == 100 < 101
print('1. adjacency matrix: n=%d, degrees %d..%d, at most %d common neighbour, complement max degree %d < 101' % (n, d0, d1, cn, n - 1 - d0))
q = 11
P = [(1, a, b) for a in range(q) for b in range(q)] + [(0, 1, b) for b in range(q)] + [(0, 0, 1)]
B = lambda u, w: (u[0] * w[2] + u[2] * w[0] - 2 * u[1] * w[1]) % q
ER = [(i, j) for i in range(len(P)) for j in range(i + 1, len(P)) if B(P[i], P[j]) == 0]
d0, d1, cn = matrix_test(len(P), ER); assert (len(P), d0, d1, cn) == (133, 11, 12, 1)
D = {(1,1,1),(1,1,10),(1,2,0),(1,2,2),(1,2,3),(1,2,8),(1,2,9),(1,3,7),(1,4,3),(1,5,0),(1,5,4),(1,5,5),(1,5,6),(1,7,5),(1,7,6),(1,8,9),(1,9,4),(1,9,7),(1,10,1),(0,1,1),(0,1,10)}
V = [p for p in P if p not in D]; W = [(i, j) for i in range(len(V)) for j in range(i + 1, len(V)) if sum(x * y for x, y in zip(V[i], V[j])) % q == 0]
d0w, _, cnw = matrix_test(len(V), W); assert (len(V), d0w, cnw) == (112, 10, 1)
print('2. ER_11: 133 vertices, degrees 11..12, C4-free; published 112-vertex graph for n=102: minimum degree 10, C4-free')
ok = True
for es in itertools.product([0, 1], repeat=6):
    pairs = [p for p, e in zip(itertools.combinations(range(4), 2), es) if e]
    deg = [sum(v in p for p in pairs) for v in range(4)]
    adj = {v: {w for p in pairs for w in p if v in p and w != v} for v in range(4)}
    c4 = any(len(adj[a] & adj[b]) >= 2 for a, b in itertools.combinations(range(4), 2))
    if min(deg) >= 2 and not c4: ok = False
assert ok; print('3. f(2) <= 4: no C4-free graph on 4 vertices with minimum degree >= 2 (exhaustive, 64 graphs)')
def run_check(edges, n_=None):
    t = tempfile.mkdtemp(); shutil.copy(os.path.join(H, 'check.py'), t)
    with open(os.path.join(t, 'witness_N111_delta10.txt'), 'w') as f:
        f.write('%d %d\n' % (n_ or n, len(edges)) + ''.join('%d %d\n' % e for e in edges))
    r = subprocess.run([sys.executable, 'check.py'], cwd=t, capture_output=True, text=True); shutil.rmtree(t); return r
assert run_check(E).returncode == 0
deg = [0] * n
for u, v in E: deg[u] += 1; deg[v] += 1
low = next(e for e in E if deg[e[0]] == 10)
adj = {v: set() for v in range(n)}
for u, v in E: adj[u].add(v); adj[v].add(u)
x = next(v for v in range(n) if len(adj[v]) > 1); a, b = sorted(adj[x])[:2]
c = next(w for w in adj[a] if w != x and w not in adj[b] and w != b)
mut = {'edge removed at a degree-10 vertex': [e for e in E if e != low], 'edge added closing a C4': E + [(min(b, c), max(b, c))],
       'duplicated edge': E + [E[0]], 'vertex count changed': (E, n + 1)}
for name, m in mut.items():
    edges, n_ = m if isinstance(m, tuple) else (m, None)
    r = run_check(edges, n_); assert r.returncode != 0 and 'RESULT: PASS' not in r.stdout, name
    print('4. mutant rejected: %s' % name)
r = subprocess.run([sys.executable, '-O', os.path.join(H, 'check.py')], capture_output=True, text=True)
assert r.returncode != 0 and 'python -O' in (r.stdout + r.stderr); print('5. check.py refuses python -O')
print('STRESS: ALL PASS')
