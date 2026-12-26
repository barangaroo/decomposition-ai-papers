"""Checks that the witness graph (witness_N111_delta10.txt) is the polarity graph ER_11 of PG(2,11), with adjacency
x0*y2 + x2*y0 - 2*x1*y1 = 0 (mod 11), minus the 22 points of deleted_points.txt, under the vertex map er11_embedding.txt.
Standard library only, exact integers.   usage: python3 check_embedding.py"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import os, re
H = os.path.dirname(os.path.abspath(__file__)); q = 11
def norm(v):
    v = [x % q for x in v]; k = next(x for x in v if x); i = pow(k, -1, q); return tuple(x * i % q for x in v)
P = {norm((a, b, c)) for a in range(q) for b in range(q) for c in range(q) if (a, b, c) != (0, 0, 0)}
assert len(P) == q * q + q + 1
D = {norm(tuple(map(int, t))) for t in re.findall(r'\((\d+),\s*(\d+),\s*(\d+)\)', re.sub(r'(?m)^#.*$', '', open(os.path.join(H, 'deleted_points.txt')).read()))}
assert len(D) == 22 and D <= P
L = open(os.path.join(H, 'witness_N111_delta10.txt')).read().split(); n, m = int(L[0]), int(L[1])
E = {frozenset((int(L[2 + 2 * i]), int(L[3 + 2 * i]))) for i in range(m)}; assert len(E) == m and all(len(e) == 2 for e in E)
f = {}
for line in open(os.path.join(H, 'er11_embedding.txt')):
    if line.startswith('#') or not line.strip(): continue
    v, a, b, c = map(int, line.split()); assert v not in f and norm((a, b, c)) == (a, b, c); f[v] = (a, b, c)
assert sorted(f) == list(range(n)) and len(set(f.values())) == n, 'not a bijection'
assert set(f.values()) == P - D, 'image is not PG(2,11) minus the deleted points'
B = lambda u, w: (u[0] * w[2] + u[2] * w[0] - 2 * u[1] * w[1]) % q
F = {frozenset((u, w)) for u in range(n) for w in range(u + 1, n) if B(f[u], f[w]) == 0}
assert F == E, 'edges differ'
print('witness = ER_11 minus the 22 deleted points: %d vertices, %d edges, identical edge sets under the embedding' % (n, m))
print('RESULT: PASS')
