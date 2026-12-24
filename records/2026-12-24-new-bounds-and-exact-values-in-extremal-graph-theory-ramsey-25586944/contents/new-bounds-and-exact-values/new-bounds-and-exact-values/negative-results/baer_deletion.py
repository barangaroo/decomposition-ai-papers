"""NOT NEW: Yi Yu, Zenodo 24738808 and 24699877 (Nov-Dec 2026). See certs_c4star/README.md.
Delete unions of two self-polar pieces from ER_q, q = 4^k (here q = 4 or 16). Standard library only.
ER_q: points of PG(2,q), u ~ v iff u.v = 0. Characteristic 2: absolute points form the line x+y+z=0, whose pole is P0=(1,1,1).
Pieces: a polarity-invariant Baer subplane (q+sqrt q+1 points, contains P0), and z-perp for z absolute (q+1 points, contains P0 and z).
Every other point's polar line meets a piece in at most 1 point, so a union of two pieces costs a kept vertex at most 2 edges,
and a kept absolute vertex exactly 1 (its polar line passes through P0). Hence min degree >= q-1.
With N kept vertices and n = N-(q-1): R(C4,K_{1,n}) >= N+1 = n+q, and Parsons' bound n+ceil(sqrt n)+1 equals n+q when (q-2)^2 < n <= (q-1)^2."""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import sys, itertools, math
q = int(sys.argv[1]); k, poly = {4: (2, 7), 16: (4, 19)}[q]
def mul(a, b):
    r = 0
    for i in range(k):
        if b >> i & 1: r ^= a << i
    for i in range(2 * k - 2, k - 1, -1):
        if r >> i & 1: r ^= poly << (i - k)
    return r
M = [[mul(a, b) for b in range(q)] for a in range(q)]; inv = [0] + [next(b for b in range(q) if M[a][b] == 1) for a in range(1, q)]
def norm(v): c = next(x for x in v if x); return tuple(M[inv[c]][x] for x in v)
P = [(1, a, b) for a in range(q) for b in range(q)] + [(0, 1, a) for a in range(q)] + [(0, 0, 1)]; ix = {p: i for i, p in enumerate(P)}
dot = lambda u, v: M[u[0]][v[0]] ^ M[u[1]][v[1]] ^ M[u[2]][v[2]]
line = [frozenset(j for j, v in enumerate(P) if dot(u, v) == 0) for u in P]; ab = [i for i in range(len(P)) if i in line[i]]
r = math.isqrt(q); sub = [x for x in range(q) if __import__('functools').reduce(lambda a, _: M[a][x], range(r - 1), x) == x]; assert len(sub) == r
P0, w1, w2 = (1, 1, 1), (1, 1, 0), (0, 1, 1)
comb = lambda a, b, c: norm(tuple(a ^ M[b][w1[i]] ^ M[c][w2[i]] for i in range(3)))
base = [(a, b, c) for a in sub for b in sub for c in sub if a or b or c]; baer = {}
for a, b, c, d in itertools.product(range(q), repeat=4):
    if M[a][d] ^ M[b][c] == 1: baer[frozenset(ix[comb(t, M[a][x] ^ M[b][y], M[c][x] ^ M[d][y])] for t, x, y in base)] = (a, b, c, d)
B = list(baer); Z = [line[z] for z in ab]; assert all(len(b) == q + r + 1 for b in B)
print(f"q={q}: {len(P)} points, {len(ab)} absolute, {len(B)} Baer subplanes, {len(Z)} absolute polars")
found = {}
for name, X in (("baer+baer", itertools.combinations(B, 2)), ("baer+perp", itertools.product(B, Z)), ("perp+perp", itertools.combinations(Z, 2))):
    for a, b in X:
        D = a | b
        if len(D) in found: continue
        keep = [i for i in range(len(P)) if i not in D]; A = {i: line[i] - D - {i} for i in keep}
        md = min(map(len, A.values())); c4 = all(len(A[u] & A[v]) <= 1 for u, v in itertools.combinations(keep, 2)); N = len(keep); n = N - (q - 1)
        up = n + math.isqrt(n - 1) + 2; assert md >= q - 1 and c4; found[len(D)] = 1
        print(f"  {name}: |D|={len(D)} N={N} min degree {md} C4-free {c4} -> f({n}) >= {N+1}, upper {up}", "EXACT" if up == N + 1 else "")
        if len(sys.argv) > 2 and up == N + 1: open(f"{sys.argv[2]}/f{n}_N{N}_ER{q}.txt", 'w').write(' '.join(map(str, keep)) + '\n')
