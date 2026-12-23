#!/usr/bin/env python3
"""Stress test for the R(C4, K_{1,102}) >= 113 witness (standard library only).

1. Independent recomputation: reads the edge list with its own parser, builds the adjacency
   matrix A and computes (A^2)_{uv} for u != v by counting length-2 walks, without sets or
   check.py's code. Asserts n = 112, every off-diagonal entry <= 1 (no C4), minimum degree 10.
2. Boundary case: the same test on the polarity graph ER_3 of PG(2,3) (13 vertices, C4-free,
   degrees 3 and 4), built here from its definition, and on K_{2,2} = C4 (must be rejected).
3. Mutations: each corrupted copy of the witness must make check.py exit with a nonzero status
   (any other outcome fails this test). Mutants: an extra edge closing a 4-cycle, deleting an edge
   at a vertex of degree 10, a repeated edge, a reversed repeated edge, a loop, a wrong edge count
   in the header, a vertex index out of range, and 111 as the vertex count.
4. python -O: check.py must refuse to run.
5. The embedding in er11_embedding.txt: each witness vertex is a point of PG(2,11), and two vertices
   are adjacent exactly when the points are orthogonal mod 11 (checked as sets of edges).
"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import os
import subprocess
import sys
import tempfile
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
W = os.path.join(HERE, "witness_N112_delta10.txt")


def read(path):
    lines = [l.split() for l in open(path) if l.strip()]
    n, m = int(lines[0][0]), int(lines[0][1])
    return n, m, [(int(a), int(b)) for a, b in lines[1:]]


def walk2_profile(n, edges):
    """Return (max off-diagonal (A^2)_{uv}, min degree) from a 0/1 matrix."""
    A = [[0] * n for _ in range(n)]
    for u, v in edges:
        A[u][v] = 1
        A[v][u] = 1
    deg = [sum(r) for r in A]
    worst = 0
    for u in range(n):
        Au = A[u]
        for v in range(u + 1, n):
            Av = A[v]
            c = 0
            for w in range(n):
                c += Au[w] * Av[w]
            if c > worst:
                worst = c
    return worst, min(deg), sum(deg) // 2


# 1. independent recomputation
n, m, E = read(W)
worst, mindeg, m2 = walk2_profile(n, E)
assert n == 112 and m == len(E) == m2 == 585, (n, m, len(E), m2)
assert worst <= 1, f"two vertices with {worst} common neighbours"
assert mindeg == 10, mindeg
print(f"recomputed: n={n} edges={m2} max (A^2)_uv={worst} min degree={mindeg}")

# 2. boundary cases
q = 3
pts = [(1, a, b) for a in range(q) for b in range(q)] + [(0, 1, b) for b in range(q)] + [(0, 0, 1)]
er = [(i, j) for i, j in combinations(range(len(pts)), 2)
      if sum(x * y for x, y in zip(pts[i], pts[j])) % q == 0]
w3, d3, _ = walk2_profile(len(pts), er)
assert len(pts) == 13 and w3 == 1 and d3 == q, (len(pts), w3, d3)
w4, _, _ = walk2_profile(4, [(0, 1), (1, 2), (2, 3), (3, 0)])
assert w4 == 2, "a 4-cycle must be detected"
print("boundary: ER_3 accepted (C4-free, min degree 3); C4 detected")


# 2b. the witness is ER_11 (polarity graph of PG(2,11)) minus 21 vertices, as the paper states
emb = {}
for line in open(os.path.join(HERE, "er11_embedding.txt")):
    if line.strip() and not line.startswith("#"):
        v, x0, x1, x2 = map(int, line.split())
        P = (x0 % 11, x1 % 11, x2 % 11)
        lead = next(c for c in P if c)
        assert lead == 1, f"point {P} is not normalised"
        emb[v] = P
assert sorted(emb) == list(range(n)) and len(set(emb.values())) == n, "embedding must be injective on all 112 vertices"
want = {(min(u, v), max(u, v)) for u, v in combinations(range(n), 2)
        if sum(x * y for x, y in zip(emb[u], emb[v])) % 11 == 0}
have = {(min(u, v), max(u, v)) for u, v in E}
assert have == want, f"edge sets differ: {len(have ^ want)} edges"
assert 11 * 11 + 11 + 1 - n == 21
print("embedding: the witness equals the subgraph of ER_11 induced by 112 of its 133 points (21 deleted)")

# 3. mutations against check.py
def run_check(lines, flags=()):
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as fh:
        fh.write("\n".join(lines) + "\n")
        p = fh.name
    try:
        return subprocess.run([sys.executable, *flags, os.path.join(HERE, "check.py"), p],
                              capture_output=True, text=True).returncode
    finally:
        os.remove(p)


adj = [set() for _ in range(n)]
for u, v in E:
    adj[u].add(v)
    adj[v].add(u)
body = [f"{u} {v}" for u, v in E]
assert run_check([f"{n} {m}"] + body) == 0, "the unmodified witness must pass"

# an extra edge x-b with x ~ a, a ~ u, u ~ b closes the 4-cycle u-a-x-b-u
u = 0
a, b = sorted(adj[u])[:2]
x = next(w for w in sorted(adj[a]) if w != u and w not in adj[u] and w not in adj[b] and w != b)
mut_c4 = [f"{n} {m + 1}"] + body + [f"{x} {b}"]
v10 = next(v for v in range(n) if len(adj[v]) == 10)
e10 = next(i for i, (p, r) in enumerate(E) if v10 in (p, r))
mutants = {
    "edge closing a 4-cycle": mut_c4,
    "edge deleted at a degree-10 vertex": [f"{n} {m - 1}"] + body[:e10] + body[e10 + 1:],
    "repeated edge": [f"{n} {m + 1}"] + body + [body[0]],
    "reversed repeated edge": [f"{n} {m + 1}"] + body + [" ".join(reversed(body[0].split()))],
    "loop": [f"{n} {m + 1}"] + body + ["5 5"],
    "wrong edge count in header": [f"{n} {m + 1}"] + body,
    "vertex index out of range": [f"{n} {m}"] + body[:-1] + [f"0 {n}"],
    "111 vertices": [f"111 {m}"] + body,
}
for name, lines in mutants.items():
    rc = run_check(lines)
    assert rc != 0, f"mutant not rejected: {name}"
    print(f"mutant rejected (exit {rc}): {name}")

# 4. python -O
assert run_check([f"{n} {m}"] + body, flags=("-O",)) != 0, "check.py must refuse python -O"
print("check.py refuses python -O")
print("STRESS RESULT: all assertions held (recomputation, 2 boundary cases, ER_11 embedding, 8 mutants, -O refusal)")
