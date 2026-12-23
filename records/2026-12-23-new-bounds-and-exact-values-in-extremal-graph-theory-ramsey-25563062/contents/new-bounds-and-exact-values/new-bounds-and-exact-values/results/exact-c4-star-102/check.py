#!/usr/bin/env python3
"""Standalone check of the lower-bound witness for f(102) = R(C4, K_{1,102}) = 113.

The witness is a graph on 112 vertices. We confirm:
  * it is simple (no loops, no repeated edges, endpoints in range);
  * it has no C4: no two distinct vertices have 2 or more common neighbours;
  * its minimum degree is 10.
The complement then has maximum degree 112 - 1 - 10 = 101, so it has no K_{1,102}.
Together with the absence of C4 in G, this 2-colouring of K_112 shows R(C4, K_{1,102}) > 112.

Upper bound (not computed here): a C4-free graph on 113 vertices with minimum degree >= 11 must be
11-regular, and 113 * 11 is odd. See README.md.
Usage: python3 check.py [witness_N112_delta10.txt]
"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import sys
from itertools import combinations

path = sys.argv[1] if len(sys.argv) > 1 else "witness_N112_delta10.txt"
with open(path) as fh:
    n, m = map(int, fh.readline().split())
    edges = [tuple(map(int, line.split())) for line in fh if line.strip()]
assert len(edges) == m, f"header says {m} edges, file has {len(edges)}"
adj = [set() for _ in range(n)]
for u, v in edges:
    assert 0 <= u < n and 0 <= v < n and u != v, f"bad edge {(u, v)}"
    assert v not in adj[u], f"repeated edge {(u, v)}"
    adj[u].add(v); adj[v].add(u)
max_codeg = max(len(adj[a] & adj[b]) for a, b in combinations(range(n), 2))
mindeg = min(len(a) for a in adj)
print(f"n={n} edges={m} min_degree={mindeg} max_degree={max(len(a) for a in adj)} max_common_neighbours={max_codeg}")
ok = n == 112 and max_codeg <= 1 and mindeg >= 10
print("C4-free:", max_codeg <= 1, "| complement max degree:", n - 1 - mindeg, "(< 102 required)")
print("RESULT:", "PASS -> R(C4,K_{1,102}) >= 113" if ok else "FAIL")
sys.exit(0 if ok else 1)
