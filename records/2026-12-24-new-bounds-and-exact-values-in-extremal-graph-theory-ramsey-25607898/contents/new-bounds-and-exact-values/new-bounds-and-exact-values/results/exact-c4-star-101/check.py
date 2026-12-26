#!/usr/bin/env python3
"""Standalone check of the lower-bound witness for f(101) = R(C4, K_{1,101}) = 112.

The witness is a graph on 111 vertices. We confirm:
  * it is simple (no loops, no repeated edges, endpoints in range);
  * it has no C4: no two distinct vertices have 2 or more common neighbours;
  * its minimum degree is 10.
The complement then has maximum degree 111 - 1 - 10 = 100, so it has no K_{1,101}.
Together with the absence of C4 in G, this 2-colouring of K_111 shows R(C4, K_{1,101}) > 111.

Upper bound (not computed here): Parsons, f(l^2+1) <= l^2+l+2 with l = 10. See README.md.
Usage: python3 check.py [witness_N111_delta10.txt]
"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import sys
from itertools import combinations

path = sys.argv[1] if len(sys.argv) > 1 else "witness_N111_delta10.txt"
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
ok = n == 111 and max_codeg <= 1 and mindeg >= 10
print("C4-free:", max_codeg <= 1, "| complement max degree:", n - 1 - mindeg, "(< 101 required)")
print("RESULT:", "PASS -> R(C4,K_{1,101}) >= 112" if ok else "FAIL")
sys.exit(0 if ok else 1)
