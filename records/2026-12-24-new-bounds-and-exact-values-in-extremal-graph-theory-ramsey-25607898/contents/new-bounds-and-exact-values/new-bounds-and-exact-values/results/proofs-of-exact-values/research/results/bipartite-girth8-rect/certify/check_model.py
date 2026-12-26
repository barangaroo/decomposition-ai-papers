#!/usr/bin/env python3
"""Independent check of a SAT model: reads solver output ('v' lines), takes the
first m*n variables as the m x n biadjacency matrix, and checks by BFS that the
bipartite graph has girth >= 8 (or is acyclic) and at least k edges.
Usage: check_model.py m n k solver_output.txt   (stdlib only)"""
import sys
from collections import deque
m, n, k = map(int, sys.argv[1:4])
vals = set()
for line in open(sys.argv[4]):
    if line.startswith('v '):
        vals.update(int(t) for t in line.split()[1:] if int(t) > 0)
adj = [[] for _ in range(m + n)]
E = 0
for i in range(m):
    for j in range(n):
        if i * n + j + 1 in vals:
            adj[i].append(m + j); adj[m + j].append(i); E += 1
girth = None
for s in range(m + n):           # shortest cycle via BFS from every vertex
    dist = [-1] * (m + n); par = [-1] * (m + n); dist[s] = 0
    q = deque([s])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if dist[w] < 0:
                dist[w] = dist[u] + 1; par[w] = u; q.append(w)
            elif w != par[u]:
                c = dist[u] + dist[w] + 1
                if girth is None or c < girth: girth = c
print('edges', E, 'girth', girth)
ok = E >= k and (girth is None or girth >= 8)
print('OK' if ok else 'FAIL')
sys.exit(0 if ok else 1)
