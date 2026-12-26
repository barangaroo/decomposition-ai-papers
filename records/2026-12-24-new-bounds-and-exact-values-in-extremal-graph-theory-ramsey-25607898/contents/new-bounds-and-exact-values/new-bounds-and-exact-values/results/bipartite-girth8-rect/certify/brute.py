#!/usr/bin/env python3
"""Exhaustive branch-and-bound for ex(m,n;{C4,C6}) on tiny m,n (no SAT, no
symmetry breaking). Edge (i,j) may be added iff i and j are at distance > 5."""
import sys
m, n = map(int, sys.argv[1:3])
cells = [(i, j) for i in range(m) for j in range(n)]
radj = [0] * m; cadj = [0] * n
best = 0
def near(i, j):
    # is column j within distance 5 of row i? (paths of length 1,3,5)
    R = 1 << i; C = 0
    for _ in range(3):
        nc = 0
        for r in range(m):
            if R >> r & 1: nc |= radj[r]
        C |= nc
        if C >> j & 1: return True
        nr = 0
        for c in range(n):
            if nc >> c & 1: nr |= cadj[c]
        R |= nr
    return False
def rec(p, e):
    global best
    if e > best: best = e
    if p == len(cells) or e + len(cells) - p <= best: return
    i, j = cells[p]
    if not near(i, j):
        radj[i] |= 1 << j; cadj[j] |= 1 << i
        rec(p + 1, e + 1)
        radj[i] &= ~(1 << j); cadj[j] &= ~(1 << i)
    rec(p + 1, e)
rec(0, 0)
print(m, n, best)
