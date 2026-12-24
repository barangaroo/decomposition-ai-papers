#!/usr/bin/env python3
"""Referee: independent profile enumeration (does not import profiles.py).
Recursion over multiplicities of sizes m..3, no pruning except the exact edge/column count.
plain bound: sum w^2 >= balanced value;  refined: rows on a column of size s have w>=s-1.
min sum of squares is computed by an exact DP, not a greedy."""
import sys
from functools import lru_cache

def msq(m, W, s):
    """min sum w_i^2, m integers >=0, sum W, s of them >= s-1 (exact DP); None if infeasible"""
    INF = 10**9
    best = [0] + [INF]*W
    for i in range(m):
        lo = s-1 if i < s else 0
        best = [min((best[t-w]+w*w for w in range(lo, min(t, 60)+1)), default=INF) for t in range(W+1)]
    return best[W] if best[W] < INF else None

def enum(m, n, E):
    out = []
    def rec(size, cols, edges, acc):          # excess over 2 per column
        if size == 2:
            if edges == 0: out.append({**acc, 2: cols})
            return
        for k in range(min(cols, edges//(size-2))+1):
            rec(size-1, cols-k, edges-k*(size-2), {**acc, size: k} if k else acc)
    rec(m, n, E-2*n, {})
    return out

for m, n, E in ((19,28,63), (20,28,65), (20,30,68)):
    allp = enum(m, n, E); plain = []; ref = []
    for p in allp:
        W = sum(c*k*(k-1) for k, c in p.items()); Q = sum(c*k*(k-1)**2 for k, c in p.items())
        q0, r = divmod(W, m)
        if m+W+(m-r)*q0*q0+r*(q0+1)**2-Q <= m*m: plain.append(p)
        s = max(p); mm = msq(m, W, s)
        # slack straight from the statement for several q
        if mm is not None and m+W+mm-Q <= m*m:
            q = W//m
            ref.append((p, W, q, m*m-m-W+Q-(2*q+1)*W+q*(q+1)*m))
    print((m,n,E), "partitions", len(allp), "plain survivors", len(plain), plain)
    for r in ref: print("   refined survivor", r)
