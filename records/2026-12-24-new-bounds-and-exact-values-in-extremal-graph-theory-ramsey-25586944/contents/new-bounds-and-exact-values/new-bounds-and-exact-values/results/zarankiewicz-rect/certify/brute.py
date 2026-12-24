# independent brute force z(m,n;2,2): rows as bitmasks, pairwise |r_a & r_b| <= 1.
# rows in non-increasing integer order (row permutation symmetry only) + simple bound.
import sys
from functools import lru_cache
m,n=map(int,sys.argv[1:3])
masks=list(range(1<<n)); pc=[bin(x).count('1') for x in masks]
best=0
def dfs(k,rows,s,maxr):
    global best
    if s>best: best=s
    if k==m: return
    if s+(m-k)*n<=best: return
    for r in range(maxr,-1,-1):
        if s+pc[r]*(m-k)<=best: continue
        if all(pc[r&q]<=1 for q in rows):
            rows.append(r); dfs(k+1,rows,s+pc[r],r); rows.pop()
dfs(0,[],0,(1<<n)-1)
print(m,n,best)
