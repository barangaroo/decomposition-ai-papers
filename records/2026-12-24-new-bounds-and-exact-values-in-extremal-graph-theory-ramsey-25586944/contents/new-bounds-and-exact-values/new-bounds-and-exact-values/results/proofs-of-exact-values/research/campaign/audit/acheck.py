#!/usr/bin/env python3
"""Audit witness checker: own graph6 reader; girth by BFS from every vertex; bipartition sizes from the graph itself."""
from collections import deque
def g6(s):
    b=[ord(ch)-63 for ch in s.strip().replace('>>graph6<<','')]
    assert all(0<=x<64 for x in b)
    if b[0]<63: n=b[0]; b=b[1:]
    else: assert b[1]<63; n=b[1]*4096+b[2]*64+b[3]; b=b[4:]
    bits=[x>>i&1 for x in b for i in range(5,-1,-1)]
    assert len(b)==(n*(n-1)//2+5)//6
    A=[set() for _ in range(n)]; k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: A[i].add(j); A[j].add(i)
            k+=1
    assert not any(bits[k:])
    return A
def girth(A):
    best=10**9
    for s in range(len(A)):
        d={s:0}; p={s:-1}; q=deque([s])
        while q:
            u=q.popleft()
            for w in A[u]:
                if w not in d: d[w]=d[u]+1; p[w]=u; q.append(w)
                elif w!=p[u]: best=min(best,d[u]+d[w]+1)
    return best
def part_sizes(A,m):
    """2-colour; return a side of size m (choosing component flips), or None"""
    col={}; comps=[]
    for s in range(len(A)):
        if s in col: continue
        col[s]=0; q=[s]; C=[[s],[]]
        while q:
            u=q.pop()
            for w in A[u]:
                if w not in col: col[w]=1-col[u]; C[col[w]].append(w); q.append(w)
                elif col[w]==col[u]: return None
        comps.append(C)
    reach={0:[]}
    for C in comps:
        nr={}
        for k,v in reach.items():
            for t in (0,1): nr.setdefault(k+len(C[t]),v+C[t])
        reach=nr
    return reach.get(m)
def matrix(A,m):
    S=part_sizes(A,m)
    if S is None: return None
    T=[v for v in range(len(A)) if v not in set(S)]
    return [[int(t in A[s]) for t in T] for s in S]
def check_matrix(M,fam):
    m=len(M); n=len(M[0]); A=[set() for _ in range(m+n)]
    for i in range(m):
        for j in range(n):
            if M[i][j]: A[i].add(m+j); A[m+j].add(i)
    assert girth(A)>=(8 if fam=='g8' else 10)
    return sum(map(sum,M))
