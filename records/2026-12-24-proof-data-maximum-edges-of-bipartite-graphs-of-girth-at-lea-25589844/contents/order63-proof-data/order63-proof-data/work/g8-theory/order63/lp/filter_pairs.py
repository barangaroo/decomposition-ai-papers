"""Degree-pair filter.  See README.md.  (shortened copy: only the enumeration of pairs)"""
import sys,time,itertools
from bounds import u
from collections import Counter
def seqs(m,n,e):
    out=[]
    def go(j,last,s,pre):
        if j==n:
            if s==e: out.append(tuple(pre))
            return
        for d in range(last,(e-s)//(n-j)+1):
            if s+d<e-u(m,n-j-1): continue
            pre.append(d); go(j+1,d,s+d,pre); pre.pop()
    go(0,0,0,[]); return out
def mk(m,n,e): return lambda a,b: e-u(m-a,n-b)
def pairs_ok(r,c,req):
    pr=[0]; pc=[0]
    for x in r: pr.append(pr[-1]+x)
    for x in c: pc.append(pc[-1]+x)
    return all(pr[a]+pc[b]>=req(a,b) for a in range(len(r)) for b in range(len(c)) if a+b)
