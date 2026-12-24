#!/usr/bin/env python3
"""Coarse cubes: fix the profile and the p-degree of every row only (PLEVEL.md)."""
import sys, itertools
import rowtypes as R
def pdists(m,n,E,prof):
    """(sizes, allowed types, [ {p:count} ]) with sum p = W, sum(1+p+p^2) - Q <= m^2"""
    sizes,T=R.row_types(m,n,E,prof); T=R.local_prune(m,sizes,T)
    W=2*(n-len(prof))+sum(d*(d-1) for d in prof); Q=2*(n-len(prof))+sum(d*(d-1)**2 for d in prof)
    ps=sorted({t[2] for t in T}); out=[]
    cap=m*m-m-W+Q
    def rec(i,rows,w,sq,cur):
        if sq>cap: return
        if i==len(ps):
            if rows==0 and w==0: out.append({p:c for p,c in cur if c})
            return
        p=ps[i]
        if rows and (w<p*rows or (rows*ps[-1]<w)): return
        if rows and sq*rows+w*w>cap*rows-20*rows: return      # Cauchy-Schwarz
        for c in range(rows+1):
            if w-c*p<0: break
            rec(i+1,rows-c,w-c*p,sq+c*p*p,cur+[(p,c)])
    rec(0,m,W,0,[])
    # each type count is limited: a p-value needs types whose tallies can sum up; checked by the SAT cube itself
    return sizes,T,out
if __name__=="__main__":
    m,n,E=map(int,sys.argv[1:4]); tot=0
    if "--assume" in sys.argv: R.assume_table()
    for p in R.profiles(m,n,E):
        s,T,o=pdists(m,n,E,p)
        if o: tot+=len(o); print(p,"p-values",sorted({t[2] for t in T}),"cubes",len(o),flush=True)
    print("TOTAL",m,n,E,tot)
    if "-v" in sys.argv:
        for k,v in sorted(R.USED.items()): print(k,v)
