"""own exact values of ex(m,n) for small cells by the plain encoding: SAT at k with checked graph, UNSAT at k+1.  Resumable; writes own_ex.json"""
import time, json, sys
import rlib; from rlib import *
t=time.time(); F='own_ex.json'; D={}
if os.path.exists(F): D={tuple(map(int,k.split(','))):v for k,v in json.load(open(F)).items()}
g=lambda m,n:D[min(m,n),max(m,n)] if min(m,n)>0 else 0
try:
    for s in range(2,int(sys.argv[1])+1):
        for m in range(1,s//2+1):
            n=s-m
            if (m,n) in D: continue
            if time.time()-t>float(sys.argv[2]): raise TimeoutError
            k=max(g(m-1,n)+1 if m>1 else n, g(m,n-1)+1 if m<n else 1)
            while k<=m*n:
                if m>1 and (k-k//m>g(m-1,n) or k-k//n>g(m,n-1)): break      # min-degree deletion
                G=plain_sat(m,n,k)
                if G is None: break
                assert girth8(G,n) and edges(G)==k; k+=1
            D[m,n]=k-1
        print(s,[(m,s-m,D[m,s-m]) for m in range(1,s//2+1)],'%.0fs'%(time.time()-t),flush=True)
finally: json.dump({'%d,%d'%k:v for k,v in D.items()},open(F,'w'))
