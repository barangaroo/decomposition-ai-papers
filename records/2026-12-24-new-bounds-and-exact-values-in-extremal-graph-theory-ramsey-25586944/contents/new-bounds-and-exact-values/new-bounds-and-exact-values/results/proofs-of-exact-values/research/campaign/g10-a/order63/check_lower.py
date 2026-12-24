#!/usr/bin/env python3
"""Own sparse6 decoder and girth check (stdlib only): check_lower.py FILE.s6 N E [LIMIT]
Checks every graph (or the first LIMIT): N vertices, E distinct edges, bipartite, no cycle shorter than 10.  Prints side sizes and the first graph."""
import sys
from collections import Counter
def s6(l):
    l=l.strip(); assert l[0]==':' ; b=[ord(c)-63 for c in l[1:]]; assert all(0<=x<64 for x in b) 
    if b[0]<63: n=b[0]; b=b[1:]
    else: assert b[1]<63; n=b[1]*4096+b[2]*64+b[3]; b=b[4:]        # long header for n >= 63
    k=max(1,(n-1).bit_length()); bits=[x>>i&1 for x in b for i in range(5,-1,-1)]; v=0; E=[]; p=0
    while p+1+k<=len(bits):
        c=bits[p]; x=int(''.join(map(str,bits[p+1:p+1+k])),2); p+=1+k; v+=c
        if x>=n or v>=n: break
        if x>v: v=x
        else: E.append((x,v))
    return n,E
def check(n,E):
    assert len(set(E))==len(E) and all(a!=b for a,b in E); A=[[] for _ in range(n)]
    for a,b in E: A[a].append(b); A[b].append(a)
    col=[None]*n; free=[]
    for s in range(n):
        if col[s] is None:
            col[s]=0; q=[s]
            for u in q:
                for w in A[u]:
                    if col[w] is None: col[w]=1-col[u]; q.append(w)
                    else: assert col[w]!=col[u],'odd cycle'
            free.append((sum(col[x]==0 for x in q),sum(col[x]==1 for x in q)))
    g=10**9
    for s in range(n):
        d={s:0}; par={s:-1}; q=[s]
        for u in q:
            if d[u]>=5: break
            for w in A[u]:
                if w not in d: d[w]=d[u]+1; par[w]=u; q.append(w)
                elif w!=par[u]: g=min(g,d[u]+d[w]+1)
    return g,free,min(map(len,A))
f,N,M=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); lim=int(sys.argv[4]) if len(sys.argv)>4 else 10**9; C=Counter(); k=0; first=None
for l in open(f):
    if not l.strip() or k>=lim: continue
    n,E=s6(l); g,free,md=check(n,E); assert n==N and len(E)==M and g>=10,(k,n,len(E),g); k+=1; first=first or (l.strip(),E)
    C[(tuple(sorted(free[0])) if len(free)==1 else 'disconnected',md)]+=1
print(f.split('/')[-1],'graphs checked',k,': all have',N,'vertices,',M,'edges, bipartite, no cycle of length < 10'); print('(sides, min degree):',dict(C)); print('first graph:',first[0])
