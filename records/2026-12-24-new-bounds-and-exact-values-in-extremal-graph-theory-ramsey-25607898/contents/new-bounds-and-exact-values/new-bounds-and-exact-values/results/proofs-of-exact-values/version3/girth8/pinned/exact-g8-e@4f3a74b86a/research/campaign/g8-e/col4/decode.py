import itertools
from collections import Counter
def lines_of(M, val):
    """joins -> maximal cliques as lines, independent of the encoder: only the P variables (first M(M-1)/2) are read"""
    P={}; k=0
    for i,j in itertools.combinations(range(M),2): k+=1; P[i,j]=P[j,i]=k in val
    L={tuple(sorted([i,j]+[w for w in range(M) if w not in(i,j) and P[i,w] and P[j,w]])) for i,j in itertools.combinations(range(M),2) if P[i,j]}
    return sorted(L)
def girth8(M,L):
    adj={}
    for j,l in enumerate(L):
        for i in l: adj.setdefault(('r',i),set()).add(('c',j)); adj.setdefault(('c',j),set()).add(('r',i))
    for s in adj:
        d={s:0}; par={s:None}; q=[s]
        for u in q:
            for v in adj[u]:
                if v==par[u]: continue
                if v in d:
                    if d[u]+d[v]+1<8: return False
                else: d[v]=d[u]+1; par[v]=u; q.append(v)
    return True
def report(M,val):
    L=lines_of(M,val); return dict(columns=len(L),edges=sum(map(len,L)),sizes=dict(Counter(map(len,L))),rows=dict(Counter(sum(i in l for l in L) for i in range(M))),girth8=girth8(M,L)),L
