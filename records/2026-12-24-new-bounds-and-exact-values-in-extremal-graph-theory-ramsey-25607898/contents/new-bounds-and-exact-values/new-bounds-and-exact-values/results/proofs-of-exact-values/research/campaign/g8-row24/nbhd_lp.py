"""Neighbourhood LP for a degree pair (R,C).  One variable per (side, degree, root type) = number of rows/columns with that type.
Equalities: 'cnt' - types of the rows (columns) of degree D add up to their number; 'lab' - every edge (row i, column w) has a label
(degrees of the columns of i, degrees of the rows of w), and counting edges with a given label from the row side and from the column side agrees.
Inequalities (with slack columns): 'two' - pairs of columns (rows) of given degrees sharing a row (column) are at most all pairs (C4-free);
'three' - a row of degree a and a column of degree b are adjacent or joined by at most one path of length 3, never both (girth >= 8), so
edges + 3-paths between the two classes <= R_a C_b.  A 3-path is counted at its middle edge.
Every matrix with these degrees gives a nonnegative integer solution."""
from rooted import types; import bounds
from collections import Counter,defaultdict
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
def model(R,C,m,n,e):
    rq=bounds.table(m,n,e); rt=[list(x) for x in zip(*rq)]
    CR,CC=Counter(R),Counter(C)
    V=[]; rows=defaultdict(dict)
    for side,(A,B,ma,nb,q,CA) in enumerate(((R,C,m,n,rq,CR),(C,R,n,m,rt,CC))):
        for D in CA:
            rows['cnt',side,D]={}       # keep the class-size row even if no type exists (then it reads 0 = size: infeasible)
            for ty in types(A,B,D,ma,nb,q):
                v=len(V); V.append((side,D,ty)); own=tuple(sorted(k for k,_ in ty))   # degrees of my neighbours
                rows['cnt',side,D][v]=1
                for k,t in ty:
                    nb_t=tuple(sorted(t+(D,)))           # neighbour's neighbour degrees
                    # edge label: (row's column-degree multiset, column's row-degree multiset)
                    lab=(own,nb_t) if side==0 else (nb_t,own)
                    r=rows['lab',lab]; r[v]=r.get(v,0)+(1 if side==0 else -1)
    # caps ('<=' rows, each with its own slack column): distance-2 pairs inside a side, and row-column pairs at distance 1 or 3
    cap={}
    for v,(side,D,ty) in enumerate(list(V)):
        own=Counter(k for k,_ in ty); K=sorted(own)
        for x in K:
            for z in K:
                if x<=z:
                    q=own[x]*own[z] if x<z else own[x]*(own[x]-1)//2
                    if q: rows['two',1-side,x,z][v]=q
        if side==0:
            for x in own: r=rows['three',D,x]; r[v]=r.get(v,0)+own[x]
            for k,t in ty:
                for a,p in Counter(t).items():
                    for b in own:
                        q=p*(own[b]-(b==k))
                        if q: r=rows['three',a,b]; r[v]=r.get(v,0)+q
    for k in [k for k in rows if k[0] in('two','three')]:
        if k[0]=='two': Q=(CR,CC)[k[1]]; cap[k]=Q[k[2]]*Q[k[3]] if k[2]<k[3] else Q[k[2]]*(Q[k[2]]-1)//2
        else: cap[k]=CR[k[1]]*CC[k[2]]
        rows[k][len(V)]=1; V.append(('slack',)+k)
    if not V: V.append(('slack','none'))
    keys=list(rows); rhs=[({0:CR,1:CC}[k[1]][k[2]] if k[0]=='cnt' else cap.get(k,0)) for k in keys]
    I=[];J=[];X=[]
    for i,k in enumerate(keys):
        for j,x in rows[k].items(): I.append(i);J.append(j);X.append(x)
    return V,keys,np.array(rhs,float),sp.csr_matrix((X,(I,J)),shape=(len(keys),len(V)))

def solve(V,h,A,zero,cost):
    ub=[0 if i in zero else None for i in range(len(V))]
    return linprog(np.array(cost,float),A_eq=A,b_eq=h,bounds=[(0,u) for u in ub],method='highs')
def farkas(V,keys,h,A,zero):
    """integers y with y.A >= 0 on every column not in zero and y.h < 0, or None"""
    live=[i for i in range(len(V)) if i not in zero]; B=A[:,live].T.tocsr()
    r=linprog(h,A_ub=-B,b_ub=np.zeros(len(live)),bounds=[(-1,1)]*len(keys),method='highs')
    if r.status!=0 or r.fun>-1e-9: return None
    Ac=A.tocsc(); H=[int(x) for x in h]
    for D in (60,1000,10**5,10**7,10**9):
        y=[int(round(x*D)) for x in r.x]; low={}
        for i,k in enumerate(keys):
            if k[0] in('two','three'): y[i]=max(y[i],0)
        for v in live:
            if V[v][0]=='slack': continue
            q=sum(y[i]*int(x) for i,x in zip(Ac.indices[Ac.indptr[v]:Ac.indptr[v+1]],Ac.data[Ac.indptr[v]:Ac.indptr[v+1]])); k=V[v][:2]; low[k]=min(low.get(k,0),q)
        for i,k in enumerate(keys):
            if k[0]=='cnt': y[i]-=low.get((k[1],k[2]),0)
        if sum(a*b for a,b in zip(y,H))<0: return y
    return None
