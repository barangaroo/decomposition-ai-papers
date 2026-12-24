"""Level 2/3: joint system for a column sequence c (P rows, L cols) and a row sequence r.
Variables z>=0 integer: x_t rows of type t (over column classes), y_u columns of type u (over row classes),
f_tu ones lying in a type-t row and type-u column.  build() returns (names, eqs, ineqs): lists of (dict var->coef, rhs)."""
from itertools import combinations
import numpy as np, highspy
from sweep1 import types, C2
def cls(s):
    ks=sorted(set(s),reverse=True); return ks,[s.count(k) for k in ks]
def subsets(n):
    for m in range(1,1<<n): yield [i for i in range(n) if m>>i&1]
def build(P,L,e,c,r,U,flows=True):
    ks,ns=cls(c); rs,Ns=cls(r); K=len(ks); R=len(rs); ki={k:i for i,k in enumerate(ks)}; ri={d:i for i,d in enumerate(rs)}
    X=[t for t in types(P,L,e,ks,ns,U) if sum(t) in ri]; Y=[u for u in types(L,P,e,rs,Ns,U) if sum(u) in ki]
    if K>1 or 1:
        # a row of degree d and a column of degree k: nothing more here
        pass
    v={}; 
    for t in X: v['x',t]=len(v)
    for u in Y: v['y',u]=len(v)
    F=[]
    if flows:
        for t in X:
            for u in Y:
                if t[ki[sum(u)]] and u[ri[sum(t)]]: v['f',t,u]=len(v); F.append((t,u))
    eq=[];le=[]
    for d,N in zip(rs,Ns): eq.append(({v['x',t]:1 for t in X if sum(t)==d},N))
    for k,n in zip(ks,ns): eq.append(({v['y',u]:1 for u in Y if sum(u)==k},n))
    for i,k in enumerate(ks): eq.append(({v['x',t]:t[i] for t in X if t[i]},k*ns[i]))
    for i,d in enumerate(rs): eq.append(({v['y',u]:u[i] for u in Y if u[i]},d*Ns[i]))
    for i,k in enumerate(ks):
        for j,d in enumerate(rs):
            q={v['x',t]:t[i] for t in X if sum(t)==d and t[i]}
            for u in Y:
                if sum(u)==k and u[j]: q[v['y',u]]=-u[j]
            eq.append((q,0))
    for T,nn,z in ((X,ns,'x'),(Y,Ns,'y')):
        for i in range(len(nn)):
            le.append(({v[z,t]:C2(t[i]) for t in T if t[i]>1},C2(nn[i])))
            for j in range(i): le.append(({v[z,t]:t[i]*t[j] for t in T if t[i]*t[j]},nn[i]*nn[j]))
    for A in subsets(K):
        for B in subsets(R):
            na=sum(ns[i] for i in A); nb=sum(Ns[j] for j in B); BB={rs[j] for j in B}
            b=U(nb,na)
            if b<min(sum(ks[i]*ns[i] for i in A),sum(rs[j]*Ns[j] for j in B)):
                le.append(({v['x',t]:sum(t[i] for i in A) for t in X if sum(t) in BB and any(t[i] for i in A)},b))
    if flows:
        byt={t:[] for t in X}; byu={u:[] for u in Y}
        for t,u in F: byt[t].append(u); byu[u].append(t)
        for t in X:
            d=ri[sum(t)]
            for i,k in enumerate(ks):
                if t[i]:
                    q={v['f',t,u]:1 for u in byt[t] if sum(u)==k}; q[v['x',t]]=-t[i]; eq.append((q,0))
            for j in range(R):
                q={v['f',t,u]:u[j]-(j==d) for u in byt[t] if u[j]-(j==d)}; q[v['x',t]]=-(Ns[j]-(j==d)); le.append((q,0))
        for u in Y:
            k=ki[sum(u)]
            for j,d in enumerate(rs):
                if u[j]:
                    q={v['f',t,u]:1 for t in byu[u] if sum(t)==d}; q[v['y',u]]=-u[j]; eq.append((q,0))
            for i in range(K):
                q={v['f',t,u]:t[i]-(i==k) for t in byu[u] if t[i]-(i==k)}; q[v['y',u]]=-(ns[i]-(i==k)); le.append((q,0))
    return list(v),eq,le
def solve(sys_,mip=False,tl=20):
    names,eq,le=sys_
    if any(not q and b for q,b in eq) or any(not q and b<0 for q,b in le): return 'INF'
    h=highspy.Highs(); h.silent(); h.setOptionValue('time_limit',float(tl)); h.setOptionValue('threads',1)
    n=len(names); 
    if n==0: return 'INF'
    lp=highspy.HighsLp(); lp.num_col_=n; lp.num_row_=len(eq)+len(le)
    lp.col_cost_=np.zeros(n); lp.col_lower_=np.zeros(n); lp.col_upper_=np.full(n,highspy.kHighsInf)
    inf=highspy.kHighsInf
    lp.row_lower_=np.array([b for q,b in eq]+[-inf]*len(le),float); lp.row_upper_=np.array([b for q,b in eq]+[b for q,b in le],float)
    st=[0];ix=[];va=[]
    for q,b in eq+le: ix+=q.keys(); va+=q.values(); st.append(len(ix))
    lp.a_matrix_.format_=highspy.MatrixFormat.kRowwise; lp.a_matrix_.start_=np.array(st,np.int32); lp.a_matrix_.index_=np.array(ix,np.int32); lp.a_matrix_.value_=np.array(va,float)
    if mip: lp.integrality_=[highspy.HighsVarType.kInteger]*n
    h.passModel(lp); h.run(); s=h.getModelStatus()
    if s==highspy.HighsModelStatus.kInfeasible: return 'INF'
    if s==highspy.HighsModelStatus.kOptimal: return {names[i]:round(x,4) for i,x in enumerate(h.getSolution().col_value) if x>1e-6}
    return 'TIME' if mip else 'LP?'
