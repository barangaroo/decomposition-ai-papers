#!/usr/bin/env python3
"""Referee 2: own CNF encoder, nothing imported from the thread or from pysat.
A graph is given by B[r][c] (big columns) and g[r,s] (size-2 columns).  Girth >= 10 is written as: any two big columns share
at most one row, g-edge + common big column excluded, and for all rows v<w at most one of
  {v,w on a common column} + {u : v,u common, u,w common, not all three on one column}   holds ("at most one path of length <= 4").
own.build(m,n,prof,rows=[types]) fixes types; build(...,pd=[p per row],allowed={p:set of b-vectors}) leaves them free."""
import itertools
class F:
    def __init__(s): s.n=0; s.c=[]
    def v(s): s.n+=1; return s.n
    def a(s,*l): s.c.append(l)
    def amo(s,L):
        if len(L)<=5:
            for x,y in itertools.combinations(L,2): s.a(-x,-y)
            return
        z=s.v(); H=L[:4]+[z]                       # z: some literal of the tail is true
        for x,y in itertools.combinations(H,2): s.a(-x,-y)
        for x in L[4:]: s.a(-x,z)
        s.amo(L[4:])
    def cnt(s,L,k):
        """two-sided unary counter truncated at k: returns [c1..ck], ci <-> sum >= i (own recurrence, constants kept as vars)"""
        T=s.v(); s.a(T); prev=[T]+[-T]*k
        for x in L:
            cur=[T]
            for i in range(1,k+1):
                y=s.v(); s.a(-prev[i],y); s.a(-x,-prev[i-1],y); s.a(-y,prev[i],x); s.a(-y,prev[i],prev[i-1]); cur.append(y)
            prev=cur
        return prev[1:]
    def eq(s,L,k):
        c=s.cnt(L,k+1)
        if k: s.a(c[k-1])
        s.a(-c[k])
    def le(s,W,k):
        """weighted sum of (lit,weight) <= k : forward unary dynamic program"""
        if sum(w for _,w in W)<=k: return
        prev={0:None}; T=s.v(); s.a(T); prev=[T]+[None]*k     # prev[j]: sum so far >= j (one-sided)
        for x,w in W:
            cur=[T]+[None]*k
            for j in range(1,k+1):
                src=[]
                if prev[j]: src.append((prev[j],))
                q=max(0,j-w)
                if prev[q]: src.append((x,prev[q]))
                if src:
                    cur[j]=s.v()
                    for t in src: s.a(*[-l for l in t],cur[j])
            for j in range(max(0,k+1-w),k+1):
                if prev[j]: s.a(-x,-prev[j])
            prev=cur
    def text(s): return "p cnf %d %d\n"%(s.n,len(s.c))+"".join(" ".join(map(str,c))+" 0\n" for c in s.c)
def build(m,n,prof,rows=None,pd=None,allowed=None,ball=True,sym=True):
    f=F(); K=len(prof); sz=sorted(set(prof))[::-1]; R=range(m)
    if rows is not None: pd=[t[0]+sum(b*(d-1) for b,d in zip(t[1:],sz)) for t in rows]
    B=[[f.v() for _ in prof] for _ in R]; g={}
    for r,s in itertools.combinations(R,2): g[r,s]=g[s,r]=f.v()
    for c in range(K): f.eq([B[r][c] for r in R],prof[c])
    for r in R:
        if rows is not None:
            f.eq([g[r,s] for s in R if s!=r],rows[r][0])
            for d,b in zip(sz,rows[r][1:]): f.eq([B[r][c] for c in range(K) if prof[c]==d],b)
        else:
            sel=[]; cc=[]                             # one selector per allowed vector; s follows from p
            for d in sz:
                L=[B[r][c] for c in range(K) if prof[c]==d]; cc.append(f.cnt(L,len(L)))
            for b in sorted(allowed[pd[r]]):
                x=f.v(); sel.append(x)
                for c,k in zip(cc,b):
                    if k: f.a(-x,c[k-1])
                    if k<len(c): f.a(-x,-c[k])
            f.a(*sel)
    A={}
    for r,s in itertools.combinations(R,2):
        cm=[]
        for c in range(K):
            x=f.v(); f.a(-x,B[r][c]); f.a(-x,B[s][c]); f.a(x,-B[r][c],-B[s][c]); cm.append(x)
        for x in cm: f.a(-x,-g[r,s])
        f.amo(cm); y=f.v(); A[r,s]=A[s,r]=y; f.a(-y,g[r,s],*cm)
        for x in cm+[g[r,s]]: f.a(-x,y)
    S={}
    for t in itertools.combinations(R,3):          # all three on one big column
        y=f.v(); S[t]=y; W=[]
        for c in range(K):
            x=f.v(); W.append(x); f.a(-x,y)
            for r in t: f.a(-x,B[r][c])
            f.a(x,*[-B[r][c] for r in t])
        f.a(-y,*W)
    for v,w in itertools.combinations(R,2):
        L=[A[v,w]]
        for u in R:
            if u in(v,w): continue
            x=f.v(); f.a(x,-A[v,u],-A[u,w],S[tuple(sorted((u,v,w)))]); L.append(x)
        f.amo(L)
    for v in R:
        f.eq([A[v,u] for u in R if u!=v],pd[v])
        if ball:      # rows at distance 2 and 4: 1+p(v)+sum_u (p(u)-(|j|-1)) <= m
            if rows is not None:
                k=m-1+rows[v][0]+sum(b*(d-1)**2 for b,d in zip(rows[v][1:],sz))
                f.le([(A[v,u],1+pd[u]) for u in R if u!=v],k)
            else:     # one-sided per-row bound with the selector-free form: add (|j|-1)(|j|-2) per missing big column
                ww=[(d-1)*(d-2) for d in prof]
                f.le([(A[v,u],1+pd[u]) for u in R if u!=v]+[(-B[v][c],ww[c]) for c in range(K)],m-1+pd[v]+sum(ww))
    if sym:
        def geq(X,Y,e):                    # X >=lex Y under "still equal" literal e ; returns new equality literal
            for x,y in zip(X,Y):
                p=(-e,) if e else (); f.a(*p,x,-y); z=f.v(); f.a(*p,-x,-y,z); f.a(*p,x,y,z); e=z
            return e
        for c in range(K-1):
            if prof[c]==prof[c+1]: geq([B[r][c] for r in R],[B[r][c+1] for r in R],None)
        for r in range(m-1):
            if (rows[r]==rows[r+1]) if rows is not None else pd[r]==pd[r+1]:
                e=geq(B[r],B[r+1],None); O=[c for c in R if c not in(r,r+1)]
                geq([g[r,c] for c in O],[g[r+1,c] for c in O],e)
    return f,B,g
