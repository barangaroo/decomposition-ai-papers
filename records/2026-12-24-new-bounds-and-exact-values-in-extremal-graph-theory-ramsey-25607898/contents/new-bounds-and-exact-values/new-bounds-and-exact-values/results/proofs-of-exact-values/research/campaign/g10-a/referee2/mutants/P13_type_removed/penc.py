#!/usr/bin/env python3
"""CNF of a coarse cube: profile + p-degree of every row; the row types stay free inside the allowed list (PLEVEL.md)."""
import itertools, sys
from henc import Enc
def counter(E,vec,T):
    """exact unary counter: ge[t] <-> sum vec >= t, t=1..T"""
    prev=[None]+[False]*T
    for v in vec:
        cur=[None]
        for t in range(1,T+1):
            a,b=prev[t],prev[t-1]
            if b is False: cur.append(a); continue
            if a is False and b is None: cur.append(v); continue
            w=E.new()
            if a is not False: E.add([-a,w])
            E.add([-v,w]+([] if b is None else [-b]))
            r=[] if a is False else [a]
            E.add([-w,v]+r)
            if b is not None: E.add([-w,b]+r)
            cur.append(w)
        prev=cur
    return prev
def build(m,n,prof,pdist,sizes,T,sym=True,ball=True):
    """pdist {p:count}; rows sorted by increasing p.  T = allowed types ((s,b..),w,p,sq)."""
    E=Enc(); K=len(prof); R=range(m)
    pd=[p for p in sorted(pdist) for _ in range(pdist[p])]; assert len(pd)==m
    B=[[E.new() for _ in range(K)] for _ in R]
    g={}
    for a,b in itertools.combinations(R,2): g[a,b]=g[b,a]=E.new()
    for i in range(K): E.card([B[a][i] for a in R],prof[i],'eq')
    E.card([g[a,b] for a,b in itertools.combinations(R,2)],n-K,'eq')
    # allowed big-incidence vectors per row; s = p - sum b(d-1) is then forced by the p-degree
    for a in R:
        ok=set(sorted({t[0][1:] for t in T if t[2]==pd[a]})[1:]) or {t[0][1:] for t in T if t[2]==pd[a]}
        mx=[max((b[i] for b in ok),default=0) for i in range(len(sizes))]
        cs=[]
        for i,d in enumerate(sizes):
            lits=[B[a][c] for c in range(K) if prof[c]==d]
            cs.append(counter(E,lits,min(len(lits),mx[i]+1)))
            if len(lits)>mx[i]: E.add([-cs[-1][mx[i]+1]] if cs[-1][mx[i]+1] else [])
        for b in itertools.product(*[range(x+1) for x in mx]):
            if b in ok: continue
            cl=[]
            for i,x in enumerate(b):
                if x>=1: cl.append(-cs[i][x])
                if x+1<len(cs[i]): cl.append(cs[i][x+1])
            E.add(cl)
    P={}
    for a,b in itertools.combinations(R,2):
        cs=[g[a,b]]
        for i in range(K):
            v=E.new(); E.add([-v,B[a][i]]); E.add([-v,B[b][i]]); E.add([v,-B[a][i],-B[b][i]]); cs.append(v)
        for x,y in itertools.combinations(cs,2): E.add([-x,-y])
        q=E.new(); P[a,b]=P[b,a]=q
        for x in cs: E.add([-x,q])
        E.add([-q]+cs)
    for a,b,c in itertools.combinations(R,3):
        for u,v,w in ((a,b,c),(a,c,b),(b,c,a)):
            E.add([-g[u,v],-P[u,w],-P[v,w]])
            for i in range(K): E.add([-B[u][i],-B[v][i],-P[u,w],-P[v,w],B[w][i]])
    for q0,q1,q2,q3 in itertools.combinations(R,4):
        for a,b,c,d in ((q0,q1,q2,q3),(q0,q1,q3,q2),(q0,q2,q1,q3)):
            body=[-P[a,b],-P[b,c],-P[c,d],-P[d,a]]
            E.add(body+[P[a,c]]); E.add(body+[P[b,d]])
    for v in R:
        E.card([P[v,u] for u in R if u!=v],pd[v],'eq')
        # local ball: sum_u P[v,u](1+p(u)) - sum_i B[v][i](d-1)(d-2) <= m-1+p(v)
        if ball:
            w=[(prof[i]-1)*(prof[i]-2) for i in range(K)]
            E.card([P[v,u] for u in R if u!=v for _ in range(1+pd[u])]+[-B[v][i] for i in range(K) for _ in range(w[i])],m-1+pd[v]+sum(w),'le')
    if sym:
        for i in range(K-1):
            if prof[i]==prof[i+1]: E.lex([B[a][i] for a in R],[B[a][i+1] for a in R])
        for a in range(m-1):
            b=a+1
            if pd[a]!=pd[b]: continue
            e=E.lex(B[a],B[b])
            for c in R:
                if c in(a,b): continue
                x,y=g[a,c],g[b,c]; pre=[] if e is None else [-e]
                E.add(pre+[x,-y]); v=E.new(); E.add(pre+[-x,-y,v]); E.add(pre+[x,y,v]); e=v
    return E,B,g
