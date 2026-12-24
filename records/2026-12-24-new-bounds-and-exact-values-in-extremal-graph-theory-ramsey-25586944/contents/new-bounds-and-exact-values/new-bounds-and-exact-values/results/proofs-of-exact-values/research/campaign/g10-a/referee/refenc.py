#!/usr/bin/env python3
"""Referee encoder (own code; no import of henc.py, no pysat).
Variables: x[a][i] big incidence, g[a,b] size-2 columns, P[a,b]=common column, S[a,b,c]=all three on one big column,
T[v,u,w] (v<w) = v-u-w is a path through two different columns.
Girth >= 10  <=>  no two rows share two columns, and for each v<w:  P[v,w] + #{u: T[v,u,w]} <= 1.
 (=>) P and T, or two T's, for the same pair (v,w) give a cycle of length <= 8.
 (<=) a 6-cycle a,b,c gives P[a,c] and T[a,b,c]; an 8-cycle a,b,c,d gives T[a,b,c] and T[a,d,c] unless a shorter cycle exists.
Cardinalities: own sequential counters.  Nothing from Lemmas 2,3,4 is encoded except the cube's exact row types.
sym: 0 none; 1 plain lex order of equal-size big columns only; 2 rows of equal type sorted by B-part only (no g ties) + big columns lex sorted; 3 the same with g tie-break"""
import sys,itertools
class C:
    def __init__(s): s.n=0; s.c=[]
    def v(s): s.n+=1; return s.n
    def a(s,*l): s.c.append(l)
    def count(s,L,lo,hi):
        """lo <= sum L <= hi ; full two-sided counter, r[j] <-> at least j among prefix"""
        if hi<0 or lo>len(L): s.a(); return
        prev=[]   # prev[j-1] = at least j
        for i,x in enumerate(L):
            cur=[s.v() for _ in range(min(i+1,hi+1))]
            for j in range(1,len(cur)+1):
                c=cur[j-1]; up=prev[j-1] if j<=len(prev) else None
                dn=True if j==1 else (prev[j-2] if j-1<=len(prev) else None)
                # c <-> up or (dn and x)
                if up: s.a(-up,c)
                if dn is True: s.a(-x,c); s.a(-c,x,*([up] if up else []))
                elif dn: s.a(-dn,-x,c); s.a(-c,x,*([up] if up else [])); s.a(-c,dn)
                else: s.a(-c)
            prev=cur
        if hi<len(L): s.a(-prev[hi])
        if lo>0: s.a(prev[lo-1])
    def lexge(s,A,B):
        e=None
        for a,b in zip(A,B):
            p=[] if e is None else [-e]
            s.a(*p,a,-b); w=s.v(); s.a(*p,-a,-b,w); s.a(*p,a,b,w); e=w
def encode(m,prof,rows,sym=0,pdeg=True,ball=False):
    """prof: sizes of big columns; rows: list of (s,b_size1,..) sizes decreasing"""
    F=C(); K=len(prof); sz=sorted(set(prof),reverse=True); R=range(m)
    x=[[F.v() for _ in range(K)] for _ in R]; g={}; P={}
    for a in R:
        for b in range(a): g[a,b]=g[b,a]=F.v(); P[a,b]=P[b,a]=F.v()
    for a in R:
        F.count([g[a,b] for b in R if b!=a],rows[a][0],rows[a][0])
        for k,d in enumerate(sz): F.count([x[a][i] for i in range(K) if prof[i]==d],rows[a][k+1],rows[a][k+1])
    for i in range(K): F.count([x[a][i] for a in R],prof[i],prof[i])
    both={}
    for a in R:
        for b in range(a):
            for i in range(K):
                w=F.v(); both[a,b,i]=both[b,a,i]=w; F.a(-w,x[a][i]); F.a(-w,x[b][i]); F.a(w,-x[a][i],-x[b][i])
            L=[g[a,b]]+[both[a,b,i] for i in range(K)]
            F.count(L,0,1)
            for y in L: F.a(-y,P[a,b])
            F.a(-P[a,b],*L)
    S={}
    for t in itertools.combinations(R,3):
        a,b,c=t; w=F.v(); S[t]=w; L=[]
        for i in range(K):
            z=F.v(); F.a(-z,both[a,b,i]); F.a(-z,x[c][i]); L.append(z)   # z -> all three on i
        F.a(-w,*L)                                                       # S true needs a witness column
    for v in R:
        for w in range(v+1,m):
            L=[P[v,w]]
            for u in R:
                if u in(v,w): continue
                t=F.v(); F.a(-P[v,u],-P[u,w],S[tuple(sorted((v,u,w)))],t); L.append(t)
            F.count(L,0,1)
    if pdeg:
        for a in R:
            p=rows[a][0]+sum(b*(d-1) for b,d in zip(rows[a][1:],sz)); F.count([P[a,b] for b in R if b!=a],p,p)
    if ball:
        # Lemma 3 (local), re-derived in REFEREE.md: sum_{u~v} (1+p(u)) <= m-1+sq(v)
        pp=[r[0]+sum(b*(d-1) for b,d in zip(r[1:],sz)) for r in rows]
        for v in R: F.count([P[v,u] for u in R if u!=v for _ in range(1+pp[u])],0,m-1+rows[v][0]+sum(b*(d-1)**2 for b,d in zip(rows[v][1:],sz)))
    if sym>=1:
        # swapping equal-size columns: matrix with column i and i+1 lex-sorted (maximal over column permutations alone)
        for i in range(K-1):
            if prof[i]==prof[i+1]: F.lexge([x[a][i] for a in R],[x[a][i+1] for a in R])
    if sym>=2:
        for a in range(m-1):
            if rows[a]==rows[a+1]:
                o=[c for c in R if c not in(a,a+1)] if sym==3 else []
                F.lexge(x[a]+[g[a,c] for c in o],x[a+1]+[g[a+1,c] for c in o])
    return F,x,g
def write(F,path):
    with open(path,"w") as f:
        f.write("p cnf %d %d\n"%(F.n,len(F.c))); f.writelines(" ".join(map(str,c))+" 0\n" if c else "0\n" for c in F.c)
