#!/usr/bin/env python3
"""Hypergraph CNF for one cube (profile, row-type distribution).  See README for the proofs.
Usage: henc.py m n PROFILE DIST out.cnf
  PROFILE  big column sizes, e.g. 4,3,3      DIST  s.b1.b2xCOUNT;...  (b_i per distinct size, decreasing)
Rows 0..m-1 are listed type by type in the order of DIST.  Variables:
  B[a][i]  row a lies on big column i          g[a][b] (a<b)  {a,b} is a size-2 column
  p[a][b]  a,b lie on a common column
"""
import itertools, sys
from pysat.card import CardEnc, EncType

class Enc:
    def __init__(s): s.nv=0; s.cl=[]
    def new(s): s.nv+=1; return s.nv
    def add(s,c): s.cl.append(list(c))
    def card(s,lits,k,kind):
        """kind: 'eq' or 'le'.  Literals may repeat (weights)."""
        if kind=='eq' and len(lits)<k: s.add([]); return
        if kind=='le' and k>=len(lits): return
        if k<0: s.add([]); return
        if k==0:
            for l in lits: s.add([-l])
            return
        if kind=='eq' and len(lits)==k:
            for l in lits: s.add([l])
            return
        f=CardEnc.equals if kind=='eq' else CardEnc.atmost
        et=EncType.seqcounter if len(lits)*k<400 else EncType.totalizer
        c=f(lits=lits,bound=k,top_id=s.nv,encoding=et)
        s.nv=max(s.nv,c.nv)
        for q in c.clauses: s.add(q)
    def lex(s,A,B):
        """A >=lex B; returns a literal implied true when A==B (None if the vectors are empty)"""
        e=None
        for a,b in zip(A,B):
            pre=[] if e is None else [-e]
            s.add(pre+[a,-b])
            v=s.new(); s.add(pre+[-a,-b,v]); s.add(pre+[a,b,v]); e=v
        return e
    def write(s,path):
        with open(path,"w") as f:
            f.write("p cnf %d %d\n"%(s.nv,len(s.cl)))
            f.writelines(" ".join(map(str,c+[0]))+"\n" for c in s.cl)

def parse(prof,dist):
    prof=tuple(int(x) for x in prof.split(",")) if prof not in("","-") else ()
    d=[]
    for t in dist.split(";"):
        a,c=t.split("x"); d.append((tuple(int(y) for y in a.split(".")),int(c)))
    return prof,d
def fmt(prof,d):
    return ",".join(map(str,prof)) or "-", ";".join(".".join(map(str,t))+"x%d"%c for t,c in d)

def build(m,n,prof,dist,sym=True,ball=True):
    E=Enc(); K=len(prof); sizes=sorted(set(prof),reverse=True)
    assert tuple(sorted(prof,reverse=True))==tuple(prof)
    rows=[t for t,c in dist for _ in range(c)]; assert len(rows)==m
    pd=[t[0]+sum(b*(d-1) for b,d in zip(t[1:],sizes)) for t in rows]
    sq=[t[0]+sum(b*(d-1)**2 for b,d in zip(t[1:],sizes)) for t in rows]
    R=range(m)
    B=[[E.new() for _ in range(K)] for _ in R]
    g={}
    for a,b in itertools.combinations(R,2): g[a,b]=g[b,a]=E.new()
    # exact degrees
    for a in R:
        E.card([g[a,b] for b in R if b!=a],rows[a][0],'eq')
        for d,bn in zip(sizes,rows[a][1:]): E.card([B[a][i] for i in range(K) if prof[i]==d],bn,'eq')
    for i in range(K): E.card([B[a][i] for a in R],prof[i],'eq')
    # common columns, C4
    P={}
    for a,b in itertools.combinations(R,2):
        cs=[g[a,b]]
        for i in range(K):
            v=E.new(); E.add([-v,B[a][i]]); E.add([-v,B[b][i]]); E.add([v,-B[a][i],-B[b][i]]); cs.append(v)
        for x,y in itertools.combinations(cs,2): E.add([-x,-y])
        q=E.new(); P[a,b]=P[b,a]=q
        for x in cs: E.add([-x,q])
        E.add([-q]+cs)
    # C6: three pairwise adjacent rows lie on one (big) column
    for a,b,c in itertools.combinations(R,3):
        for u,v,w in ((a,b,c),(a,c,b),(b,c,a)):
            E.add([-g[u,v],-P[u,w],-P[v,w]])
            for i in range(K): E.add([-B[u][i],-B[v][i],-P[u,w],-P[v,w],B[w][i]])
    # C8
    for q0,q1,q2,q3 in itertools.combinations(R,4):
        for a,b,c,d in ((q0,q1,q2,q3),(q0,q1,q3,q2),(q0,q2,q1,q3)):
            body=[-P[a,b],-P[b,c],-P[c,d],-P[d,a]]
            E.add(body+[P[a,c]]); E.add(body+[P[b,d]])
    # p-degree and Moore ball (Lemma 3): sum_u P[v,u](1+p(u)) <= m-1+sq(v)
    for v in R:
        E.card([P[v,u] for u in R if u!=v],pd[v],'eq')
        if ball: E.card([P[v,u] for u in R if u!=v for _ in range(1+pd[u])],m-1+sq[v],'le')
    if sym:
        for i in range(K-1):
            if prof[i]==prof[i+1]: E.lex([B[a][i+1] for a in R],[B[a][i] for a in R])
        for a in range(m-1):
            b=a+1
            if rows[a]!=rows[b]: continue
            idx=[i for i in range(K) if rows[a][1+sizes.index(prof[i])]]
            e=E.lex([B[a][i] for i in idx],[B[b][i] for i in idx])
            for c in R:
                if c in(a,b): continue
                x,y=g[a,c],g[b,c]; pre=[] if e is None else [-e]
                E.add(pre+[x,-y]); v=E.new(); E.add(pre+[-x,-y,v]); E.add(pre+[x,y,v]); e=v
    return E,B,g

if __name__=="__main__":
    m,n=int(sys.argv[1]),int(sys.argv[2]); prof,d=parse(sys.argv[3],sys.argv[4])
    # consistency of the arguments with (m,n)
    sizes=sorted(set(prof),reverse=True)
    assert sum(c for _,c in d)==m and sum(c*t[0] for t,c in d)==2*(n-len(prof))
    assert all(sum(c*t[1+i] for t,c in d)==s*prof.count(s) for i,s in enumerate(sizes))
    build(m,n,prof,d)[0].write(sys.argv[5])
