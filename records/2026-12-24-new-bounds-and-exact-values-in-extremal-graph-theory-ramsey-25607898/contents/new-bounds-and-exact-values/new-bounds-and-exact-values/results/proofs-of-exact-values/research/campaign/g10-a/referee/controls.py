#!/usr/bin/env python3
"""SAT controls + over-constraint test.  Every graph in certs/ with all column degrees >=2 (either side as rows, m<=MAXM) is relabelled
by adjacent swaps to a labelling that satisfies the thread's ordering, then plugged in as unit clauses:
their CNF (sym+ball) and mine must be SAT.  With 'free', the CNFs are also solved without the units."""
import sys,os,glob,re,subprocess,itertools
from collections import Counter
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),".."))
import refenc,recount
W="/tmp/claude-0/s/351210180451/scratchpad/ref/"; CAD="/home/user/decomposition.ai/research/f42-work/bin/cadical"
def g6(f):
    b=open(f,"rb").read().split()[0]; b=b[10:] if b.startswith(b">>graph6<<") else b
    N=b[0]-63; assert N<63; bits=[(c-63)>>k&1 for c in b[1:] for k in range(5,-1,-1)]; ed=[];i=0
    for v in range(1,N):
        for u in range(v):
            if bits[i]: ed.append((u,v))
            i+=1
    return N,ed
def girth(N,ed):
    A=[[] for _ in range(N)]
    for u,v in ed: A[u].append(v);A[v].append(u)
    best=999
    for u,v in ed:   # shortest u-v path avoiding edge uv
        D={u:0};q=[u]
        for z in q:
            for w in A[z]:
                if (z==u and w==v) or w in D: continue
                D[w]=D[z]+1;q.append(w)
        if v in D: best=min(best,D[v]+1)
    return best
def sides(N,ed,a):
    A=[[] for _ in range(N)]
    for u,v in ed: A[u].append(v);A[v].append(u)
    col={};comp=[]
    for s in range(N):
        if s in col: continue
        col[s]=0;q=[s]
        for z in q:
            for w in A[z]:
                if w in col: assert col[w]!=col[z]
                else: col[w]=1-col[z];q.append(w)
        comp.append(([z for z in q if col[z]==0],[z for z in q if col[z]==1]))
    reach={0:[]}
    for c in comp: reach={t+len(c[k]):r+c[k] for t,r in reach.items() for k in(0,1)}
    return A,reach.get(a)
def solve(F_n,cl,tl="60"):
    f=W+"ctl%d.cnf"%os.getpid()
    with open(f,"w") as o:
        o.write("p cnf %d %d\n"%(F_n,len(cl))); o.writelines(" ".join(map(str,list(c)+[0]))+"\n" for c in cl)
    rc=subprocess.run([CAD,"-q","-n","-t",tl,f],stdout=subprocess.DEVNULL).returncode; os.remove(f); return rc
def canon(A,rows,cols):
    deg=lambda c:len(A[c]); big=sorted((c for c in cols if deg(c)>2),key=lambda c:-deg(c)); prof=[deg(c) for c in big]; sz=sorted(set(prof),reverse=True)
    ty=lambda r:tuple(sum(deg(c)==d for c in A[r]) for d in [2]+sz)
    rows=sorted(rows,key=ty,reverse=True); T=[ty(r) for r in rows]; m=len(rows)
    pair={frozenset(A[c]) for c in cols if deg(c)==2}
    def vec(rw,bg): return [r in A[c] for r in rw for c in bg]+[frozenset((r,q)) in pair for r in rw for q in rw]
    cur=vec(rows,big); ch=True
    while ch:
        ch=False
        for i in range(len(big)-1):
            if prof[i]==prof[i+1]:
                b2=big[:];b2[i],b2[i+1]=b2[i+1],b2[i];v=vec(rows,b2)
                if v>cur: big,cur,ch=b2,v,True
        for i in range(m-1):
            if T[i]==T[i+1]:
                r2=rows[:];r2[i],r2[i+1]=r2[i+1],r2[i];v=vec(r2,big)
                if v>cur: rows,cur,ch=r2,v,True
    X=[[r in A[c] for c in big] for r in rows]; Gm={(a,b):frozenset((rows[a],rows[b])) in pair for a in range(m) for b in range(m) if a!=b}
    return tuple(prof),T,X,Gm
def main():
    import henc
    maxm=int(sys.argv[1]); free=sys.argv[2:]; st=Counter()
    for f in sorted(glob.glob(os.path.join(recount.L,"certs","*.g6"))):
        a,b,e=map(int,re.search(r"m(\d+)_n(\d+)_e(\d+)",f).groups()); N,ed=g6(f); assert N==a+b and len(ed)==e and girth(N,ed)>=10
        A,side=sides(N,ed,a); assert side is not None
        for rows in (side,[z for z in range(N) if z not in side]):
            m,n=len(rows),N-len(rows); S=set(rows); cols=[z for z in range(N) if z not in S]
            tag="%d,%d,%d"%(m,n,e)
            if free and tag not in free: continue
            if min(len(A[c]) for c in cols)<2: st["skipped: column of degree<2"]+=1; (free and print(tag,"column of degree <2: not in scope of the encoding")); continue
            if m>maxm: st["skipped: m too big"]+=1; continue
            prof,T,X,Gm=canon(A,rows,cols); K=len(prof)
            E,B,g=henc.build(m,n,prof,sorted(Counter(T).items(),reverse=True)); 
            def units(B,g): return [[B[r][i] if X[r][i] else -B[r][i]] for r in range(m) for i in range(K)]+[[g[r,q] if Gm[r,q] else -g[r,q]] for r in range(m) for q in range(r)]
            F,x,h=refenc.encode(m,prof,T,3,ball=True)
            r1=solve(E.nv,E.cl+units(B,g)); r2=solve(F.n,F.c+units(x,h))
            st["their CNF + graph rc=%d"%r1]+=1; st["my CNF + graph rc=%d"%r2]+=1
            if r1!=10 or r2!=10: print("BAD",tag,prof,r1,r2,flush=True)
            if free:
                F0,_,_=refenc.encode(m,prof,T,0)
                print(tag,"prof",prof,"dist",sorted(Counter(T).items(),reverse=True),"plugged",r1,r2,"free theirs",solve(E.nv,E.cl,"110"),"free mine nosym",solve(F0.n,F0.c,"110"),flush=True)
    print(dict(st))
if __name__=="__main__": main()
