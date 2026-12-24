#!/usr/bin/env python3
"""Tests of benc.py and the leaf cover.  validate3.py CADICAL WORK MMIN MMAX
(a) small cells, no deletion bounds: for every coarse cube, SAT of the root node == OR over a random split tree; every SAT model is decoded
    and checked for girth, sizes and the fixed counts.  (b) the leaf cover of a full tree is UNSAT, and with one leaf that has a distribution removed it is SAT."""
import sys,itertools,random,os
import rowtypes as R,pcubes,certify2 as c,benc,adapt
from validate import solve,girth
cad,work,a,b=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]); R.star_ok=lambda *x:True; random.seed(5)
f=os.path.join(work,"v3_%d.cnf"%os.getpid()); st=[0]*6
def chk(m,n,E,p,s,T,pd,fx):
    enc,B,g=benc.build(m,n,p,adapt.blocks_of(T,pd,fx),s); enc.write(f); rc,mod=solve(cad,f); assert rc in(10,20)
    if rc==10:
        cols=[[x for x in range(m) if B[x][i] in mod] for i in range(len(p))]+[[x,y] for x,y in itertools.combinations(range(m),2) if g[x,y] in mod]
        assert len(cols)==n and sum(map(len,cols))==E and girth(m,cols)>=10
        ty=[tuple(sum(x in q and len(q)==d for q in cols) for d in [2]+s) for x in range(m)]
        assert all(ty.count(T[i][0])==k for i,k in fx.items())
    return rc==10
for m in range(a,b+1):
    for n in range(m-2,m+3):
        for E in range(2*n+1,2*n+7):
            for p in {tuple(sorted(q,reverse=True)) for k in range(1,E-2*n+1) for q in itertools.combinations_with_replacement(range(3,m+1),k) if sum(q)-2*k==E-2*n and k<=n}:
                s,T,o=pcubes.pdists(m,n,E,p)
                for pd in random.sample(o,min(3,len(o))):
                    D=c.split(m,n,p,s,T,pd); root=chk(m,n,E,p,s,T,pd,{}); st[0]+=1; st[1]+=root
                    if not D: assert not root; continue
                    leaves=[]; stack=[({},D)]
                    while stack:
                        fx,L=stack.pop(); ch=[i for i,t in enumerate(T) if i not in fx and t[2] in pd]
                        if not ch or (fx and random.random()<.4): leaves.append((fx,L)); continue
                        i=random.choice(ch)
                        for k in {d.get(i,0) for d in L}: stack.append(({**fx,i:k},[d for d in L if d.get(i,0)==k]))
                    if len(leaves)<=25:
                        assert any([chk(m,n,E,p,s,T,pd,fx) for fx,_ in leaves])==root,(m,n,E,p,pd); st[2]+=len(leaves)
                    adapt.leaf_cover(m,n,p,s,T,pd,[x for x,_ in leaves]).write(f); assert solve(cad,f)[0]==20; st[3]+=1
                    j=random.randrange(len(leaves)); adapt.leaf_cover(m,n,p,s,T,pd,[x for q,(x,_) in enumerate(leaves) if q!=j]).write(f); assert solve(cad,f)[0]==10; st[4]+=1
    print("m",m,"roots",st[0],"SAT roots",st[1],"leaves solved",st[2],"covers UNSAT",st[3],"mutilated covers SAT",st[4],flush=True)
print("OK, no mismatch")
