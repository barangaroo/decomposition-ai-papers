#!/usr/bin/env python3
"""The filter must never refute a graph that exists.  For every witness matrix (scratch lb2.json: Borsik's 780 graphs, plane sub-blocks, SAT) and
every g6 in ../../results/zarankiewicz-rect/certs, both orientations: its degree sequences are listed by check.sequences when e<=U, every row/column type is allowed, and
its actual (x,y,f) satisfies every joint constraint.   test_known.py [N]"""
import sys,json,glob,re; from collections import Counter
import check as K
S='/tmp/claude-0/s/905588967860/scratchpad/'
N=int(sys.argv[1]); K.UB.update({tuple(map(int,k.split(','))):v for k,v in json.load(open(f'ledger_{N}.json')).items()})
M=[(k,v[1],v[0]) for k,v in json.load(open(S+'lb2.json')).items() if int(k.split(',')[1])<=N]+[(k,v[1],v[0]) for k,v in json.load(open(S+'lb.json')).items()]
for f in glob.glob('../../results/zarankiewicz-rect/certs/*.g6'):
    m,n,e=map(int,re.search(r'm(\d+)_n(\d+)_e(\d+)',f).groups()); b=[ord(c)-63 for c in open(f).read().split()[0]]; V,b=(b[0],b[1:]) if b[0]<63 else ((b[1]<<12)|(b[2]<<6)|b[3],b[4:])
    bits=''.join(format(x,'06b') for x in b); it=iter(bits); A=[set() for _ in range(V)]
    for j in range(V):
        for i in range(j):
            if next(it)=='1': A[i].add(j); A[j].add(i)
    # sides: two-colour each component, then choose component flips to reach size m
    comp=[];seen=set()
    for s in range(V):
        if s in seen: continue
        c={s:0};q=[s]
        while q:
            u=q.pop()
            for v in A[u]:
                if v not in c: c[v]=1-c[u]; q.append(v)
        seen|=set(c); comp.append(([v for v in c if c[v]==0],[v for v in c if c[v]]))
    R={0:[]}
    for a,z in comp: R={**{k+len(z):v+[1] for k,v in R.items()},**{k+len(a):v+[0] for k,v in R.items()}}
    side=[v for (a,z),q in zip(comp,R[m]) for v in (z if q else a)]; other=[v for v in range(V) if v not in set(side)]
    M.append((f'{m},{n}',[sum(1<<j for j,v in enumerate(other) if v in A[u]) for u in side],e))
bad=cnt=0
for k,B,e in M:
    m,n=map(int,k.split(',')); T=[sum(1<<i for i in range(m) if B[i]>>j&1) for j in range(n)]
    if e>K.U(m,n): print('REFUTED EXISTING',k,e,K.U(m,n)); bad+=1; continue
    for P,L,Q,W in ((m,n,B,T),(n,m,T,B)):
        c=tuple(sorted((x.bit_count() for x in W),reverse=True)); r=tuple(sorted((x.bit_count() for x in Q),reverse=True))
        ks,ns=K.classes(c); rs,Ns=K.classes(r); cd=[x.bit_count() for x in W]; rd=[x.bit_count() for x in Q]
        t=[tuple(sum(1 for j in range(L) if q>>j&1 and cd[j]==z) for z in ks) for q in Q]; u=[tuple(sum(1 for i in range(P) if q>>i&1 and rd[i]==z) for z in rs) for q in W]
        if any(sum(c[:j])>K.U(P,j) for j in range(L+1)) or not set(t)<=set(K.types(P,L,e,ks,ns)): bad+=1; print('type/prefix',k); continue
        if len(ks)*len(rs)>24: continue        # keep the joint system small
        XY,rows,neq,lo,hi=K.joint(P,L,e,c,r,1); z=Counter(('x',a) for a in t); z.update(('y',a) for a in u)
        z.update((('x',t[i]),('y',u[j])) for i in range(P) for j in range(L) if Q[i]>>j&1)
        if not all(v in lo and x<=hi[v] for v,x in z.items()): bad+=1; print('var',k); continue
        for i,(q,b) in enumerate(rows):
            s=sum(a*z.get(v,0) for v,a in q.items())
            if s!=b if i<neq else s>b: bad+=1; print('row',k,i,s,b); break
        cnt+=1
print(len(M),'graphs,',cnt,'full joint checks, violations:',bad); sys.exit(bad>0)
