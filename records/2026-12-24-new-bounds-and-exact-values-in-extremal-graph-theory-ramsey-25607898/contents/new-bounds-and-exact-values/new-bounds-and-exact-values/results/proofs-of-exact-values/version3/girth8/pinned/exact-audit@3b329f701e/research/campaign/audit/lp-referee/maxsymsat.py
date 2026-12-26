#!/usr/bin/env python3
"""maxsymsat.py DIR n e PAIR JOBS LIMIT K 'TYPE' [..] | DIR n e check PAIR | DIR n e plant SEED COUNT : SAT part of maxsym.py (degree pair with R = C, symmetric bounds).
CNF = maxsat.cnf2 for a root ROW of type T, plus: for every COLUMN j the sum of (degree - 1) over the columns sharing a row with j is <= w(T).  True after the choice of orientation in maxsym.py (no vertex of either side has a larger type).
K > 0: split into 2^K cubes as in maxcube.py.  Ledger maxsymsat_n_n_e_PAIR.csv: type; K; cube; CNF sha256; proof sha256; bytes; verdict; seconds.
check: exact integer check of maxsym_*.json, all CNF hashes, and that every type of the pair is covered by: a certificate of maxroot.py, a verified CNF of maxsat.py, a certificate of maxsym.py, or all cubes here.
plant: random girth-8 graphs, root = a vertex of largest w over BOTH sides, the graph itself fixed; must be accepted.  Control: only the new limit lowered by one when an opposite vertex attains it; must be rejected."""
import os,sys,hashlib
b0=sys.argv; D0,n0,e0=b0[1:4]; sys.argv=['maxcube.py',D0,n0,n0,e0]; HERE=os.path.dirname(os.path.abspath(__file__))
exec(open(HERE+'/maxcube.py').read().split("\nif __name__=='__main__':")[0])
def cnf3(r,c,side,d,T,e,lim=None):
    F,X,deg=cnf2(r,c,side,d,T,e); lim=W(T) if lim is None else lim
    for j,L in getattr(F,'far',{}).items():
        if len(L)>lim: aenc.count_bits(F,L,0,lim)
    return F,X,deg
def scube(z,f,K,c):
    T=pt(f); F,X,deg=cnf3(z['R'],z['C'],0,len(T),T,e)
    for b,j in enumerate(chosen(F,T,len(T),len(X[0]),K) if K else []): l=F.cols[j].ge(4); F.add(l if c>>b&1 else -l)
    return F,X,deg
if __name__=='__main__':
    if b0[4]=='plant':
        import random; from pysat.solvers import Cadical153; rnd=random.Random(int(b0[5])); st=Counter(); U=lambda a,b:max(0,a*b)
        lay=open('captest.py').read(); exec(lay[lay.index('def layout'):lay.index('def sat(')].replace('key=lambda x:-deg(x)','key=lambda x:deg(x)'))
        while st['graphs']<int(b0[6]):
            M,N=rnd.randint(9,17),rnd.randint(9,17); A=[set() for _ in range(M)]; B=[set() for _ in range(N)]; P=[(i,j) for i in range(M) for j in range(N)]; rnd.shuffle(P)
            for i,j in P:
                r3={w for x in {y for w in A[i] for y in B[w]}|{i} for w in A[x]}; r5={w for x in {y for w in r3 for y in B[w]} for w in A[x]}
                if j not in r5 and len(A[i])<5 and len(B[j])<5: A[i].add(j); B[j].add(i)
            if not all(A) or not all(B): continue
            ty=lambda a,b,v:tuple(sorted((len(b[w]),tuple(sorted(len(a[x]) for x in b[w] if x!=v))) for w in a[v])); tr=[ty(A,B,v) for v in range(M)]; tc=[ty(B,A,v) for v in range(N)]
            if max(map(W,tr))<max(map(W,tc)): A,B,M,N,tr,tc=B,A,N,M,tc,tr
            r=sorted(map(len,A)); c=sorted(map(len,B)); E=sum(r); st['graphs']+=1; globals().update(m=M,n=N,e=E)
            v=max(range(M),key=lambda v:W(tr[v])); T=tr[v]; d=len(T); Q=layout(A,B,v); lo=1+sum(len(q) for _,q in T)
            def ok(lim):
                F,X,deg=cnf3(r,c,0,d,T,E,lim); u=[(1 if Q[i][j] else -1)*X[lo+i][d+j] for i in range(len(Q)) for j in range(len(Q[0]))]
                with Cadical153(bootstrap_with=[list(z) for z in F.cl]) as s: return s.solve(assumptions=u)
            g=ok(None); st['accepted']+=g
            if not g: print('LOST',r,c,T)
            k=max(map(W,tc)); st['opposite side: largest w below the root']+=k<W(T)
            st['limit = true maximum accepted']+=ok(k); st['limit one less rejected']+=not ok(k-1)
        print(dict(st)); sys.exit()
    PK=int(b0[5] if b0[4]=='check' else b0[4]); z=json.load(open(f'max_{t}_{PK}_0.json')); out=f'maxsymsat_{t}_{PK}.csv'; led=[l.strip().split(';') for l in open(out)] if os.path.exists(out) else []; assert sorted(z['R'])==sorted(z['C']) and m==n
    if b0[4]=='check':
        import numpy as np, scipy.sparse as sp
        src=open('lpcheck2.py').read(); exec(src[src.index('tp=lambda'):src.index('def job(')]); names,row,A,rhs=table(tuple(z['R']),tuple(z['C'])); A=A.tocsc(); inv={i:k for k,i in row.items()}
        order=[o[2] for o in z['order']]; pos={f:i for i,f in enumerate(order)}; assert all(U(a,b)==U(b,a) for a in range(m+1) for b in range(n+1)),'bounds not symmetric'
        assert {q[2] for q in names if q[0]=='row'}=={q[2] for q in names if q[0]=='col'}==set(order) and len(names)==2*len(order); ws=[W(pt(f)) for f in order]; assert ws==sorted(ws)
        sym={f:c for f,_,c in json.load(open(f'maxsym_{t}_{PK}.json'))['types'] if c is not None}; f0=f'maxsat_{t}_{PK}_0.csv'; sat={l.split(';')[0]:l.strip().split(';') for l in open(f0)} if os.path.exists(f0) else {}; how=Counter(); bad=[]
        def exact(cert,p,both):                                     # y >= 0 on inequality rows, y.A >= 0 on all live types, y.(h - A_T) < 0
            y={tp(k):v for k,v in cert}; ev=lambda j:sum(y.get(inv[int(i)],0)*int(x) for i,x in zip(A.indices[A.indptr[j]:A.indptr[j+1]],A.data[A.indptr[j]:A.indptr[j+1]])); me=next(j for j,q in enumerate(names) if q[0]=='row' and q[2]==order[p])
            live=[j for j,q in enumerate(names) if pos[q[2]]<=p or (q[0]=='col' and not both)]
            return set(y)<=set(row) and all(type(v) is int for v in y.values()) and not any(v<0 for k,v in y.items() if k[0] in('two','three')) and all(ev(j)>=0 for j in live) and sum(v*rhs(k) for k,v in y.items())-ev(me)<0
        for p,o in enumerate(z['order']):
            f=o[2]; h=lambda F:hashlib.sha256(F.text().encode()).hexdigest(); r=sat.get(f)
            if o[4] is not None and exact(o[4],p,False): how['certificate of maxroot']+=1
            elif r and r[4]=='s VERIFIED UNSAT' and h(cnf2(z['R'],z['C'],0,o[1],pt(f),e)[0])==r[1]: how['CNF of maxsat']+=1
            elif f in sym and exact(sym[f],p,True): how['certificate of maxsym']+=1
            else:
                D={}
                for x in led:
                    if x[0]==f and x[6]=='s VERIFIED UNSAT': D.setdefault(int(x[1]),{})[int(x[2])]=x[3]
                K=next((K for K,q in D.items() if set(q)==set(range(2**K)) and all(h(scube(z,f,K,c)[0])==q[c] for c in q)),None)
                if K is None: bad.append(f)
                else: how[f'type by {2**K} CNF of maxsymsat']+=1
        print(t,'pair',PK,'types',len(order),dict(how),'PASS' if not bad else f'OPEN {bad}'); sys.exit()
    J,lim,KK=map(int,b0[5:8]); done={tuple(x[:3]) for x in led if x[6]=='s VERIFIED UNSAT'}; todo=[(f,c) for f in b0[8:] for c in range(2**KK) if (f,str(KK),str(c)) not in done]; print(len(todo),'CNFs',flush=True)
    def go(q):
        f,c=q; F,X,deg=scube(z,f,KK,c); r=drive.solve(F,lim)
        if r['status']=='SAT': G=[[int(v in r['model']) for v in row] for row in X]; print('SAT!',acheck.check_matrix(G,'g8'))
        with drive.CL:
            print(f,'cube',c,'of',2**KK,r['status'],r.get('verdict',''),r['solve_s'],flush=True)
            if r['status']=='UNSAT': open(out,'a').write(';'.join(map(str,[f,KK,c,r['cnf_sha'],r['proof_sha'],r['proof_bytes'],r['verdict'],r['solve_s']]))+'\n')
    with ThreadPoolExecutor(J) as ex: list(ex.map(go,todo))
    print('end')
