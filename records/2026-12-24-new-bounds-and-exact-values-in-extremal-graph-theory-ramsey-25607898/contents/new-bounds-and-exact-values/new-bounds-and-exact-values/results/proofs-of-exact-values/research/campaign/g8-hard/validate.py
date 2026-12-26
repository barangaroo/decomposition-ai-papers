"""Ground-truth tests. (a) every known extremal graph passes the pair filter, and the type of each of its possible roots is listed and its CNF is SAT.
(b) small shapes: for every degree pair, 'some type is SAT' (for every root degree, both sides) == plain CNF (no symmetry breaking, no counting)."""
import sys,glob,re,os,random,itertools
from collections import Counter
from multiprocessing import Pool
from pysat.solvers import Cadical153
import bounds, filter_pairs as F
from rooted import types,build
from encode_pair import build as plain
def dec(s):
    b=[ord(c)-63 for c in s.strip()]
    if b[0]==63: n=(b[1]<<12)|(b[2]<<6)|b[3]; b=b[3:]
    else: n=b[0]
    bits=[(x>>(5-i))&1 for x in b[1:] for i in range(6)]; A=[set() for _ in range(n)];k=0
    for j in range(n):
        for i in range(j):
            if bits[k]: A[i].add(j);A[j].add(i)
            k+=1
    return A
OPT=dict(cyc='c' in os.environ.get('OPT',''),blk='b' in os.environ.get('OPT',''))
CAP='k' in os.environ.get('OPT','')
def getcaps(r,c,m,n,e):
    import caps
    z=caps.compute(list(r),list(c),m,n,e)
    return None if z is None else [q[:4] for q in z[0]]
def sat(nvcl):
    with Cadical153(bootstrap_with=nvcl[1]) as s: return s.solve()
def witness(f):
    m,n,e=map(int,re.search(r'm(\d+)_n(\d+)_e(\d+)',f).groups()); A=dec(open(f).read().split()[0]); col={}
    for s in range(len(A)):
        if s in col: continue
        col[s]=0;st=[s]
        while st:
            x=st.pop()
            for y in A[x]:
                if y not in col: col[y]=1-col[x];st.append(y)
    X=[v for v in col if col[v]==0];Y=[v for v in col if col[v]==1]
    if len(X)!=m: X,Y=Y,X
    assert (len(X),len(Y))==(m,n)
    d=lambda v:len(A[v]); rq=bounds.table(m,n,e); out=[]
    r=tuple(sorted(map(d,X)));c=tuple(sorted(map(d,Y)))
    assert F.pairs_ok(r,c,F.mk(m,n,e)),(f,'pairs_ok'); assert F.test((r,c,m,n,e))!='INFEASIBLE',(f,'filter')
    ns=0; nt=0; cp=getcaps(r,c,m,n,e) if CAP and m+n<=int(os.environ.get('NMAX','30')) and max(r+c)<=6 else []
    if CAP and m+n<=int(os.environ.get('NMAX','30')):
        for s,g,T,M in cp:
            assert sum(1 for v in (X,Y)[s] if tuple(sorted(d(w) for w in A[v]))==tuple(T))<=M,(f,'cap violated')
    for P,Q,R,C,q in((X,Y,r,c,rq),(Y,X,c,r,[list(z) for z in zip(*rq)])):
        seen=set()
        for v in P:
            if d(v)<2: continue
            ty=tuple(sorted((d(w),tuple(sorted(d(x) for x in A[w] if x!=v))) for w in A[v])); D=d(v)
            if (D,ty) in seen: continue
            seen.add((D,ty)); L={tuple(sorted(t)) for t in types(R,C,D,len(R),len(C),q)}; assert ty in L,(f,D,ty,'type missing'); nt+=1
            if m+n<=int(os.environ.get('NMAX','30')) and ns<8: assert sat(build(R,C,D,ty,q,caps=[((s if P is X else 1-s),g,T,M) for s,g,T,M in cp],**OPT)),(f,D,ty,'UNSAT'); ns+=1
    return nt,ns
def small(a):
    m,n,e,r,c=a; rq=bounds.table(m,n,e); truth=sat(plain(list(r),list(c),None,'none',0)); k=0
    cp=(getcaps(r,c,m,n,e) if CAP and min(r+c)>0 else [])
    if cp is None: assert not truth,(a,'caps LP infeasible'); cp=[]
    for R,C,q in((r,c,rq),(c,r,[list(z) for z in zip(*rq)])):
        for D in set(R):
            if D<1: continue
            got=any(sat(build(R,C,D,t,q,caps=[((s if (R,q) == (r,rq) else 1-s),g,T,M) for s,g,T,M in cp],**OPT)) for t in types(R,C,D,len(R),len(C),q)); assert got==truth,(a,D,got,truth); k+=1
    flt=F.pairs_ok(r,c,F.mk(m,n,e)) and F.test((r,c,m,n,e))!='INFEASIBLE'; assert flt or not truth,(a,'filter')
    assert sat(plain(list(r),list(c),rq,'both',1))==truth,(a,'pair enc'); return truth,flt,k
def true_small(M,N):
    # exact ex(a,b) for a<=M,b<=N: double-lex SAT, step by step (independent of all tables)
    import importlib.util; from pysat.card import CardEnc
    sp=importlib.util.spec_from_file_location('enc0',bounds.HERE+'/../../results/bipartite-girth8-rect/certify/encode.py'); 
    U={}
    for a in range(1,M+1):
        for b in range(a,N+1):
            if a<=2: U[a,b]=b if a==1 else b+1; continue
            k=U[a-1,b] if a-1<=b else 0
            while True:      # is k+1 possible?  drop symmetry breaking except rows/cols lex via 'plain' style C4/C6 clauses
                X=lambda i,j:i*b+j+1; cl=[]
                for i1,i2 in itertools.combinations(range(a),2):
                    for j1,j2 in itertools.combinations(range(b),2): cl.append([-X(i1,j1),-X(i1,j2),-X(i2,j1),-X(i2,j2)])
                for I in itertools.combinations(range(a),3):
                    for J in itertools.permutations(range(b),3): cl.append([-X(I[0],J[0]),-X(I[1],J[0]),-X(I[1],J[1]),-X(I[2],J[1]),-X(I[2],J[2]),-X(I[0],J[2])])
                top=a*b; from rooted import lex
                for i in range(a-1): top=lex([X(i,j) for j in range(b)],[X(i+1,j) for j in range(b)],cl,top)
                for j in range(b-1): top=lex([X(i,j) for i in range(a)],[X(i,j+1) for i in range(a)],cl,top)
                c=CardEnc.atleast(lits=list(range(1,a*b+1)),bound=k+1,top_id=top,encoding=6)
                if not sat((0,cl+c.clauses)): break
                k+=1
            U[a,b]=k
    return U
if __name__=='__main__':
    with Pool(4) as p:
        if sys.argv[1]=='w':
            W=p.map(witness,sorted(glob.glob(bounds.HERE+'/../../results/bipartite-girth8-rect/certs/*.g6')),chunksize=2)
            print('witnesses',len(W),'root types listed',sum(w[0] for w in W),'CNFs SAT',sum(w[1] for w in W))
        else: pass
    if sys.argv[1]=='s':
        m,n=int(sys.argv[2]),int(sys.argv[3]); 
        t=true_small(m,n); print('true ex',m,n,t[m,n],flush=True); bounds.U.update(t); e=t[m,n]-int(sys.argv[4])
        J=[(m,n,e,r,c) for r in F.seqs(n,m,e) for c in F.seqs(m,n,e)]; T=len(J); random.seed(1); random.shuffle(J); J=J[:int(sys.argv[5])]
        with Pool(4) as p: Z=p.map(small,J,chunksize=2)
        print('shape',m,n,'e',e,'pairs',len(Z),'of',T,'realizable',sum(z[0] for z in Z),'pass filter',sum(z[1] for z in Z),'root checks',sum(z[2] for z in Z))
