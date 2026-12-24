#!/usr/bin/env python3
"""refute_types.py DIR m n e JOBS LIMIT [--plant] : refute with the audit encoder (../aenc.py, no code of g8-hard) every neighbourhood type that lpcheck.py leaves open.
CNF: exactly e edges, exact row and column degree sequences, a root vertex whose neighbours have the degrees of the type and whose further vertices have the listed degrees.
Layout (rows/columns exchanged if the root is a column): row 0 = root on columns 0..D-1; then the other rows of column 0, of column 1, ...; then the outer rows by degree.
Columns D.. : the further columns of each inner row in turn, then the far ones.  All distinct by girth >= 8, so these entries are fixed.  Lex order only between adjacent outer rows
of equal degree, adjacent children of one inner row, adjacent far columns: the matrix with largest row-major string under these permutations satisfies all of them at once."""
import csv,json,os,re,sys,glob
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')); argv=sys.argv; sys.argv=['x',*argv[1:5]]
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'lpcheck.py')).read().split("if __name__=='__main__':")[0])
import aenc,drive,acheck
aenc.local_bounds=lambda *a:None      # leave out the small-set deletion clauses: millions of clauses at this size, and omitting clauses is always sound
def cnf(r,c,side,d,T,e):
    if side: r,c=c,r
    M,N=len(r),len(c); u=(lambda a,b:U(b,a)) if side else U
    F,X=aenc.encode('g8',M,N,e,u,sym=False); rows,cols=F.rows,F.cols
    def fix(node,v):
        for k,s in ((v,1),(v+1,-1)):
            g=node.ge(k)
            if g is True or g is False:
                if (g is True)!=(s>0): F.add()
            else: F.add(s*g)
    inner=[]; blocks=[]; j=1
    for b,(k,q) in enumerate(T): blocks.append((j,j+k-1)); inner+=[(x,b) for x in q]; j+=k-1
    left=Counter(r); left[d]-=1
    for x,_ in inner: left[x]-=1
    assert min(left.values())>=0; deg=[d]+[x for x,_ in inner]+sorted(left.elements())
    for i,x in enumerate(deg): fix(rows[i],x)
    nb={0:set(range(d))}; p=d; kids=[]
    for i,(x,b) in enumerate(inner,1): nb[i]={b}|set(range(p,p+x-1)); kids.append((p,p+x-1)); p+=x-1
    if p>N: F.add(); return F,X,deg
    for i,s in nb.items():
        for q in range(N): F.add(X[i][q] if q in s else -X[i][q])
    for b,(k,q) in enumerate(T):
        fix(cols[b],k)
        for i in range(1,M): F.add(X[i][b] if blocks[b][0]<=i<blocks[b][1] else -X[i][b])
    cc=Counter(c)
    for k in range(1,max(c)+1):                     # number of columns of degree >= k
        L=[]; const=0
        for q in range(N):
            g=cols[q].ge(k)
            if g is True: const+=1
            elif g is not False: L.append(g)
        w=sum(v for x,v in cc.items() if x>=k)-const
        if w<0 or w>len(L): F.add()
        elif L: aenc.count_bits(F,L,w,w)
    lo=len(inner)+1
    for i in range(lo,M-1):
        if deg[i]==deg[i+1]: aenc.lex_ge(F,X[i],X[i+1])
    TT=[list(z) for z in zip(*X)]
    for a,b in kids+[(p,N)]:
        for q in range(a,b-1): aenc.lex_ge(F,TT[q],TT[q+1])
    return F,X,deg
if __name__=='__main__':
    J,lim=int(argv[5]),int(argv[6]); Dm=m
    if '--plant' in argv:                          # soundness: every root of a known graph must give a satisfiable CNF
        import random; rnd=random.Random(3); f=glob.glob(os.path.dirname(os.path.abspath(__file__))+'/../../../results/bipartite-girth8-rect/certs/b46_m%d_n%d_e*.g6'%(m,n))[0]
        B=acheck.matrix(acheck.g6(open(f).read()),m); E=sum(map(sum,B)); globals()['e']=E; r=sorted(map(sum,B)); c=sorted(map(sum,zip(*B))); jobs=[]
        for side in (0,1):
            A=B if side==0 else [list(z) for z in zip(*B)]; cd=[sum(z) for z in zip(*A)]; seen=set()
            for i,row in enumerate(A):
                T=tuple(sorted((cd[q],tuple(sorted(sum(A[h]) for h in range(len(A)) if h!=i and A[h][q]))) for q in range(len(row)) if row[q])); seen.add((sum(row),T))
            jobs+=[(0,r,c,side,d,T) for d,T in rnd.sample(sorted(seen),min(4,len(seen)))]
        out=None
    else: jobs=json.load(open('need_%s.json'%t)); E=e; out='types_%s.csv'%t; have=set(l.split(';')[0] for l in open(out)) if os.path.exists(out) else set()
    def go(q):
        k,r,c,side,d,T=q; T=tuple((a,tuple(b)) for a,b in T); nm='%d %s %d %s'%(k,('row','col')[side],d,' '.join('%d:%s'%(a,'.'.join(map(str,b))) for a,b in T))
        if out and nm in have: return
        F,X,deg=cnf(tuple(r),tuple(c),side,d,T,E); z=drive.solve(F,lim)
        if z['status']=='SAT':
            G=[[int(v in z['model']) for v in row] for row in X]; assert aenc and acheck.check_matrix(G,'g8')==E and [sum(w) for w in G]==deg
        with drive.CL:
            print(nm,z['status'],z.get('verdict',''),z['solve_s'],flush=True)
            if out and z['status']=='UNSAT': open(out,'a').write(';'.join(map(str,[nm,z['cnf_sha'],z['proof_sha'],z['proof_bytes'],z['verdict'],z['solve_s']]))+'\n')
        return z['status']
    with ThreadPoolExecutor(J) as ex: R=list(ex.map(go,jobs))
    print('summary',Counter(R))
