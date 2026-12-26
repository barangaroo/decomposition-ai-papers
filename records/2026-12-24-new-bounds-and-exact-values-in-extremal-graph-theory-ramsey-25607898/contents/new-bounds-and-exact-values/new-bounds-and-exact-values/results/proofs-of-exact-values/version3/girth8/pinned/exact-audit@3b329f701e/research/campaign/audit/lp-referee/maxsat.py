#!/usr/bin/env python3
"""maxsat.py DIR m n e PAIR SIDE JOBS LIMIT ['TYPE' ..] | DIR m n e plant SEED COUNT : SAT part of maxroot.py, with the audit encoder (refute_types.cnf) plus
 (a) ball counts: for every row a, deg a + sum over rows b sharing a column with a of (deg b - 1) <= n, and the same for columns with m.  True by girth >= 8: those opposite vertices are distinct.
     Share literals are forced true only, so their least values satisfy every added clause of a real graph;
 (b) for vertices of the root's side the sum is also <= w(root), because the root has the largest type;
 (c) exchange of two adjacent equal inner rows of one root column with their children, and of two adjacent root columns of equal type with all that hangs from them: the first outer row where the
     two column blocks differ decides the row-major order, so the largest matrix has block 1 >=lex block 2, read outer row by outer row.
plant: random girth-8 graphs, root = a vertex with the largest w of its side; the CNF must be satisfiable."""
import os,sys
a0=sys.argv; sys.argv=a0[:5]; HERE=os.path.dirname(os.path.abspath(__file__))
exec(open(HERE+'/refute_types.py').read().split("\nif __name__=='__main__':")[0])
W=lambda T:sum(x-1 for _,q in T for x in q)
def cnf2(r,c,side,d,T,e):
    F,X,deg=cnf(tuple(r),tuple(c),side,d,T,e)
    if not F.cl or () in F.cl: return F,X,deg
    M,N=len(X),len(X[0]); w0=W(T); cc=Counter(r if side else c); kmax=max(cc); cols=F.cols
    sh={}
    for a,b in itertools.combinations(range(M),2):
        v=sh[a,b]=sh[b,a]=F.new()
        for j in range(N): F.add(-X[a][j],-X[b][j],v)
    for a in range(M):
        cap=min(w0,N-deg[a]); L=[sh[a,b] for b in range(M) if b!=a for _ in range(deg[b]-1)]
        if len(L)>cap: aenc.count_bits(F,L,0,cap)
    sc={}; far=F.far={}                               # far[j]: literals whose number is the sum of (degree - 1) over the columns sharing a row with j (read by maxsymsat.py, adds no clause)
    for i,j in itertools.combinations(range(N),2):
        v=sc[i,j]=sc[j,i]=F.new()
        for a in range(M): F.add(-X[a][i],-X[a][j],v)
    for j in range(N):
        L=[]; k0=0
        for k in range(1,kmax+1):
            g=cols[j].ge(k)
            if g is True: k0+=1
            elif g is not False: L.append(g)
        own=len(L)
        for i in range(N):
            if i==j: continue
            for k in range(2,kmax+1):
                g=cols[i].ge(k)
                if g is True: L.append(sc[i,j])
                elif g is not False: z=F.new(); F.add(-sc[i,j],-g,z); L.append(z)
        cap=M-k0
        if len(L)>cap: aenc.count_bits(F,L,0,cap)
        far[j]=L[own:]
    i=1; p=d; blk=[]                                   # inner rows and their children, per root column
    for k,q in T:
        b=[]
        for x in q: b.append((x,list(range(p,p+x-1)))); p+=x-1; i+=1
        blk.append(b)
    O=range(i,M)
    for b in blk:
        for (x,A),(y,B) in zip(b,b[1:]):
            if x==y and A: aenc.lex_ge(F,[X[o][q] for o in O for q in A],[X[o][q] for o in O for q in B]) if len(O) else None
    for s in range(d-1):
        if T[s]==T[s+1]:
            A,B=[[q for _,z in blk[g] for q in z] for g in (s,s+1)]
            if A and len(O): aenc.lex_ge(F,[X[o][q] for o in O for q in A],[X[o][q] for o in O for q in B])
    return F,X,deg
if __name__=='__main__':
    if a0[5]=='plant':
        import random; rnd=random.Random(int(a0[6])); st=Counter(); from pysat.solvers import Cadical153
        while st['graphs']<int(a0[7]):
            M,N=rnd.randint(9,17),rnd.randint(9,18); A=[set() for _ in range(M)]; B=[set() for _ in range(N)]; P=[(i,j) for i in range(M) for j in range(N)]; rnd.shuffle(P)
            for i,j in P:
                r3={w for x in {y for w in A[i] for y in B[w]}|{i} for w in A[x]}; r5={w for x in {y for w in r3 for y in B[w]} for w in A[x]}
                if j not in r5 and len(A[i])<5 and len(B[j])<5: A[i].add(j); B[j].add(i)
            if not all(A) or not all(B): continue
            r=sorted(map(len,A)); c=sorted(map(len,B)); E=sum(r); st['graphs']+=1
            globals().update(m=M,n=N,e=E); U=lambda a,b:min(a*b,max(0,a*b))        # no hypotheses in this test
            for side in (0,1):
                a,b=(A,B) if side==0 else (B,A); tys=[tuple(sorted((len(b[w]),tuple(sorted(len(a[x]) for x in b[w] if x!=v))) for w in a[v])) for v in range(len(a))]
                T=max(tys,key=lambda T:(W(T),len(T))); F,X,deg=cnf2(r,c,side,len(T),T,E)
                with Cadical153(bootstrap_with=[list(z) for z in F.cl]) as s: ok=s.solve(); st['satisfiable']+=ok
                # the graph itself, not only some graph: fix its outer part up to the symmetry is done in captest; here also a control with the cap one too small
                if not ok: print('LOST',r,c,side,T)
        print(dict(st)); sys.exit()
    K,SD,J,lim=map(int,a0[5:9]); z=json.load(open(f'max_{t}_{K}_{SD}.json')); out=f'maxsat_{t}_{K}_{SD}.csv'; have={l.split(';')[0] for l in open(out)} if os.path.exists(out) else set()
    todo=[(o[1],o[2]) for o in z['order'] if o[4] is None and o[2] not in have];
    if a0[9:]: todo=[(o[1],o[2]) for o in z['order'] if o[2] in a0[9:] and o[2] not in have]     # named types, also ones that have an LP certificate (for maxties.py)
    if os.environ.get('REV'): todo.reverse()                 # second process on the same pair, from the other end of the list
    print(len(todo),'types to refute',flush=True)
    def go(q):
        d,f=q; T=tuple((int(x.split(':')[0]),tuple(map(int,x.split(':')[1].split('.')))) for x in f.split()); F,X,deg=cnf2(z['R'],z['C'],SD,d,T,e); r=drive.solve(F,lim)
        if r['status']=='SAT': G=[[int(v in r['model']) for v in row] for row in X]; print('SAT!',acheck.check_matrix(G,'g8'))
        with drive.CL:
            print(f,'w',W(T),r['status'],r.get('verdict',''),r['solve_s'],flush=True)
            if r['status']=='UNSAT': open(out,'a').write(';'.join(map(str,[f,r['cnf_sha'],r['proof_sha'],r['proof_bytes'],r['verdict'],r['solve_s']]))+'\n')
    with ThreadPoolExecutor(J) as ex: list(ex.map(go,todo))
    print('end')
