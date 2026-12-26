"""plantfix.py DIR m n : take the witness of (m,n), choose a root, relabel the graph into the layout of refute_types.cnf by hand, fix ALL entries, and require SAT."""
import sys,os,subprocess,random,glob
Z,m0,n0=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); here=os.path.abspath('.')
src=open('refute_types.py').read().split("\nif __name__=='__main__':")[0].replace('__file__',"'"+here+"/refute_types.py'"); sys.path.insert(0,here+'/..'); import acheck
B=acheck.matrix(acheck.g6(open(glob.glob('../../../results/bipartite-girth8-rect/certs/b46_m%d_n%d_e*.g6'%(m0,n0))[0]).read()),m0); E=sum(map(sum,B)); sys.argv=['x',Z,str(m0),str(n0),str(E),'1','1']; exec(src)
rnd=random.Random(7); ok=bad=0
def layout(A,i):
    M,N=len(A),len(A[0]); rd=[sum(x) for x in A]; cd=[sum(x) for x in zip(*A)]
    nb=sorted(([cd[q],sorted((rd[h],h) for h in range(M) if h!=i and A[h][q]),q] for q in range(N) if A[i][q]),key=lambda z:(z[0],[x for x,_ in z[1]]))
    T=tuple((k,tuple(x for x,_ in L)) for k,L,_ in nb); R=[i]; C=[q for *_,q in nb]; blk=[]
    for k,L,q in nb:
        for _,h in L: R.append(h); ch=[z for z in range(N) if A[h][z] and z!=q]; blk.append((len(C),len(C)+len(ch))); C+=ch
    assert len(set(C))==len(C) and len(set(R))==len(R); lo=len(R); blk.append((len(C),N)); C+=[z for z in range(N) if z not in set(C)]
    left=[rd[h] for h in range(M) if h not in set(R)]; out=sorted((h for h in range(M) if h not in set(R)),key=lambda h:rd[h]); R+=out
    while True:
        old=(R[:],C[:]); R=R[:lo]+sorted(R[lo:],key=lambda h:(rd[h],[-A[h][z] for z in C]))
        for a,b in blk: C[a:b]=sorted(C[a:b],key=lambda z:[-A[h][z] for h in R])
        if old==(R,C): return T,[[A[h][z] for z in C] for h in R]
r=tuple(sorted(map(sum,B))); c=tuple(sorted(map(sum,zip(*B)))); jobs=[(0,i) for i in range(m0)]+[(1,j) for j in range(n0)]; rnd.shuffle(jobs)
for side,i in jobs[:6]:
    A=B if side==0 else [list(z) for z in zip(*B)]; T,X0=layout(A,i); F,X,deg=cnf(r,c,side,sum(A[i]),T,E)
    for a,row in enumerate(X0):
        for b,v in enumerate(row): F.add(X[a][b] if v else -X[a][b])
    p='%s/pf_%d_%d.cnf'%(os.environ['AUDIT_TMP'],m0,n0); open(p,'w').write(F.text()); rc=subprocess.run([drive.B+'/cadical','-q','-n',p],stdout=subprocess.DEVNULL).returncode; ok+=rc==10; bad+=rc!=10; os.remove(p)
print((m0,n0),'edges',E,'roots tested',ok+bad,'satisfiable',ok,'FAILED',bad)
