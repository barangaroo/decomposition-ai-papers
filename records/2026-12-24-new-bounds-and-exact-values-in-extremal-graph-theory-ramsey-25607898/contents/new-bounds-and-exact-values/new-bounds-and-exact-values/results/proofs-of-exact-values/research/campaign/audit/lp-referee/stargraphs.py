"""stargraphs.py DIR m n [drops] : real graphs against the rules of lpcheck.py.  Known extremal graph of size (m,n), then with 1..drops random edges removed; e = its edges, bounds from DIR.
Its degree pair must be on my list, every star of its rows and columns on my list of stars."""
import sys,glob,os,random
D0,m0,n0=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); dr=int(sys.argv[4]) if len(sys.argv)>4 else 3; sys.path.insert(0,'..'); import acheck
f=glob.glob(f'../../../results/bipartite-girth8-rect/certs/b46_m{m0}_n{n0}_e*.g6')[0]; B0=acheck.matrix(acheck.g6(open(f).read()),m0); src=open('lpcheck.py').read().split("if __name__=='__main__':")[0]; random.seed(5)
for k in range(dr+1):
    B=[list(r) for r in B0]
    for i,j in random.sample([(i,j) for i in range(m0) for j in range(n0) if B[i][j]],k): B[i][j]=0
    e0=acheck.check_matrix(B,'g8'); g={}; sys.argv=['x',D0,str(m0),str(n0),str(e0)]; exec(src,g); R=[sum(r) for r in B]; C=[sum(c) for c in zip(*B)]; N=(g['Counter'](R),g['Counter'](C)); lost=0
    for side,A,own,opp in ((0,B,R,C),(1,[list(z) for z in zip(*B)],C,R)):
        S={d:set(g['stars'](d,N[1-side],side)) for d in N[side]}
        lost+=sum(tuple(sorted(opp[j] for j,x in enumerate(r) if x)) not in S[own[i]] for i,r in enumerate(A))
    r,c=sorted(R),sorted(C); pr=[0]+[sum(r[:a]) for a in range(1,m0+1)]; pc=[0]+[sum(c[:b]) for b in range(1,n0+1)]
    ok=all(pr[a]+pc[b]>=g['req'](a,b) for a in range(m0+1) for b in range(n0+1) if a+b and (a<m0 or b<n0)); print((m0,n0),'edges',e0,'stars lost',lost,'; degree pair allowed',ok)
