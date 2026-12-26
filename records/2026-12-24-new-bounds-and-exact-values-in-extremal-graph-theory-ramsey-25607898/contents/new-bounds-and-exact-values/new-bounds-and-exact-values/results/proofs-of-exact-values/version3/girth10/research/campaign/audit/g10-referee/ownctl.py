"""ownctl.py m n [drop] : control of ownlp.py at the TRUE value.  Known graph with ex edges (certs/), minus 'drop' random edges: with e = its number of edges every configuration of its rows and columns
must be on my lists and stay live, and the vector of its counts must solve the LP; so no certificate can exist.  Same bounds as ownlp.py."""
import sys,glob,os,random
m,n=int(sys.argv[1]),int(sys.argv[2]); drop=int(sys.argv[3]) if len(sys.argv)>3 else 0
sys.path.insert(0,'..'); import acheck
f=glob.glob(f'../../../results/bipartite-girth10-rect/certs/*m{m}_n{n}_e*.g6')[0]; B=acheck.matrix(acheck.g6(open(f).read()),m); random.seed(1)
for i,j in random.sample([(i,j) for i in range(m) for j in range(n) if B[i][j]],drop): B[i][j]=0
e=acheck.check_matrix(B,'g10'); src=open('ownlp.py').read(); sys.argv=['ownlp.py',str(m),str(n),str(e)]; __file__=os.path.abspath('ownlp.py'); exec(src[:src.index("rhs={(0,'n')")])
lost=0
for x,A in ((0,B),(1,[list(z) for z in zip(*B)])):
    C=[[i for i in range(len(A)) if A[i][j]] for j in range(len(A[0]))]; R=[[j for j in range(len(A[0])) if A[i][j]] for i in range(len(A))]; ty=[tuple(sorted(len(C[j]) for j in r)) for r in R]; ct=[tuple(sorted(ty[i] for i in c)) for c in C]
    g=[(ty[i],tuple(sorted(ct[j] for j in R[i]))) for i in range(len(A))]; lost+=sum(q not in L[x] for q in g)
print('graph',(m,n),'edges',e,'configurations lost',lost)
# the LP equations: the numbers of the graph's configurations must satisfy every one of them exactly
from collections import Counter as _C
rhs={(0,'n'):m,(0,'e'):e,(1,'n'):n,(1,'e'):e}; tot=_C()
for x,A in ((0,B),(1,[list(z) for z in zip(*B)])):
    C=[[i for i in range(len(A)) if A[i][j]] for j in range(len(A[0]))]; R=[[j for j in range(len(A[0])) if A[i][j]] for i in range(len(A))]; ty=[tuple(sorted(len(C[j]) for j in r)) for r in R]; ct=[tuple(sorted(ty[i] for i in c)) for c in C]
    for i in range(len(A)):
        t,g=ty[i],tuple(sorted(ct[j] for j in R[i])); tot[x,'n']+=1; tot[x,'e']+=len(t)
        for q in g: tot[x,t,q]+=1
        q=pcol((t,g))
        for u in q: tot[1-x,u,q]-=1
print('equations violated',sum(tot[k]!=rhs.get(k,0) for k in set(tot)|set(rhs)))
