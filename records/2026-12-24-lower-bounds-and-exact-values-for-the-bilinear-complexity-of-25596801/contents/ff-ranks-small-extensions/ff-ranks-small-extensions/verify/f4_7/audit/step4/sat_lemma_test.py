# Experiment: lemma-based CNF (k-set/NI clauses) on one depth-3 cube, to gauge SAT difficulty.
import sys,time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
lines=open('tables15.txt').read().split('\n')
NC,n,k=map(int,lines[0].split()); S=[];NI=[]
for c in range(NC):
    S.append(list(map(int,lines[1+3*c+1].split()))); NI.append(list(map(int,lines[1+3*c+2].split())))
a,b=int(sys.argv[1]),int(sys.argv[2]); cube=list(map(int,sys.argv[3].split(',')))
x=lambda i,j:i*n+j+1
cls=[]
for i in range(n):
    for lits in ([x(i,j) for j in range(n)],[x(j,i) for j in range(n)]):
        cls+=CardEnc.equals(lits=lits,bound=1,top_id=n*n,encoding=EncType.pairwise).clauses
full=(1<<n)-1
for U,Ts in ((S[b],NI[a]),(NI[b],S[a])):
    for u in U:
        ue=[i for i in range(n) if u>>i&1]
        for T in Ts:
            cls.append([x(i,j) for i in ue for j in range(n) if not T>>j&1])
for i,v in enumerate(cube): cls.append([x(i,v)])
t=time.time(); s=Solver(name=sys.argv[4] if len(sys.argv)>4 else 'cadical195',bootstrap_with=cls)
r=s.solve(); print('clauses',len(cls),'result',r,'time',round(time.time()-t,1))
