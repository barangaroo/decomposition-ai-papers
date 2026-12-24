"""satisfiability of small parameter sets: referee's plain encoder (column-side girth, double-lex) vs OR over their cases"""
import sys, itertools, subprocess, time
sys.path.insert(0,'/home/user/decomposition.ai/research/campaign/g8-m26-29'); sys.dont_write_bytecode=True
import encode_root as er, shapes as sh
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
CAD='/home/user/decomposition.ai/research/f42-work/bin/cadical'
def mine(m,n,E,r2,c2,lim=240):
    x=[[a*n+j+1 for j in range(n)] for a in range(m)]; top=[m*n]; cl=[]
    def new(): top[0]+=1; return top[0]
    def card(f,l,k):
        c=f(lits=l,bound=k,top_id=top[0],encoding=EncType.totalizer); top[0]=max(top[0],c.nv); cl.extend(c.clauses)
    S={}
    for i,j in itertools.combinations(range(n),2):          # column pairs share at most one row
        for a,b in itertools.combinations(range(m),2): cl.append([-x[a][i],-x[a][j],-x[b][i],-x[b][j]])
        S[i,j]=s=new()
        for a in range(m): cl.append([-x[a][i],-x[a][j],s])
    for i,j,k in itertools.combinations(range(n),3):        # hexagon on columns i,j,k
        for u,v,w in ((i,j,k),(i,k,j),(j,k,i)):             # u,v meet in row a; both meet w -> a in w
            p,q=S[tuple(sorted((u,w)))],S[tuple(sorted((v,w)))]
            for a in range(m): cl.append([-x[a][u],-x[a][v],-p,-q,x[a][w]])
    def degs(vecs,r):
        fl=[]
        for v in vecs:
            card(CardEnc.atleast,v,2)
            if r: f=new(); fl.append(f); card(CardEnc.atleast,v+[f],3)
            else: card(CardEnc.atleast,v,3)
        for f,g in itertools.combinations(fl,2): cl.append([-f,-g])
    R=x; C=[[x[a][j] for a in range(m)] for j in range(n)]
    degs(R,r2); degs(C,c2); card(CardEnc.equals,sum(x,[]),E)
    for L in (R,C):
        for u,v in zip(L,L[1:]):
            e=None
            for t in range(len(u)):
                p=[] if e is None else [-e]; cl.append(p+[u[t],-v[t]]); f=new(); cl.append(p+[-u[t],-v[t],f]); cl.append(p+[u[t],v[t],f]); e=f
    open('s.cnf','w').write('p cnf %d %d\n'%(top[0],len(cl))+''.join(' '.join(map(str,c))+' 0\n' for c in cl))
    return {10:'SAT',20:'UNSAT'}.get(subprocess.run(['nice',CAD,'-q','-t',str(lim),'s.cnf'],stdout=subprocess.DEVNULL).returncode,'timeout')
def theirs(job):
    L=sh.cases(*job); m,n=job[:2]; k=0
    for s,q in L:
        enc,_=er.build(*job,s,q)
        with Solver('cadical153',bootstrap_with=er.girth_part(m,n)[0]) as S:
            S.append_formula(enc.cl); k+=S.solve()
    return len(L),k
J=[(14,14,42,0,0),(14,14,41,1,1),(15,15,45,0,0),(15,15,44,1,1),(15,15,44,0,1),(16,16,48,0,0),(16,16,47,1,1),(16,15,47,1,0),(15,16,47,0,1),(17,17,51,0,0),(17,17,50,1,1),(17,16,50,1,0),(17,18,53,0,1),(18,18,54,0,0),(18,18,53,1,1),(18,17,53,1,0),(19,19,57,0,0),(18,19,56,0,1),(19,19,56,1,1),(20,20,60,0,0),(20,20,61,0,0),(19,20,59,0,1),(20,21,63,0,0),(20,21,62,0,1)]
bad=0; dec=0
for j in J:
    t=time.time(); nc,k=theirs(j); t1=time.time(); r=mine(*j); a='SAT' if k else 'UNSAT'
    st='undecided' if r=='timeout' else 'agree' if r==a else 'DISAGREE'; bad+=st=='DISAGREE'; dec+=st!='undecided'
    print(j,'cases',nc,'sat cases',k,a,'| plain',r,'|',st,'%.0fs %.0fs'%(t1-t,time.time()-t1),flush=True)
print('decided',dec,'of',len(J),'disagree',bad)
