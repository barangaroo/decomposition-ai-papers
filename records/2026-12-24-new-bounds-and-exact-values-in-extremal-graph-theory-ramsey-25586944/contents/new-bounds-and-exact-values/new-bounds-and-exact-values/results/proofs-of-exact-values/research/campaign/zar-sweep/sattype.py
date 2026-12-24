"""SAT encoding with row types and column types fixed (one integer solution (x,y) of the joint system).
Rows sorted by type, columns by type.  Per-class exact cardinalities. Double lex inside equal-type runs."""
import json,sys,time,subprocess,tempfile,os
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool,CNF
from collections import Counter
S='/tmp/claude-0/s/905588967860/scratchpad/'
CAD='/home/user/decomposition.ai/research/f42-work/bin/cadical'
def encode(P,L,ks,rs,rows,cols,opt=()):
    """rows: list of row types t (over ks), cols: list of column types u (over rs)"""
    pool=IDPool(); a=[[pool.id(('a',i,j)) for j in range(L)] for i in range(P)]; cl=[]
    rd=[sum(t) for t in rows]; cd=[sum(u) for u in cols]
    def exact(l,k):
        if k==0: cl.extend([-x] for x in l)
        elif k==len(l): cl.extend([x] for x in l)
        elif k==1:
            cl.append(l); cl.extend(CardEnc.atmost(l,1,vpool=pool,encoding=EncType.seqcounter if len(l)>5 else EncType.pairwise).clauses)
        else: cl.extend(CardEnc.equals(l,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    for i in range(P):
        for q,k in enumerate(ks): exact([a[i][j] for j in range(L) if cd[j]==k],rows[i][q])
    for j in range(L):
        for q,d in enumerate(rs): exact([a[i][j] for i in range(P) if rd[i]==d],cols[j][q])
    slack=P*(P-1)//2-sum(x*(x-1)//2 for x in cd); slackc=L*(L-1)//2-sum(x*(x-1)//2 for x in rd)
    for (N,M,A,sl,tg,D) in ((P,L,a,slack,'b',rd),(L,P,[list(z) for z in zip(*a)],slackc,'c',cd)):
        if tg=='c' and 'col' not in opt: continue
        miss=[]
        for i in range(N):
            for h in range(i):
                both=[]
                for j in range(M):
                    if a_zero(rows,cols,ks,rs,i,j,rd,cd,tg) or a_zero(rows,cols,ks,rs,h,j,rd,cd,tg): continue
                    b=pool.id((tg,h,i,j)); both.append(b); cl+=[[-A[h][j],-A[i][j],b],[-b,A[h][j]],[-b,A[i][j]]]
                if not both: continue
                cl+=CardEnc.atmost(both,1,vpool=pool,encoding=EncType.seqcounter).clauses if len(both)>4 else [[-x,-y] for z,x in enumerate(both) for y in both[:z]]
                if sl==0: cl.append(both)
    def lexge(u,v,tag):
        prev=None
        for k in range(len(u)):
            p=[-prev] if prev else []
            cl.append(p+[u[k],-v[k]])
            if k==len(u)-1: break
            e=pool.id((tag,k)); cl.append(p+[-u[k],-v[k],e]); cl.append(p+[u[k],v[k],e]); prev=e
    for i in range(P-1):
        if rows[i]==rows[i+1]: lexge(a[i],a[i+1],('lr',i))
    for j in range(L-1):
        if cols[j]==cols[j+1]: lexge([a[i][j] for i in range(P)],[a[i][j+1] for i in range(P)],('lc',j))
    return CNF(from_clauses=cl),a
def a_zero(rows,cols,ks,rs,i,j,rd,cd,tg):
    if tg=='c': i,j=j,i
    return rows[i][ks.index(cd[j])]==0 or cols[j][rs.index(rd[i])]==0
def order(sol,z,key):
    T=[(n,t) for (a,t),n in sol.items() if a==z]; T.sort(key=key); return [t for n,t in T for _ in range(n)]
def cad(f,tl,extra=()):
    fd,fn=tempfile.mkstemp(suffix='.cnf',dir=S); os.close(fd); f.to_file(fn)
    p=subprocess.run([CAD,'-q','-t',str(int(tl)),*extra,fn],capture_output=True,text=True); os.remove(fn)
    return p.returncode,{int(x) for l in p.stdout.splitlines() if l[:1]=='v' for x in l.split()[1:] if int(x)>0}
def solve(P,L,ks,rs,rows,cols,tl,opt=(),extra=()):
    f,a=encode(P,L,ks,rs,rows,cols,opt); rc,T=cad(f,tl,extra)
    if rc==20: return 'UNSAT',None
    if rc!=10: return 'TO',None
    R=[sum(1<<j for j in range(L) if a[i][j] in T) for i in range(P)]
    assert all((R[i]&R[h]).bit_count()<=1 for i in range(P) for h in range(i)) and sum(x.bit_count() for x in R)==sum(map(sum,rows))
    return 'SAT',R
K1=lambda x:(x[0],x[1]); K2=lambda x:(-sum(x[1]),x[0])
def cnf(m,n,ks,rs,sol,o):
    K={'few':K1,'deg':K2}[o]; return encode(m,n,ks,rs,order(sol,'x',K),order(sol,'y',K))[0]
def text(f): return f'p cnf {f.nv} {len(f.clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in f.clauses)
def sha(m,n,ks,rs,sol,o):
    import hashlib; return hashlib.sha256(text(cnf(m,n,ks,rs,sol,o)).encode()).hexdigest()
