"""Full inductive sweep: LP over row types -> joint LP/MIP -> type enumeration -> typed SAT.
sweep3.py N lbfile tag budget sat_tl maxpairs [m_plus_n_start ubfile]"""
import json,sys,time
from multiprocessing import Pool
A=sys.argv; sys.argv=["x"]
import sweep1; from sweep1 import roman,seqs,one
from joint import *; from cnt import enum; import sattype as Q
S='/tmp/claude-0/s/905588967860/scratchpad/'; UB=sweep1.UB
def pair(m,n,u,c,r,tl,t1):
    """'INF' | ('SAT',R) | ('OPEN',why)"""
    if solve(build(m,n,u,c,r,UB,False))=='INF': return 'INF',
    sy=build(m,n,u,c,r,UB)
    if solve(sy)=='INF' or solve(sy,True,10)=='INF': return 'INF',
    sol,ok=enum(m,n,u,c,r,UB,400,'xy',20); to=0
    for s in sol:
        if time.time()>t1: return 'OPEN','budget',len(sol),ok
        for K,o,T in ((Q.K1,(),tl/6),(Q.K2,(),tl/6),(Q.K1,(),tl),(Q.K2,(),tl)):
            z,R=Q.solve(m,n,cls(c)[0],cls(r)[0],Q.order(s,'x',K),Q.order(s,'y',K),max(2,T),o)
            if z!='TO': break
        if z=='SAT': return 'SAT',R
        if z=='TO': to+=1
    return ('INF',) if ok and not to else ('OPEN','to' if to else 'enum',len(sol),to)
def cell(a):
    m,n,lb,budget,tl,mx,ub=a; UB.clear(); UB.update(ub); t0=time.time()
    u=min(roman(m,n),roman(n,m),ub.get((m,n),10**9))
    if m>2: u=min(u,UB(m-1,n)*m//(m-1))
    if n>m: u=min(u,UB(m,n-1)*n//(n-1))
    u0=u; left=[]; info=[]; wit=None
    while u>lb:
        left=[]; Ls=[]
        for P,L in ((m,n),(n,m)):
            q,ok=seqs(P,L,u,UB,20000)
            if not ok: Ls.append(None); continue
            Z=[s for s in q if one((P,L,u,s))[1] is None]
            Ls.append(Z); info.append((u,P,len(q),len(Z)))
            if not Z: break
        if any(z==[] for z in Ls): u-=1; continue
        if None in Ls: left=[('many',)]; break
        C,R=Ls; J=[(c,r) for c in C for r in R]; bad=0
        for c,r in J:
            if time.time()-t0>budget or bad>=mx: left.append((c,r,'untried')); bad+=1; continue
            z=pair(m,n,u,c,r,tl,t0+budget)
            if z[0]=='SAT': wit=(u,z[1]); lb=u; break
            if z[0]=='OPEN': left.append((c,r)+z[1:]); bad+=1
        info.append((u,'pairs',len(J),len(left)))
        if wit or left: break
        u-=1
    return m,n,lb,u0,u,info,left if u>lb else [],wit,round(time.time()-t0,1)
if __name__=='__main__':
    # wavefront scheduling: a cell starts once every smaller cell it may cite (m-1,n),(m,n-1) is finished
    N=int(A[1]); LBF=A[2]; tag=A[3]; budget=float(A[4]); tl=float(A[5]); mx=int(A[6]); procs=int(A[7])
    LB={tuple(map(int,k.split(','))):v[0] for k,v in json.load(open(S+LBF)).items()}
    ub={}; left={}; ub0={}
    if len(A)>8: ub0={tuple(map(int,k.split(','))):v for k,v in json.load(open(S+A[8])).items()}
    out=open(S+f'lvl{tag}.log','w'); K=[(m,n) for n in range(2,N+1) for m in range(2,n+1)]; todo=set(K); run={}
    nk=lambda a,b:(min(a,b),max(a,b))
    def save():
        json.dump({f'{a},{b}':v for (a,b),v in {**ub0,**ub}.items()},open(S+f'ub{tag}.json','w')); json.dump(left,open(S+f'left{tag}.json','w'))
    last=time.time()
    with Pool(procs) as p:
        while todo or run:
            for k in sorted(todo,key=lambda k:(sum(k),k)):
                if len(run)>=procs*3: break
                m,n=k
                if (m==2 or nk(m-1,n) in ub) and (m==n or n==2 or nk(m,n-1) in ub):
                    run[k]=p.apply_async(cell,((m,n,LB[k],budget,tl,mx,{**ub0,**ub}),)); todo.discard(k)
            dn=[k for k in run if run[k].ready()]
            if not dn: time.sleep(0.01); continue
            for k in dn:
                m,n,lb,u0,u,info,lf,wit,t=run.pop(k).get(); ub[k]=u; left[f'{m},{n}']=lf
                if wit:
                    print('*** NEW LB',m,n,wit[0],file=out)
                    open(S+'sat.jsonl','a').write(json.dumps([[m,n],None,None,'SAT',wit[1],0])+'\n')
                print(m,n,'LB',lb,'start',u0,'UB',u,'gap',u-lb,info,[x[2:] for x in lf[:3]],t,file=out,flush=True)
            if time.time()-last>10: save(); last=time.time()
    save(); print('DONE',file=out,flush=True)
