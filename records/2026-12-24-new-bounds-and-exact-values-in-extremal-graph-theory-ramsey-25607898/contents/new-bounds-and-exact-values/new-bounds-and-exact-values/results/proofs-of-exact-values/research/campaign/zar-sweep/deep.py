"""Deep pass: deep.py tag maxsecs_per_cell cells...|auto lo hi  ; refutes UB (and below) for a cell with all cores; updates ub<tag>.json in place; logs deep<tag>.log"""
import sys,json,time,fcntl
ARG=sys.argv; sys.argv=['x']
import certify as Z; from certify import *
from sweep3 import one
def mapinit(): pass
def l1(a):
    P,L,u,s,ub=a; Z.UB.clear(); Z.UB.update(ub); return s,one((P,L,u,s))[1] is None
def tr(a):
    m,n,u,c,r,ub=a; Z.UB.clear(); Z.UB.update(ub)
    try:
        t=tree(m,n,u,c,r,False)
        if t is None: t=tree(m,n,u,c,r,True)
    except Stuck as x: return c,r,None
    from satproofs import leaves
    return c,r,list(leaves(t))
def st(a):
    m,n,c,r,s,tl=a; ks=cls(c)[0]; rs=cls(r)[0]; sol={(k[0],tuple(json.loads(k[1:]))):v for k,v in s.items()}
    for T in (2,8,tl):
        for K in (Q.K1,Q.K2):
            z,R=Q.solve(m,n,ks,rs,Q.order(sol,'x',K),Q.order(sol,'y',K),T)
            if z!='TO': return z,R,c,r,s
    return 'TO',None,c,r,s
def deep(p,m,n,lb,ub,maxt,tl):
    t0=time.time(); u=min(roman(m,n),roman(n,m),ub[m,n],ub[m-1,n]*m//(m-1),ub[min(m,n-1),max(m,n-1)]*n//(n-1) if n>2 else 10**9); wit=None; note=''
    while u>lb:
        v=dict(ub); v[m,n]=u; Z.UB.clear(); Z.UB.update(v); Ls=[]
        for P,L in ((m,n),(n,m)):
            q,ok=seqs(P,L,u,Z.UB,60000)
            if not ok: return u,None,'manyseq',time.time()-t0
            Ls.append([s for s,x in p.imap_unordered(l1,[(P,L,u,s,v) for s in q],chunksize=20) if x])
            if not Ls[-1]: break
        if not Ls[-1]: u-=1; continue
        prs=[(m,n,u,c,r,v) for c in Ls[0] for r in Ls[1]]; J=[]; stuck=0
        for c,r,l in p.imap_unordered(tr,prs):
            if l is None: stuck+=1
            else: J+=[(m,n,c,r,s,tl) for s in l]
            if time.time()-t0>maxt: break
        note=f'pairs {len(prs)} leaves {len(J)} stuck {stuck}'
        if time.time()-t0>maxt: return u,None,note+' treetime',time.time()-t0
        to=0; k=0; it=p.imap_unordered(st,J); kill=False
        for z,R,c,r,s in it:
            k+=1
            if z=='SAT' and wit is None:
                wit=R; open(S+'sat.jsonl','a').write(json.dumps([[m,n],c,r,'SAT',R,0])+'\n'); kill=True; break
            to+=z=='TO'
            if time.time()-t0>maxt or to>8: kill=True; break
        if wit: return u,wit,note+' SAT',time.time()-t0
        if to or stuck or kill: return u,None,note+f' done {k} timeouts {to}',time.time()-t0
        u-=1
    return u,None,note+' closed',time.time()-t0
if __name__=='__main__':
    tag=ARG[1]; maxt=float(ARG[2]); tl=float(ARG[3]); procs=int(ARG[4]); log=open(S+f'deep{tag}.log','a')
    K=[tuple(map(int,x.split(','))) for x in ARG[5:]]
    for m,n in K:
        ub={tuple(map(int,k.split(','))):v for k,v in json.load(open(S+f'ub{tag}.json')).items()}; lb=json.load(open(S+'lb2.json'))[f'{m},{n}'][0]
        p=Pool(procs)
        u,w,note,t=deep(p,m,n,lb,ub,maxt,tl); p.terminate(); p.join()
        ub[m,n]=u; json.dump({f'{a},{b}':v for (a,b),v in ub.items()},open(S+f'ub{tag}.json','w'))
        print(m,n,'LB',u if w else lb,'UB',u,'EXACT' if w or u==lb else 'open',note,round(t,1),file=log,flush=True)
