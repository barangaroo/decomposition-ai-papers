"""Elementarity audit.  Ledger from convexity + deletion only (no published value), wavefront to N.
mode 1: level-1 (one side).  mode 2: level-1 + two-sided tree with Farkas leaves only (a tree with a SAT leaf counts as failure).  audit.py mode N out.json procs"""
import json,sys,time; ARG=sys.argv; sys.argv=['x']
import certify as Z; from certify import *
S='/tmp/claude-0/s/905588967860/scratchpad/'
class HasSat(Exception): pass
def nosat(t):
    if 'sat' in t: return False
    return True if 'w' in t else nosat(t['lo']) and nosat(t['hi'])
def surv(P,L,e):
    q,ok=seqs(P,L,e,Z.UB,60000)
    return None if not ok else [s for s in q if level1(P,L,e,s) is None]
def cell(a):
    k,lb,ub,mode=a; Z.UB.clear(); Z.UB.update(ub); m,n=k; u=min(roman(m,n),roman(n,m))
    if m>2: u=min(u,Z.UB(m-1,n)*m//(m-1))
    if n>m: u=min(u,Z.UB(m,n-1)*n//(n-1))
    while u>lb:
        Z.UB[k]=u
        try: C=surv(m,n,u); R=surv(n,m,u) if C else []
        except Stuck: break
        if C is None or R is None: break
        if C and R:
            if mode==1 or not ((n<=35 and m<=31) or (m<=22 and n<=44)): break       # two-sided step only where a target can use it
            t0=time.time(); good=True
            for c in C:
                for r in R:
                    if time.time()-t0>25: good=False; break
                    try: t=tree(m,n,u,c,r,False) or tree(m,n,u,c,r,True)
                    except Stuck: good=False; break
                    if not nosat(t): good=False; break
                if not good: break
            if not good: break
        u-=1
    return k,u
if __name__=='__main__':
    mode=int(ARG[1]); N=int(ARG[2]); W={tuple(map(int,k.split(','))):v[0] for k,v in json.load(open(S+'lb2.json')).items()}
    ub={}; nk=lambda a,b:(min(a,b),max(a,b)); todo={(m,n) for n in range(2,N+1) for m in range(2,n+1)}; run={}
    with Pool(int(ARG[4])) as p:
        while todo or run:
            for k in sorted(todo,key=lambda k:(sum(k),k)):
                if len(run)>=int(ARG[4])*3: break
                m,n=k
                if (m==2 or nk(m-1,n) in ub) and (n==m or n==2 or nk(m,n-1) in ub): run[k]=p.apply_async(cell,((k,W[k],dict(ub),mode),)); todo.discard(k)
            dn=[k for k in run if run[k].ready()]
            if not dn: time.sleep(.01)
            for k in dn: _,ub[k]=run.pop(k).get()
    json.dump({f'{a},{b}':v for (a,b),v in ub.items()},open(ARG[3],'w')); print('DONE',mode)
