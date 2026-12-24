"""Targeted at the conditional w-bound of mode d: graphs where some row outside the root's tree (and of smaller degree) has w > w(root)."""
from rlib import *
import time
t0=time.time(); P,E=load(); PB,EB=load([('penc',"if mode == 'w': le(Z, w)","if mode in 'wd': le(Z, w)")]); C=Checker(P,E,True); B=Checker(PB,EB,True)
rng=random.Random(9); n=caught=0; fails=[]
for m,q in ((6,8),(7,7),(6,9),(7,8),(8,8),(7,10),(8,9),(5,12)):
    for K in range(max(T(m-1,q),T(m,q-1))+1,T(m,q)+1):
        if time.time()-t0>70: break
        for g in enum_all(m,q,K):
            for side,G,N in (('r',g,q),('c',transpose(g,q),m)):
                co=cols_of(G,N); hit=False
                for r in roots(G,co,'d'):
                    tree=1<<r
                    for c in bits(G[r]): tree|=co[c]
                    hit|=any(not tree>>i&1 and wval(G,co,i)>wval(G,co,r) for i in range(len(G)))
                if hit:
                    n+=1; fails+=C.check(g,q,T,'true',9,rng,side,'d'); caught+=bool(B.check(g,q,T,'true',9,rng,side,'d'))
print('targeted graphs/sides',n,'checks',C.n,'FAILURES',len(fails),'; mutated copy (w unconditional) caught on',caught,'%.0fs'%(time.time()-t0))
