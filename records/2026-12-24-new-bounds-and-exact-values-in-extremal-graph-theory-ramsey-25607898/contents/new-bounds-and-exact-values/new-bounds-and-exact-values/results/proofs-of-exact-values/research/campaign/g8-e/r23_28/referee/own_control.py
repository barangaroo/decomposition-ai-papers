#!/usr/bin/env python3
"""Positive control of own.py: 'degree at most 3 (second level) / 4 (outer) further lines', exactly NL further lines in total, no low[] budget.
Models are decoded (BFS girth) and handed to the planted test of enc.py.  usage: WORK=.. own_control.py NL TIMEOUT cases..  """
import os,subprocess,sys,own,random
W=os.environ['WORK']; B=os.path.dirname(os.path.abspath(__file__))+'/../../../../f42-work/bin/cadical'
NL=int(sys.argv[1]); C=own.cases(); real=own.card
sys.argv,av=['x','7','0'],sys.argv; import planted
def relaxed(lits,k,new,cl):
    if len(lits)==own.N: return                      # the budget sum(low)=3
    real(lits[:-1]+[new() for _ in range(k)],k,new,cl)
for i in map(int,av[3:]):
    own.card=relaxed; top,cl=own.build(C[i]); own.card=real
    def new():
        global top; top+=1; return top
    real([own.IDX[t] for t in own.TR],NL,new,cl); f=W+'/oct%d.cnf'%NL; own.write(f,top,cl)
    r=subprocess.run([B,'-q','--seed=%d'%i,'-t',av[2],f],capture_output=True,text=True)
    if r.returncode!=10: print(NL,i,C[i][0],{20:'UNSAT',0:'TIMEOUT'}[r.returncode],flush=True); continue
    v={int(x) for l in r.stdout.splitlines() if l[0]=='v' for x in l[1:].split()}; n,e,g,_=own.decode(v)
    L=list(planted.BALL)+[tuple(x+4 for x in t) for t in own.TR if own.IDX[t] in v]
    assert n==9+NL and e==28+3*NL and g>=8 and planted.own_girth(L)>=8
    a=planted.solve(L,False)
    while 1:
        deg=[sum(x in l for l in L) for x in range(23)]; s0=planted.st(L)
        up=[M for M in ([tuple(sorted(p[x] for x in l)) for l in L] for p in planted.G if all(deg[x]==deg[p[x]] for x in range(23))) if planted.st(M)>s0]
        if not up: break
        L=planted.R.choice(up)
    print(NL,i,C[i][0],'SAT girth',g,'edges',e,'| enc.py accepts: nosb',a,', sb at max',planted.solve(L,True),flush=True)
