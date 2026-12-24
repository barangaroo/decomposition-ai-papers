import csv,glob,os,sys,tempfile
C='/tmp/claude-0/s/621433997555/scratchpad/g8pairs/research/campaign/'; sys.path.insert(0,C+'g8-b')
from pairs import pairs
from run_types import name,run
P='/home/user/decomposition.ai/research/'
E={}
def put(a,b,v): k=(min(a,b),max(a,b)); E[k]=min(E.get(k,999),v)
for r in csv.DictReader(open(P+'results/bipartite-girth8-rect/certified_upper.csv')):
    if r['cake_lpr_verdict']=='s VERIFIED UNSAT': put(int(r['m']),int(r['n']),int(r['ex']))
for r in csv.DictReader(open(P+'results/sat-certification/certified_cells.csv')):
    if r['fam']=='46' and r['check']=='s VERIFIED UNSAT': put(int(r['m']),int(r['n']),int(r['value']))
skip=set()
for f in glob.glob(P+'campaign/g8-*/certified.csv'):
    for r in csv.DictReader(open(f)):
        k=(int(r['m']),int(r['n']))
        if r['family'] in('g8','girth8') and k not in skip: put(*k,int(r['ex']))
put(19,22,64)   # g8-e a9f4a66 and g8-theory line, both re-proved here
def close():
    U={};g=lambda a,b:0 if min(a,b)<=0 else U[min(a,b),max(a,b)]
    for N in range(2,75):
        for a in range(1,N//2+1):
            b=N-a;u=min(a*b,b+a*a//4,a+b*b//4,E.get((a,b),999))
            while u and (u-u//a>g(a-1,b) or u-u//b>g(a,b-1)): u-=1
            U[a,b]=u
    return U
if "gap" in sys.argv: cells=[]
cells=cells if "gap" in sys.argv else [(20,21,65),(20,22,67),(20,23,69),(21,21,67),(21,22,69),(21,23,71),(21,24,73),(22,22,71),(22,23,73),(22,24,75),(22,25,77)]
T={(int(r['m']),int(r['n'])):int(r['ex']) for r in csv.DictReader(open(P+'results/bipartite-girth8-rect/exact_table.csv'))}
new={(int(r['m']),int(r['n'])) for r in csv.DictReader(open(P+'results/bipartite-girth8-rect/exact_table.csv')) if r['new']=='yes'}
U=close(); print('before: table',sum(U[c]==T[c] for c in T),'new',sum(U[c]==T[c] for c in new),'U(19,22)',U[19,22],'U(18,23)',U[18,23]); go='run' in sys.argv; tot=0
for m,n,e in cells:
    led={}
    for f in (C+f'g8-chain/pairs/pairs_{m}_{n}_{e}.csv',C+f'g8-b/conditional/pairs_{m}_{n}_{e}.csv'):
        for r in csv.DictReader(open(f)):
            if r['verdict']=='s VERIFIED UNSAT': led.setdefault(r['type'],set()).add(r['cnf_sha'])
    cm,rm=e-U[min(m,n-1),max(m,n-1)],e-U[m-1,n]; L=[(name(D),name(R)) for D,R in pairs(m,n,e,cm,rm,U)]; miss=[x for x in L if '%s|%s'%x not in led]
    v=h=0
    if go:
        with tempfile.TemporaryDirectory() as t:
            for D,R in L: q=run(m,n,D,t,900,0,R); v+=q[4]=='s VERIFIED UNSAT'; h+=q[1] in led.get(D+'|'+R,())
    print((m,n,e),'mins',cm,rm,'pairs',len(L),'not in a ledger',len(miss),*(('re-proved',v,'hash equal',h) if go else ()),flush=True); tot+=len(L)
    if (go and v==len(L)) or (not go and not miss): E[m,n]=e-1; U=close()
print('after: table',sum(U[c]==T[c] for c in T),'new',sum(U[c]==T[c] for c in new),'gained',sorted(c for c in new if U[c]==T[c])[-14:],'below',[c for c in T if U[c]<T[c]],'pairs',tot)
