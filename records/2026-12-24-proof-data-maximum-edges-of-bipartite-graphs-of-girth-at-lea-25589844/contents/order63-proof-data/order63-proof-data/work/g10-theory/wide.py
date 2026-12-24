"""Cells outside the table (up to 62 columns), same prover as chain.py. New file; local.py, joint.py, enc.cpp and chain.prove are used unchanged.
Bounds: chain.bounds(..., M=62). Its only step beyond the ledgers and the star bound is: a graph with sides (a,b), girth >= 10 and e edges has a vertex of degree <= floor(e/a) on the a-side;
deleting it leaves a graph with sides (a-1,b) and >= e-floor(e/a) edges, so e-floor(e/a) <= U(a-1,b); the same for the b-side. This holds for every a, b, not only for b <= 33.
Order of roots only: if e = q*m + r, some row has degree <= q, and if r > 0 some row has degree >= q+1. So refuting all live roots of either class suffices; the smaller class goes first.
Usage: wide.py OUTDIR --goals=m,n,target;... [--assume=FILE.json] [--procs=4] [--tl=600] [--cellmax=20000] [--first=INDICES.json (single goal; order only)]     FILE.json = [[m,n,value],...]
Result files OUTDIR/m_n_eE.json: as in cells/, plus 'assumed' (all assumed bounds of the run) and 'inputs' (file values of all earlier results of OUTDIR)."""
import sys,os,json,time
from multiprocessing import Pool
import chain,local
def load(D,assume):
    led=chain.ledger();cert=dict(led)
    for f in sorted(os.listdir(os.path.join(local.HERE,'cells'))):
        if f.endswith('.json'): r=json.load(open(os.path.join(local.HERE,'cells',f)));cert[r['m'],r['n']]=min(r['ex'],cert.get((r['m'],r['n']),999))
    for a,b,v in assume: cert[a,b]=min(v,cert.get((a,b),999))
    own=[]
    for f in sorted(os.listdir(D)):
        if f.endswith('.json') and '_e' in f: r=json.load(open(f'{D}/{f}'));own.append([r['m'],r['n'],r['ex']]);cert[r['m'],r['n']]=min(r['ex'],cert.get((r['m'],r['n']),999))
    return led,cert,own
def first(m,n,e,U,log):
    try: c=local.Cell(m,n,e,U)
    except local.TooBig: return ()
    L=c.live(());d=lambda i:c.ty[c.cf[i][0]][0];q,r=divmod(e,m);lo=[i for i in L if d(i)<=q];hi=[i for i in L if d(i)>q]
    A=hi if r and len(hi)<len(lo) else lo;log(f'   live {len(L)}: degree <={q}: {len(lo)}, >{q}: {len(hi)}; first {len(A)}');return sorted(A,key=lambda i:c.cf[i][2])
if __name__=='__main__':
    D=sys.argv[1];o=dict(x[2:].split('=',1) for x in sys.argv[2:]);os.makedirs(D,exist_ok=True);assume=json.load(open(o['assume'])) if 'assume' in o else []
    log=lambda s:print(time.strftime('%H:%M:%S'),s,flush=True)
    with Pool(int(o.get('procs',4))) as P:
        for g in o['goals'].split(';'):
            m,n,t=map(int,g.split(','));led,cert,own=load(D,assume);U=chain.bounds(cert,m+n,62);u=U[m,n];log(f'goal ({m},{n})<={t}, now U={u}')
            while u>t:
                U[m,n]=U[n,m]=u;pr=sorted([a,b] for a,b in cert if a+b<=m+n and (a,b) not in led and (a,b)!=(m,n))
                r=chain.prove(m,n,u,U,int(o.get('tl',600)),float(o.get('cellmax',20000)),P,log,f'{D}/{m}_{n}_{u}.partial',pr,'greedy',json.load(open(o['first'])) if 'first' in o else first(m,n,u,U,log))
                if not r: break
                json.dump(dict(r,prior=pr,assumed=assume,inputs=own,complete=True),open(f'{D}/{m}_{n}_e{u}.json','w'));u-=1
            log(f'({m},{n}): '+(f'<= {t} OK' if u<=t else f'OPEN at {u}'))
