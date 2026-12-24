"""Split the SAT eliminations of one cell over machines (frozen modules, nothing new mathematically).
  plan  OUTDIR m n BASE.json|- N            print live sizes; write shard_i_of_N.json (lists of roots; each names BASE length k and the live-set hash)
  run   OUTDIR m n BASE.json|- SHARD.json TL RESULT.json   refute the shard's roots; every entry gets after=k: it assumed only live(refs[:k]) of BASE
  merge OUTDIR m n BASE.json|- OUT.json RESULT.json...     refs = BASE + results; final LP; writes a normal cell file (check with referee_check.py cell/sha)
BASE is a partial or empty list {"sat":[...]}. Because every shard assumes the same live set, which is proved from BASE alone, no shard relies on another."""
import sys,json,os,hashlib,time
import chain,local,joint
from multiprocessing import Pool
def setup(D,m,n,base):
    cert=chain.ledger();led=set(cert)
    for f in os.listdir(D):
        if f.endswith('.json'): r=json.load(open(f'{D}/{f}'));cert[r['m'],r['n']]=r['ex']
    cert.pop((m,n),None);U=chain.bounds(cert);e=chain.table()[m,n]+1;assert U[m,n]==e
    cells=[]
    for a,b in((m,n),(n,m)):
        try: cells.append(local.Cell(a,b,e,U))
        except local.TooBig: cells.append(None)
    refs=json.load(open(base))['sat'] if base!='-' else []
    prior=sorted([a,b] for a,b in cert if a+b<m+n and (a,b) not in led)
    if all(cells): J=joint.Joint(*cells);live=J.live;lp=J.lp;x0=None
    else:
        x0=0 if cells[0] else 1;c=cells[x0]
        def live(d): L=[[],[]];L[x0]=c.live({i for _,i in d});return L
        def lp(L,cost): return c.lp(L[x0],lambda i:cost((x0,i)))
    def dead(R):
        d={(r['side'],r['config']) for r in R}
        return d|{(1-x,i) for x,i in d} if m==n else d
    return e,cells,refs,prior,live,lp,dead,x0
def H(L): return hashlib.sha256(json.dumps(L).encode()).hexdigest()
def job(a): return a[0],local.certify(a[1],a[2],chain.W,str(os.getpid()),1500)
if __name__=='__main__':
    c,D,m,n,base=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),sys.argv[5]
    e,cells,refs,prior,live,lp,dead,x0=setup(D,m,n,base);L=live(dead(refs));k=len(refs);s=x0 or 0
    if c=='plan':
        N=int(sys.argv[6]);print('live',[len(l) for l in L],'after',k)
        R=sorted(L[s],key=lambda i:cells[s].cf[i][2])
        for i in range(N): json.dump(dict(m=m,n=n,after=k,live=H(L),prior=prior,roots=[[s,z] for z in R[i::N]]),open(f'shard_{i}_of_{N}.json','w'))
    elif c=='run':
        J=json.load(open(sys.argv[6]));assert J['live']==H(L) and J['after']==k and J['prior']==prior,'different inputs';out=[]
        with Pool(4) as P:
            for z,q in P.imap_unordered(job,[((x,i),cells[x].spec(i,L[x]),int(sys.argv[7])) for x,i in J['roots']]):
                if q['rc']==20 and q['verdict']=='s VERIFIED UNSAT': q.pop('rc');out.append(dict(side=z[0],config=z[1],after=k,**q))
                elif q['rc']==10: print('SAT!',z)
                json.dump(dict(live=H(L),after=k,sat=out),open(sys.argv[8],'w'))
        print('refuted',len(out),'of',len(J['roots']))
    elif c=='merge':
        for f in sys.argv[7:]: r=json.load(open(f));assert r['live']==H(L) and r['after']==k;refs+=r['sat']
        F=live(dead(refs));r=lp(F,lambda z:1);print('live',[len(l) for l in F],'lp',r[0])
        if r[0]=='inf': json.dump(dict(m=m,n=n,ex=e-1,e=e,mode='two-sided' if x0 is None else 'one-sided',side=x0,configs=[len(q.cf) if q else None for q in cells],sat=refs,farkas=r[1],final_live=[len(l) for l in F],prior=prior,complete=True),open(sys.argv[6],'w'))
