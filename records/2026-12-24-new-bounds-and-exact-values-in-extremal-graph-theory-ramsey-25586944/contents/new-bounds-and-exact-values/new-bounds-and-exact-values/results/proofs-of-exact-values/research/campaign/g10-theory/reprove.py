"""Second run of all SAT refutations of a cell file: rebuild each CNF from the recorded live set, compare its sha256, solve again, cake_lpr. Resumable.
reprove.py CELLFILE LOG.csv [--skip=side:config,...] [--tl=3000] [--heap=2500] [--procs=4]   (bounds come from the cell files next to CELLFILE; needs G10WORK)"""
import sys,os,json,csv,time
from multiprocessing import Pool
import chain,local,joint
o=dict(x[2:].split('=',1) for x in sys.argv[3:]);W=os.environ['G10WORK']
def job(a):
    k,z,sp=a;q=local.certify(sp,int(o.get('tl',3000)),W,heap=int(o.get('heap',2500)));return k,z,q
if __name__=='__main__':
    r=json.load(open(sys.argv[1]));D=os.path.dirname(os.path.abspath(sys.argv[1]));m,n,e=r['m'],r['n'],r['e'];cert=chain.ledger()
    for a,b in r['prior']: cert[a,b]=json.load(open(f'{D}/{a}_{b}.json'))['ex']
    U=chain.bounds(cert);assert U[m,n]==e;A=local.Cell(m,n,e,U)
    if r['mode']=='two-sided': c=[A,A if m==n else local.Cell(n,m,e,U)];live=joint.Joint(*c).live
    else:
        x0=r['side'];c=[None,None];c[x0]=A if x0==0 else local.Cell(n,m,e,U)
        def live(d): L=[[],[]];L[x0]=c[x0].live({i for _,i in d});return L
    skip={tuple(map(int,x.split(':'))) for x in o.get('skip','').split(',') if x}
    L=sys.argv[2];done=set()
    if os.path.exists(L): done={(int(x['side']),int(x['config'])) for x in csv.DictReader(open(L)) if x['ok']=='1'}
    new=not os.path.exists(L);f=open(L,'a',newline='');w=csv.writer(f)
    if new: w.writerow('side,config,after,hash_equal,rc,verdict,ok,proof_sha,proof_bytes,seconds'.split(','))
    def jobs():
        last=None
        for k,z in enumerate(r['sat']):
            if (z['side'],z['config']) in skip|done: continue
            if 'leaves' in z: raise SystemExit('split roots: use split.py reprove')
            if z['after']!=last:
                last=z['after'];d={(y['side'],y['config']) for y in r['sat'][:last]};d|={(1-x,i) for x,i in d} if m==n else set();Lv=live(d)
            yield k,z,c[z['side']].spec(z['config'],Lv[z['side']])
    from threading import Semaphore
    np=int(o.get('procs',4));sem=Semaphore(2*np)
    def feed():
        for x in jobs(): sem.acquire();yield x
    N=G=H=0;bad=[];t0=time.time()
    with Pool(np) as P:
        for k,z,q in P.imap_unordered(job,feed()):
            sem.release();he=q['cnf_sha']==z['cnf_sha'];ok=he and q['rc']==20 and q['verdict']=='s VERIFIED UNSAT';N+=1;G+=ok;H+=he
            w.writerow([z['side'],z['config'],z['after'],int(he),q['rc'],q['verdict'].replace('\n',' '),int(ok),q['proof_sha'],q['proof_bytes'],q['seconds']]);f.flush()
            if not ok: bad.append(z['config']);print('NOT OK',z['config'],he,q,flush=True)
            if N%50==0: print(N,'run',G,'ok',H,'hash equal',round(time.time()-t0),'s',flush=True)
    print('DONE run',N,'ok',G,'hash equal',H,'failures',bad,'skipped',len(skip),'done before',len(done),flush=True)
