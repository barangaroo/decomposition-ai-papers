"""For every SAT leaf in certs/ : regenerate the CNF, run cadical --lrat through a FIFO into cake_lpr, append to satproofs.csv.
usage: satproofs.py N tl procs"""
import sys,json,gzip,glob,os,csv,subprocess,tempfile,hashlib,time,shutil
HERE=os.path.dirname(os.path.abspath(__file__)); BIN=HERE+'/../../f42-work/bin/'
import sattype as Q
from multiprocessing import Pool
def leaves(t):
    if 'sat' in t: yield t['sat']
    elif 'v' in t: yield from leaves(t['lo']); yield from leaves(t['hi'])
def prove(a):
    m,n,e,c,r,sat,tl=a; ks=sorted(set(c),reverse=True); rs=sorted(set(r),reverse=True)
    sol={(k[0],tuple(json.loads(k[1:]))):v for k,v in sat.items()}
    for T in sorted({min(tl,4),min(tl,30),tl}):
        for o in ('few','deg'):
            txt=Q.text(Q.cnf(m,n,ks,rs,sol,o)); h=hashlib.sha256(txt.encode()).hexdigest(); d=tempfile.mkdtemp(dir=os.environ.get('TMPDIR','/tmp')); t0=time.time()
            open(d+'/f.cnf','w').write(txt)
            sh=f'cd {d}; mkfifo p1 p2; ( {BIN}cadical -q -n -t {int(T)} f.cnf --lrat --binary=false p1 >cad.out; echo $? >rc ) & ( tee p2 <p1 | tee >(wc -c >bytes) | sha256sum | cut -d" " -f1 >psha ) & {BIN}cake_lpr f.cnf p2 >cake.out 2>&1; wait; sleep 0.05'
            subprocess.run(['bash','-c',sh],stderr=subprocess.DEVNULL)
            R=lambda f:open(d+'/'+f).read().strip() if os.path.exists(d+'/'+f) else ''
            rc=R('rc'); v=(R('cake.out').splitlines() or [''])[-1]; out=[m,n,e,o,h,R('psha'),R('bytes'),v,round(time.time()-t0,1),json.dumps([c,r,sat])]; shutil.rmtree(d)
            if rc=='20' and v=='s VERIFIED UNSAT': return out
            if rc=='10': return [m,n,e,o,h,'','','SAT!','',json.dumps([c,r,sat])]
    return [m,n,e,'','','','','TIMEOUT','',json.dumps([c,r,sat])]
if __name__=='__main__':
    N=int(sys.argv[1]); tl=int(sys.argv[2]); J=[]; F=HERE+'/satproofs.csv'; H='m,n,e,order,cnf_sha,proof_sha,proof_bytes,verdict,seconds,leaf'.split(',')
    done=set()
    if os.path.exists(F): done={(r['m'],r['n'],r['e'],r['leaf']) for r in csv.DictReader(open(F)) if r['verdict']=='s VERIFIED UNSAT'}
    else: csv.writer(open(F,'w')).writerow(H)
    for f in glob.glob(HERE+'/certs/*.gz'):
        d=json.load(gzip.open(f,'rt'))
        if d['n']>N: continue
        for ref in d['ref']:
            for p in ref.get('pairs',[]):
                for s in leaves(p['tree']):
                    if (str(d['m']),str(d['n']),str(ref['e']),json.dumps([p['c'],p['r'],s])) not in done: J.append((d['m'],d['n'],ref['e'],p['c'],p['r'],s,tl))
    J.sort(key=lambda j:j[0]+j[1]); print(len(J),'leaves to prove'); bad=0
    with Pool(int(sys.argv[3])) as p:
        for x in p.imap_unordered(prove,J):
            if x[7]=='s VERIFIED UNSAT':
                with open(F,'a') as g: csv.writer(g).writerow(x)
            else: bad+=1; print(x[:3],x[7],x[9],flush=True)
    print('failed',bad)
