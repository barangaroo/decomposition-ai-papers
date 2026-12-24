#!/usr/bin/env python3
"""drive.py FAM MAXSUM TIMEOUT WORKERS [CSV]: go through all cells m<=n in order of m+n, lowering the proved bound U by
certified refutations until the CNF is SAT (model re-checked) or a checked witness exists.  Resumes from the CSV."""
import sys,os,csv,subprocess,hashlib,threading,time,tempfile
from concurrent.futures import ThreadPoolExecutor
from aenc import *; from bounds import Table; from acheck import *; from cells import witness
B=os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../f42-work/bin'))
TMP=os.environ.get('AUDIT_TMP','/tmp')
import contextlib,fcntl
@contextlib.contextmanager
def room(gb=5.5):
    """start cake_lpr only when enough memory is free: one start at a time over all our processes, then 20 s for it to grow"""
    with open(TMP+'/cake.lock','w') as f:
        fcntl.flock(f,fcntl.LOCK_EX)
        while int(next(l for l in open('/proc/meminfo') if l.startswith('MemAvailable')).split()[1])<gb*1e6: time.sleep(5)
        t=threading.Timer(20,lambda:fcntl.flock(f,fcntl.LOCK_UN)); t.start()
        try: yield
        finally: t.cancel()
def solve(F,timeout,proof=True):
    """returns dict(status, ...). UNSAT only if cake_lpr says so."""
    d=tempfile.mkdtemp(dir=TMP); cnf=d+'/f.cnf'; txt=F if isinstance(F,str) else F.text(); open(cnf,'w').write(txt)
    res={'cnf_sha':hashlib.sha256(txt.encode()).hexdigest()}; t0=time.time()
    try:
        p=d+'/p.lrat'
        with CADS: cad=subprocess.run([B+'/cadical','-q','--lrat=true','--binary=false','-t',str(timeout),cnf,p],stdout=subprocess.PIPE,text=True)
        out=cad.stdout; res['solve_s']=round(time.time()-t0,1); h=hashlib.sha256(); nb=0; v=''
        if cad.returncode==20:
            with open(p,'rb') as f:
                while b:=f.read(1<<20): h.update(b); nb+=len(b)
            for _ in range(4):          # an empty answer means the checker was killed (memory): try again; any other answer is final
                with CAKES, room(): v=subprocess.run([B+'/cake_lpr',cnf,p],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True).stdout
                if v.strip(): break
        res.update(proof_sha=h.hexdigest(),proof_bytes=nb,verdict=v.strip().split('\n')[0] if v else '',total_s=round(time.time()-t0,1))
        if cad.returncode==10:
            res['status']='SAT'; res['model']={int(x) for l in out.split('\n') if l.startswith('v') for x in l[1:].split()}
        elif cad.returncode==20 and v.strip()=='s VERIFIED UNSAT': res['status']='UNSAT'
        else: res['status']='UNKNOWN rc=%s'%cad.returncode
        return res
    finally: subprocess.run(['rm','-rf',d])
OLD={}
def load_old(p):
    if os.path.exists(p):
        for r in csv.reader(open(p)):
            if r[5]=='UNSAT' and r[6]=='s VERIFIED UNSAT': OLD[r[7]]=dict(status='UNSAT',verdict=r[6],cnf_sha=r[7],proof_sha=r[8],proof_bytes=int(r[9]),solve_s=float(r[10]))
SEM=threading.Semaphore(6); CADS=threading.Semaphore(4); CAKES=threading.Semaphore(int(os.environ.get('AUDIT_CAKES','2'))); CL=threading.Lock()   # cake_lpr needs about 4 GB each
def cubes(fam,m,n,E,U,to,**kw):
    """certified case split; every cube must be cake_lpr-verified. One line per cube goes to cubes_<fam>.csv."""
    F0,X0=encode(fam,m,n,E,U,**kw); nb0=len(F0.cl); body=F0.text().split('\n',1)[1]
    full=cube_list(m,n,E,U); t0=time.time(); stop=[]; R=[]
    def one(c,lim,final,a=None):
        nm=' '.join(map(str,c))+('' if a is None else ' a=%d-%d'%a)      # a: range for the number of rows of degree D
        with SEM:
            if stop: return None
            if not counting_feasible(m,n,E,U,c):
                r=dict(status='UNSAT',verdict='COUNTING LEMMA',cnf_sha='',proof_sha='',proof_bytes=0,solve_s=0)
                with CL:
                    with open(f'cubes_{fam}.csv','a') as f: f.write(','.join(map(str,[fam,m,n,E,' '.join(map(str,c)),'UNSAT','COUNTING LEMMA','','',0,0]))+'\n')
                return r
            def text(rc):
                with CL:
                    apply_cube(F0,X0,c)
                    if rc: root_choice(F0,X0,c)
                    nv0=F0.nv
                    if a:
                        assert all(type(F0.rows[r].ge(c[0])) is int for r in range(m))    # never count a constant as a literal
                        count_bits(F0,[F0.rows[r].ge(c[0]) for r in range(m)],*a)
                    nv,F0.nv=F0.nv,nv0
                    ext=F0.cl[nb0:]; del F0.cl[nb0:]
                return 'p cnf %d %d\n'%(nv,nb0+len(ext))+body+''.join(' '.join(map(str,q))+' 0\n' for q in ext)
            for rc in (False,True):    # an identical CNF that was already refuted and verified is reused (restart); new cubes use the root choice
                F=text(rc); h=hashlib.sha256(F.encode()).hexdigest()
                if h in OLD: return OLD[h]
            r=solve(F,lim)
        with CL:
            with open(f'cubes_{fam}.csv','a') as f: f.write(','.join(map(str,[fam,m,n,E,nm,r['status'],r.get('verdict',''),r['cnf_sha'],r.get('proof_sha',''),r.get('proof_bytes',''),r.get('solve_s','')]))+'\n')
            if r['status']=='SAT' or (final and r['status']!='UNSAT'): stop.append(r)
        return r
    # level 1: 'low' and the single degrees D of row 0; level 2: every listed degree sequence below an unsolved D
    tops=[c for c in full if c[0]=='low']+[(D,) for D in sorted({c[0] for c in full}-{'low'})]
    lo,hi=max(0,E-U(m-1,n),-(-E//m)),min(E,U(1,n),n)
    # degrees D of row 0 for which no admissible sequence exists still get their own cube, so the cover needs no counting argument
    tops+=[(D,) for D in range(lo,hi+1) if (D,) not in tops]
    with ThreadPoolExecutor(6) as ex:
        T1=list(ex.map(lambda c:(c,one(c,75,c[0]=='low')),tops)); R=[r for c,r in T1 if r and r['status']=='UNSAT']
        sub=[c for t,r in T1 if not(r and r['status']=='UNSAT') for c in full if c[0]==t[0]]
        if not stop:
            T2=list(ex.map(lambda c:(c,one(c,150,False)),sub)); R+=[r for c,r in T2 if r and r['status']=='UNSAT']
            # level 3: number a of rows of degree D is 1, 2, 3, 4 or >=5 (row 0 has degree D, so a>=1)
            hard=[(c,q) for c,r in T2 if not(r and r['status']=='UNSAT') for q in ((1,1),(2,2),(3,3),(4,4),(5,m))]
            if not stop: R+=[r for r in ex.map(lambda z:one(z[0],to,True,z[1]),hard) if r and r['status']=='UNSAT']
    if stop and stop[0]['status']=='SAT': return stop[0]
    k=len(R); res=dict(cnf_sha='cubes:%d'%k,proof_sha='see cubes file',proof_bytes=sum(r['proof_bytes'] for r in R),solve_s=round(sum(r['solve_s'] for r in R),1),total_s=round(time.time()-t0,1))
    res.update(status='UNKNOWN cubes' if stop else 'UNSAT',verdict='' if stop else 's VERIFIED UNSAT x%d'%sum(r['verdict']!='COUNTING LEMMA' for r in R)+(' + %d by counting lemma'%q if (q:=sum(r['verdict']=='COUNTING LEMMA' for r in R)) else '')); return res
def main():
    fam,maxsum,to,W=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]); out=sys.argv[5] if len(sys.argv)>5 else f'cert_{fam}.csv'
    load_old(f'cubes_{fam}.csv'); T=Table(fam); lock=threading.Lock(); done={}
    FN=['fam','m','n','E','status','verdict','cnf_sha','proof_sha','proof_bytes','solve_s','total_s','bounds_used']
    if os.path.exists(out):
        for r in csv.DictReader(open(out)):
            k=(int(r['m']),int(r['n']))
            if r['status']=='UNSAT': T.setcert(*k,int(r['E'])-1)
            else: done[k]=r['status']
        fo=open(out,'a')
    else: fo=open(out,'w'); fo.write(','.join(FN)+'\n')
    w=csv.DictWriter(fo,FN)
    def cell(m,n):
        if (m,n) in done or m>int(os.environ.get('AUDIT_MAXM','99')) or '%d:%d'%(m,n) in os.environ.get('AUDIT_SKIP','').split(','): return
        L=0; f=witness(fam,m,n)
        if f:
            M=matrix(g6(open(f).read()),m); L=check_matrix(M,fam)
        elif '%d:%d'%(m,n) in os.environ.get('AUDIT_FORCE','').split(','): L=1   # try hard although no graph is on file
        elif m+n>34: return   # outside the published range: keep the elementary bound
        while True:
            with lock: E=T.U(m,n); snap={(a,b):T.U(a,b) for a in range(m+1) for b in range(n+1) if (a,b)!=(m,n)}
            if E<=L: return
            used=[]
            def U(k,l): used.append((k,l,snap[k,l])); return snap[k,l]
            F,X=encode(fam,m,n,E,U)
            with SEM: r=solve(F,40)   # cells outside the published range get a short try only
            if r['status'].startswith('UNKNOWN') and L: r=cubes(fam,m,n,E,U,to)
            if r['status']=='SAT':
                M=[[int(v in r['model']) for v in row] for row in X]; assert check_matrix(M,fam)==E
            row=dict(fam=fam,m=m,n=n,E=E,**{k:r.get(k,'') for k in FN[4:-1]},bounds_used=' '.join('%d:%d:%d'%u for u in sorted(set(used))))
            with lock:
                w.writerow(row); fo.flush(); print(fam,m,n,E,r['status'],r['solve_s'],r['total_s'],r['proof_bytes'],flush=True)
                if r['status']=='UNSAT': T.setcert(m,n,E-1)
            if r['status']!='UNSAT': return
    # a cell starts once both one-step deletions (m-1,n),(m,n-1) are finished; smallest m+n first
    todo=sorted([(m,s-m) for s in range(4,maxsum+1) for m in range(2,s//2+1)],key=lambda k:(sum(k),-k[0])); fin=set(); cv=threading.Condition()
    def worker():
        while True:
            with cv:
                while True:
                    if not todo: return
                    k=next((k for k in todo if all(min(q)<2 or tuple(sorted(q)) in fin for q in ((k[0]-1,k[1]),(k[0],k[1]-1)))),None)
                    if k: todo.remove(k); break
                    cv.wait()
            try: cell(*k)
            except Exception as e: print('ERROR',k,repr(e),flush=True)
            with cv: fin.add(k); cv.notify_all()
    ts=[threading.Thread(target=worker) for _ in range(W)]
    for t in ts: t.start()
    for t in ts: t.join()
    for s in range(4,maxsum+1): print(s,[(m,s-m,T.U(m,s-m)) for m in range(2,s//2+1)])
if __name__=='__main__': main()
