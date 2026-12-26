import csv,subprocess,os,hashlib,time,sys
from multiprocessing import Pool
R=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','..','..')  # the results/ folder of this archive (was a path on the machine where this ran)
TL=sys.argv[1] if len(sys.argv)>1 else '1800'
jobs=[]
for fam,path in (('46',f'{R}/bipartite-girth8-rect/exact_table.csv'),('4',f'{R}/zarankiewicz-rect/exact_table.csv')):
    for r in csv.DictReader(open(path)):
        if r['new'].startswith('yes'): jobs.append((int(r['m'])+int(r['n']),fam,int(r['m']),int(r['n']),int(r['ex'])))
jobs.sort()
def sha(p):
    h=hashlib.sha256()
    with open(p,'rb') as f:
        for b in iter(lambda:f.read(1<<20),b''): h.update(b)
    return h.hexdigest()
def job(a):
    N,fam,m,n,e=a; tag=f'{fam}_{m}_{n}_{e+1}'; cnf=f'w/{tag}.cnf'; prf=f'w/{tag}.lrat'
    subprocess.run(['python3','encode.py',str(m),str(n),str(e+1),fam,cnf],capture_output=True)
    t0=time.time()
    o=subprocess.run(['timeout',TL,'../satbin/cadical','-q','--lrat=true','--binary=true',cnf,prf],capture_output=True,text=True).stdout
    ts=time.time()-t0; st=o.split('\n')[0].split()[-1] if o.strip() else 'TIMEOUT'
    chk=''; 
    if st=='UNSATISFIABLE':
        t1=time.time(); c=subprocess.run(['../satbin/cake_lpr',cnf,prf],capture_output=True,text=True).stdout.strip(); chk=f'{c} ({time.time()-t1:.0f}s)'
    res=(fam,m,n,e,st,f'{ts:.0f}s',chk,sha(cnf),os.path.getsize(prf) if os.path.exists(prf) else 0, sha(prf) if os.path.exists(prf) else '')
    if os.path.exists(prf): os.remove(prf)
    return res
os.makedirs('w',exist_ok=True)
with Pool(4) as P:
    for r in P.imap(job,jobs):
        print('\t'.join(map(str,r)),flush=True)
