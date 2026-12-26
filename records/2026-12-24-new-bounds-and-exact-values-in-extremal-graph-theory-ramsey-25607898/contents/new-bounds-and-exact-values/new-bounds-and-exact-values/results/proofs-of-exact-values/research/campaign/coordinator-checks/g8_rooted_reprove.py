# usage, in the folder with the certificates: SCR=<scratch> G8BOUNDS=$PWD/minimal_M_N.csv python3 ../coordinator-checks/g8_rooted_reprove.py M N E   (START=k skips the first k steps)
# re-prove every SAT step of the ledger with the six proved inputs only; compare CNF and proof hashes. Type list membership is checked too.
import csv,json,os,sys,tempfile,time
sys.path.insert(0,os.getcwd())
import bounds; from run_rooted import run,fmt; from rooted import types
from multiprocessing import Pool
m,n,e=map(int,sys.argv[1:4]); t='%d_%d_%d'%(m,n,e); print('inputs',bounds.core(m,n),flush=True)
F={}
for l in open('farkas_%s.jsonl'%t):
    d=json.loads(l); assert F.get(d['pair'],(d['R'],d['C']))==(d['R'],d['C']); F[d['pair']]=(d['R'],d['C'])
rq=bounds.table(m,n,e); rt=[list(x) for x in zip(*rq)]; J=[]; E=[]; seen=set(); cache={}
for r in csv.DictReader(open('ad_%s.csv'%t)):
    if r['verdict']!='s VERIFIED UNSAT': continue
    k=(int(r['pair']),r['side'],int(r['D']),r['type'],r['opt'] or '')
    if k in seen: continue
    seen.add(k); R,C=F[k[0]]; q=rq
    if k[1]=='col': R,C,q=C,R,rt
    kk=k[:3]
    if kk not in cache: cache[kk]={fmt(x):x for x in types(list(R),list(C),k[2],len(R),len(C),q)}
    if k[3] not in cache[kk]: print('type not in list under the 6 inputs',k); continue
    J.append((k[0],k[1],k[2],list(R),list(C),cache[kk][k[3]],q)); E.append((r['cnf_sha'],r['proof_sha'],k[4]))
print('steps',len(J),flush=True); a=b=c=0; T0=time.time(); S0=int(os.environ.get('START','0'))
def run1(a):
    d=tempfile.mkdtemp(dir=a[1])          # own directory per step: the same type under two solver options would share pipe names
    try: return run((a[0],d)+a[2:])
    finally: import shutil; shutil.rmtree(d,ignore_errors=True)
with tempfile.TemporaryDirectory(dir=os.environ['SCR']) as tmp,Pool(2) as p:
    for i,(o,x) in enumerate(zip(p.imap(run1,[(j,tmp,1500,x[2]) for j,x in zip(J,E)][S0:]),E[S0:])):
        a+=o[7]=='s VERIFIED UNSAT'; b+=o[4]==x[0]; c+=o[5]==x[1]
        if o[7]!='s VERIFIED UNSAT' or o[4]!=x[0]: print('BAD',o[:4],o[7],o[4]==x[0],flush=True)
        if i%50==49: print(i+1,a,b,c,round(time.time()-T0),flush=True)
print('DONE steps',len(J),'verified',a,'cnf equal',b,'proof equal',c,round(time.time()-T0),'s')
