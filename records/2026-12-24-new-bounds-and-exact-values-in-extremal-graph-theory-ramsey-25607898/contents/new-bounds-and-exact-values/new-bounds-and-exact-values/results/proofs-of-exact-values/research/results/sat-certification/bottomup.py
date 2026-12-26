# Bottom-up unconditional table: for fam in {46 (girth>=8), 4 (C4-free)}, every m<=n with m+n<=NMAX.
# V[fam][(m,n)] = exact value, certified by a SAT witness at V and a cake_lpr-checked UNSAT proof at V+1,
# with degree pruning that uses only values already in V.
import subprocess,os,sys,json,hashlib,time
from multiprocessing import Pool
NMAX=int(sys.argv[1]); TL=sys.argv[2]
def sha(p):
    h=hashlib.sha256(); f=open(p,'rb')
    for b in iter(lambda:f.read(1<<20),b''): h.update(b)
    return h.hexdigest()
V={'46':{},'4':{}}
if os.path.exists('V.json'): V=json.load(open('V.json')); V={f:{tuple(map(int,k.split(','))):v for k,v in d.items()} for f,d in V.items()}
import csv
KNOWN={'46':{},'4':{}}
R=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','..','..')  # the results/ folder of this archive (was a path on the machine where this ran)
for f,p in (('46',f'{R}/bipartite-girth8-rect/exact_table.csv'),('4',f'{R}/zarankiewicz-rect/exact_table.csv')):
    for r in csv.DictReader(open(p)): KNOWN[f][(int(r['m']),int(r['n']))]=(int(r['ex']),r['cert'])
def get(f,a,b):
    if min(a,b)==0: return 0
    return V[f].get((min(a,b),max(a,b)))
def solve(f,m,n,E,rd,cd,proof):
    tag=f'{f}_{m}_{n}_{E}'; cnf=f'w/{tag}.cnf'
    subprocess.run(['python3','encode.py',str(m),str(n),str(E),f,cnf,str(rd),str(cd)],capture_output=True)
    args=['timeout',TL,'../satbin/cadical','-q']+(['--lrat=true',cnf,f'w/{tag}.lrat'] if proof else [cnf])
    t0=time.time(); o=subprocess.run(args,capture_output=True,text=True).stdout
    st=o.split('\n')[0].split()[-1] if o.strip() else 'TIMEOUT'
    return st,cnf,f'w/{tag}.lrat',time.time()-t0
def cell(a):
    f,m,n,lo,nb=a   # nb: (V(m-1,n), V(m,n-1)) or None
    e=lo; log=[]
    while True:
        E=e+1
        rd=E-nb[0] if nb[0] is not None else 0; cd=E-nb[1] if nb[1] is not None else 0
        st,cnf,prf,t=solve(f,m,n,E,max(rd,0),max(cd,0),True)
        if st=='SATISFIABLE':
            e=E; os.path.exists(prf) and os.remove(prf); os.remove(cnf); continue
        if st=='UNSATISFIABLE':
            c=subprocess.run(['../satbin/cake_lpr',cnf,prf],capture_output=True,text=True).stdout.strip()
            rec=dict(fam=f,m=m,n=n,value=e,witness=('cert '+KNOWN[f][(m,n)][1]) if (m,n) in KNOWN[f] and KNOWN[f][(m,n)][0]==e else 'SAT model / pendant from certified neighbour',unsat_at=E,rowdeg=max(rd,0),coldeg=max(cd,0),dep_rows=nb[0],dep_cols=nb[1],solve_s=round(t),check=c,cnf_sha=sha(cnf),proof_bytes=os.path.getsize(prf),proof_sha=sha(prf))
            os.remove(prf); os.remove(cnf)
            return rec
        return dict(fam=f,m=m,n=n,value=None,lower=e,status=st,solve_s=round(t))
os.makedirs('w',exist_ok=True)
out=open('bottomup.jsonl','a')
for N in range(2,NMAX+1):
    jobs=[]
    for f in ('46','4'):
        for m in range(1,N//2+1):
            n=N-m
            if (m,n) in V[f]: continue
            a=get(f,m-1,n); b=get(f,m,n-1)
            lo=max([x+1 for x in (a,b) if x is not None]+[0]+[KNOWN[f][(m,n)][0] if (m,n) in KNOWN[f] else 0])
            jobs.append((f,m,n,lo,(a,b)))
    with Pool(4) as P:
        for r in P.imap_unordered(cell,jobs):
            out.write(json.dumps(r)+'\n'); out.flush()
            if r.get('value') is not None and 'VERIFIED' in r['check']: V[r['fam']][(r['m'],r['n'])]=r['value']
    json.dump({f:{f'{a},{b}':v for (a,b),v in d.items()} for f,d in V.items()},open('V.json','w'))
    print(N,{f:len(d) for f,d in V.items()},flush=True)
