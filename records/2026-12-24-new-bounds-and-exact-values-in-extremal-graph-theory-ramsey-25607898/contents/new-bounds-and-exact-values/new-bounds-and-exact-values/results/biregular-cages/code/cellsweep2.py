# cellsweep.py cells.txt outdir workers : frozen-Moore-tree SA + ejection-chain polish over many (r,m,g) cells.
# Per cell: probe n upward across the gap with short runs; on first success descend with longer runs.
import sys, os, subprocess, time, json
from concurrent.futures import ThreadPoolExecutor
FR=[float(x) for x in os.environ.get("FR","0,0.15,0.3,0.5,0.75,0.95").split(",")]; PT=int(os.environ.get("PT","40")); P2=int(os.environ.get("P2","200"))
B=os.path.dirname(os.path.abspath(__file__)); cellsf, out, W = sys.argv[1], sys.argv[2], int(sys.argv[3])
os.makedirs(out, exist_ok=True)
def run(r,m,g,n,seed,secs,psecs,tag):
    k = 1 if (r%2==1 or m%2==0) else 2
    if (r*(n-k)+m*k)%2: return None
    f=f"{out}/r{r}_m{m}_g{g}_n{n}_s{seed}.txt"; sol=f"{out}/SOLVED_r{r}_m{m}_g{g}_n{n}.txt"
    env=dict(os.environ); 
    if k==2: env["STAR"]="1"
    try:
        res=subprocess.run([f"{B}/biregT3",str(g),f"{n}:{r}:{m}:{k}","-",f,str(seed),str(secs),"0.5"],capture_output=True,text=True,env=env,timeout=secs+60).stdout
    except subprocess.TimeoutExpired: res=""
    ok="SOLVED" in res
    if ok: os.replace(f,sol)
    elif os.path.exists(f):
        p=subprocess.run([f"{B}/polish",str(g),f,sol,str(seed),str(psecs)],capture_output=True,text=True,timeout=psecs+60).stdout
        ok="SOLVED" in p
    with open(f"{out}/log.txt","a") as L: L.write(f"{r} {m} {g} n={n} seed={seed} {tag} {'OK' if ok else 'fail'}\n")
    return ok
def cell(c):
    r,m,g,lo,up=c; t0=time.time(); best=None
    par=lambda n: n if (r*(n-(1 if (r%2 or m%2==0) else 2))+m*(1 if (r%2 or m%2==0) else 2))%2==0 else n+1
    gap=up-lo; probes=sorted(set(min(par(lo+int(gap*f)), up-1) for f in FR))
    if os.environ.get('DESC'):
        n=up-1
        while par(n)!=n: n-=1
        probes=[n]
    for n in probes:
        if n>=up: continue
        if run(r,m,g,n,1,PT,20,"probe"): best=n; break
    if best is None:
        for n in probes[-2:]:
            if n<up and run(r,m,g,n,2,P2,60,"probe2"): best=n; break
    if best is not None:
        step=1 if r%2==0 or (m%2==0 and r%2==0) else 1
        n=best-1
        while n>=lo and time.time()-t0<1800:
            if (r*(n-(1 if (r%2 or m%2==0) else 2))+m*(1 if (r%2 or m%2==0) else 2))%2: n-=1; continue
            if run(r,m,g,n,3,150,40,"desc") or run(r,m,g,n,4,150,40,"desc"): best=n; n-=1
            else: break
    with open(f"{out}/summary.txt","a") as L: L.write(f"{r} {m} {g} lo={lo} up={up} best={best} {'IMPROVED' if best is not None and best<up else ''} {'EXACT' if best==lo else ''} t={time.time()-t0:.0f}\n")
    return c,best
cells=[tuple(map(int,l.split()[:5])) for l in open(cellsf) if l.strip()]
with ThreadPoolExecutor(W) as ex:
    for c,b in ex.map(cell,cells): print(c,b,flush=True)
