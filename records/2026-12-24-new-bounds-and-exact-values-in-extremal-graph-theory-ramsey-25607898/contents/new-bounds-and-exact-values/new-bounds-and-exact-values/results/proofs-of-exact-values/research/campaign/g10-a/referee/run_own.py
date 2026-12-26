#!/usr/bin/env python3
"""run_own.py CELLm CELLn COUNT(or all) SEED TIMEOUT SYM OUT : decide cubes from recount.py with refenc.py."""
import sys,random,subprocess,os,time
from concurrent.futures import ThreadPoolExecutor
import recount,refenc
m,n=int(sys.argv[1]),int(sys.argv[2]); cnt=sys.argv[3]; seed=int(sys.argv[4]); tl=sys.argv[5]; ball="b" in sys.argv[6]; sym=int(sys.argv[6].strip("b")); out=sys.argv[7]
only=sys.argv[8] if len(sys.argv)>8 else None; J=int(os.environ.get("J","2"))
W="/tmp/claude-0/s/351210180451/scratchpad/ref/"; CAD="/home/user/decomposition.ai/research/f42-work/bin/cadical"
E,ex=((54,{}),(57,{(18,23):53}))[m==19]
res,_=recount.analyse(m,n,E,ex); cubes=[(p,tuple(sorted(d,reverse=True))) for p,(T,D) in res.items() for d in D]; cubes.sort()
idx=list(range(len(cubes)))
if cnt!="all": random.Random(seed).shuffle(idx); idx=idx[:int(cnt)]
if only:   # skip cubes already decided in the listed result files
    dn={int(l.split()[0]) for f in only.split(",") for l in open(f) if l.split()[1]=="20"}; idx=[i for i in idx if i not in dn]
def go(i):
    p,d=cubes[i]; rows=[t for t,k in d for _ in range(k)]
    F,x,g=refenc.encode(m,p,rows,sym,ball=ball); f=W+"own_%d_%d_%s_%d.cnf"%(m,i,sys.argv[6],os.getpid()); refenc.write(F,f); t=time.time()
    rc=subprocess.run([CAD,"-q","-n","--unsat","-t",tl,f],stdout=subprocess.DEVNULL).returncode; os.remove(f)
    with open(out,"a") as o: o.write("%d %d %.1f sym%s %s %s\n"%(i,rc,time.time()-t,sys.argv[6],"/".join(map(str,p)),";".join(".".join(map(str,t))+"x%d"%k for t,k in d)))
with ThreadPoolExecutor(J) as X: list(X.map(go,idx))
