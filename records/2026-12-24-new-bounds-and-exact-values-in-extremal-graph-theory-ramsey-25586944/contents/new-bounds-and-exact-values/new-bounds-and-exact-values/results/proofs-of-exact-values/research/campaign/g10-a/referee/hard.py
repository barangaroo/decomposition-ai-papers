#!/usr/bin/env python3
"""second worker for the hardest cubes: same encoder (sym 3 + ball), rows listed in the type order of the thread's csv (any order is allowed)"""
import sys,subprocess,time,recount,refenc
W="/tmp/claude-0/s/351210180451/scratchpad/ref/"
res,_=recount.analyse(19,24,57,{(18,23):53}); cubes=sorted((p,tuple(sorted(d,reverse=True))) for p,(T,D) in res.items() for d in D); csvd,_,_=recount.readcubes(19,24)
for i in map(int,sys.argv[1:]):
    p,d=cubes[i]; s=csvd[p,frozenset(d)]["dist"]; dd=[(tuple(map(int,q.split("x")[0].split("."))),int(q.split("x")[1])) for q in s.split(";")]
    F,x,g=refenc.encode(19,p,[t for t,k in dd for _ in range(k)],3,ball=True); f=W+"own_h_%d.cnf"%i; refenc.write(F,f); t=time.time()
    rc=subprocess.run(["/home/user/decomposition.ai/research/f42-work/bin/cadical","-q","-n","--unsat","-t","1500",f],stdout=subprocess.DEVNULL).returncode
    open("own_19_24_sym3ball.txt","a").write("%d %d %.1f sym3b(csv-order) %s %s\n"%(i,rc,time.time()-t,"/".join(map(str,p)),s))
