#!/usr/bin/env python3
"""Referee 2: free.py on selected mutants (temporary copies in WORK).  usage: freemut.py WORK N names.."""
import sys,os,subprocess,shutil
from mutants import M,A,FILES,H
W=sys.argv[1]
for name,fs,old,new,eff in M:
    if name.split("_")[0] not in sys.argv[3:]: continue
    d=os.path.join(W,"fm_"+name); os.makedirs(d,exist_ok=True); fs=fs.split("+")
    for f in FILES:
        s=open(os.path.join(A,f+".py")).read().replace('os.path.dirname(os.path.abspath(__file__))','"%s"'%os.path.abspath(A))
        if f in fs and old: i=fs.index(f); s=s.replace(old.split("|")[i],new.split("|")[i])
        open(os.path.join(d,f+".py"),"w").write(s)
    r=subprocess.run([sys.executable,"-B",os.path.join(H,"free.py"),d,W,sys.argv[2],"certs"],capture_output=True,text=True); L=r.stdout.splitlines()
    print(name,"[%s]"%eff,L[-1] if L else r.stderr[-200:],"| wrongly UNSAT, e.g.",[x for x in L if "False" in x][:2],flush=True); shutil.rmtree(d)
