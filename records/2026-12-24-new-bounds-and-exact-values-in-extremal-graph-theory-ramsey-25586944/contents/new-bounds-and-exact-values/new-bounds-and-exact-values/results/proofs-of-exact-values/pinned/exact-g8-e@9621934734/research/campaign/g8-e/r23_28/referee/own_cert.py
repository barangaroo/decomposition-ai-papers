#!/usr/bin/env python3
"""own.py cases with LRAT + cake_lpr; and positive controls: own.py encoder with the degree-3 budget enlarged.  usage: WORK=.. own_cert.py"""
import os,subprocess,own,time
B=os.path.dirname(os.path.abspath(__file__))+'/../../../../f42-work/bin/'; W=os.environ['WORK']; n=0
for i,c in enumerate(own.cases()):
    f=W+'/oc'; own.write(f+'.cnf',*own.build(c))
    r=subprocess.run([B+'cadical','-q','--unsat','--lrat','--binary=false','-t','200',f+'.cnf',f+'.lrat'],capture_output=True).returncode
    o=subprocess.run([B+'cake_lpr','--CML_HEAP_SIZE=1500',f+'.cnf',f+'.lrat'],capture_output=True,text=True).stdout
    ok='s VERIFIED UNSAT' in o.splitlines(); n+=ok; print(i,r,ok,flush=True)
print(n,'of',i+1,'verified'); os.remove(f+'.cnf'); os.remove(f+'.lrat')
