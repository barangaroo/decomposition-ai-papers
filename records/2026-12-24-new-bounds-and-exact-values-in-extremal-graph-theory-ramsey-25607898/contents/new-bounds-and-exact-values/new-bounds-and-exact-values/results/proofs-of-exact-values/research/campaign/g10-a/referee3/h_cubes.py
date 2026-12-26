"""Extra: five exact-type cubes of (23,32) with referee 2's own encoder (independent of henc.py and pysat); solver verdicts only."""
import sys,subprocess,time; from sv import *; sys.path.insert(0,'/home/user/decomposition.ai/research/campaign/g10-a/referee2'); import ownenc
for s in ["1.2x18;5.0x2;4.0x3","1.2x17;3.1x2;5.0x1;4.0x3","1.2x17;3.1x1;5.0x2;2.1x1;4.0x2","1.2x16;3.1x2;5.0x2;2.1x2;4.0x1"]:
    rows=[tuple(map(int,x.split('x')[0].split('.'))) for x in s.split(';') for _ in range(int(x.split('x')[1]))]; f,_,_=ownenc.build(23,32,(3,)*12,rows=rows); open(W+'h.cnf','w').write(f.text()); t=time.time()
    print(s,{10:'SAT',20:'UNSAT'}.get(subprocess.run([BIN+'cadical','-q','-n','-t','300',W+'h.cnf'],capture_output=True).returncode,'timeout'),'%.1f'%(time.time()-t),flush=True)
print('DONE')
