import sys,time,subprocess,os,enc4
from concurrent.futures import ThreadPoolExecutor
R=[int(a.split('x')[0]) for a in sys.argv[1].split(',') for _ in range(int(a.split('x')[1]))]; y=int(sys.argv[2]); to=int(sys.argv[3]); J=int(sys.argv[4])
S='/tmp/claude-0/s/346483691501/scratchpad'
def go(t):
    f='%s/e4_%d_%s.cnf'%(S,os.getpid(),'_'.join('%d%d'%x for x in t)); b=enc4.build(R,y,t); enc4.write(f,*b); s=time.time()
    rc=subprocess.run(['/home/user/decomposition.ai/research/f42-work/bin/cadical','-q','--unsat','-t',str(to),f],capture_output=True,text=True); q=rc; rc=rc.returncode; os.remove(f)
    if rc==10: import decode; print('  MODEL',decode.report(len(R),{int(x) for l in q.stdout.splitlines() if l[0]=='v' for x in l[1:].split()}),flush=True)
    print(t,{0:'TO',10:'SAT',20:'UNSAT'}.get(rc,rc),round(time.time()-s,1),'clauses',len(b[1]),flush=True)
T=enc4.roots(R,y); print(len(T),"types, min score",enc4.smin(R,y),"of",len(enc4.types(R,y)),flush=True)
with ThreadPoolExecutor(J) as ex: list(ex.map(go,T))
