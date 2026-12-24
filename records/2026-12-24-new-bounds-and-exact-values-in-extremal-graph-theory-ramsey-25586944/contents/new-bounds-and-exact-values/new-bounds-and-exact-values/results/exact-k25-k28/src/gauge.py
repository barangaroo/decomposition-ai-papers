import sys,time,threading
from enc import Enc
from pysat.solvers import Solver
n=int(sys.argv[1]); tl=float(sys.argv[2])
e=Enc(n); e.codeg()
s=Solver(name='cadical195',bootstrap_with=e.cls)
t=time.time(); out=[None]
th=threading.Thread(target=lambda: out.__setitem__(0,s.solve()),daemon=True); th.start(); th.join(tl)
print(n,'vars',e.pool.top,'cls',len(e.cls),'res',out[0],'%.1f'%(time.time()-t),flush=True)
