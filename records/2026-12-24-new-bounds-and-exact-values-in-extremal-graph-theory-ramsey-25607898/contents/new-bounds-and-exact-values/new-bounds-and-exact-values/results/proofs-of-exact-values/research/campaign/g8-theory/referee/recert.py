"""Rebuild with the frozen current code every CNF of the ledger lines whose hashes do not reproduce, and refute it again
(CaDiCaL + cake_lpr through climb.certify; own U).  args: ledger lo hi seconds"""
import sys, json, os, time
sys.path.insert(0,os.environ['REFSRC']); sys.dont_write_bytecode=True
import prof, penc, climb, replay
climb.CAD,climb.CAKE=[os.path.abspath('../../../f42-work/bin/'+x) for x in ('cadical','cake_lpr')]
os.environ.setdefault('TMP2','/tmp/claude-0/s/367171328974/scratchpad/ref')
L=[json.loads(l) for l in open(sys.argv[1])]; n=0; t0=time.time(); tot=0
for i in range(int(sys.argv[2]),int(sys.argv[3])):
    r=L[i]; U=replay.myU([(x['m'],x['n'],x['ub']) for x in L[:i]]); m,n_,K=r['m'],r['n'],r['ub']+1; a,b=K-U(m-1,n_),K-U(m,n_-1)
    z=(m,n_,K,a,b) if r['side']=='r' else (n_,m,K,b,a); w,P=prof.profiles(*z,U,r['mode']); bad=[]
    for p in P:
        x=climb.certify(*penc.build(*z,p,U,r['mode']),80); tot+=1
        if x.get('verdict')!='s VERIFIED UNSAT': bad.append((p,x['status'],x.get('verdict')))
    if P: print(i,(m,n_),K,r['side']+r['mode'],len(P),'BAD' if bad else 'all VERIFIED UNSAT',bad,'%.0fs'%(time.time()-t0),flush=True)
print('CNFs',tot)
