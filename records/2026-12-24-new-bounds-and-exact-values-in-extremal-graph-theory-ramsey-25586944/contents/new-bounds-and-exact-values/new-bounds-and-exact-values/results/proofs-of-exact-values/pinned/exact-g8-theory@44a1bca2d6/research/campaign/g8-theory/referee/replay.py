"""Replay ledger: independent U recomputation, ordering, K, a/b, profile list equality, CNF hashes (own DIMACS writer)."""
import sys, json, hashlib, time
import os; sys.path.insert(0,os.environ.get('REFSRC','..')); sys.dont_write_bytecode=True
import prof, penc, climb
from functools import lru_cache
def myU(led):
    d={}
    for m,n,u in led: d[min(m,n),max(m,n)]=min(u,d.get((min(m,n),max(m,n)),10**9))
    @lru_cache(None)
    def U(m,n):
        if m>n: m,n=n,m
        if m<=0: return 0
        c=[m*n, n+m*m//4, m+n*n//4, d.get((m,n),10**9)]
        # largest b with b - floor(b/m) <= U(m-1,n), and same for columns
        b=min(c)
        while b>0 and (b-b//m>U(m-1,n) or b-b//n>U(m,n-1)): b-=1
        return b
    return U
if __name__=='__main__':
    L=[json.loads(l) for l in open(sys.argv[1])]; lim=int(sys.argv[2]); lo=int(sys.argv[3]); hi=int(sys.argv[4]); t0=time.time(); nh=bad=0
    for i,r in enumerate(L):
        if not lo<=i<hi: continue
        led=[(x['m'],x['n'],x['ub']) for x in L[:i]]; U=myU(led); B=climb.Bounds(led); m,n,K=r['m'],r['n'],r['ub']+1
        for p in range(0,m+1):
            for q in range(0,n+1): assert U(p,q)==B(p,q)
        assert K==U(m,n), (i,K,U(m,n))
        a,b=K-U(m-1,n),K-U(m,n-1); assert a>=1 and b>=1
        z=(m,n,K,a,b) if r['side']=='r' else (n,m,K,b,a); assert (r['amin'],r['bmin'])==z[3:]
        w,P=prof.profiles(*z,U,r['mode']); led_p=[tuple(map(tuple,x['profile'])) for x in r['profiles']]
        sel=[tuple(x['rows']) if x.get('rows') is not None else None for x in r['profiles']]
        assert len(set(P))==len(P)
        note='' if set(P)==set(led_p) else ' LISTS DIFFER: ledger has %d, now %d, uncovered now: %d'%(len(set(led_p)),len(P),len(set(P)-set(led_p)))
        for p in P:
            q=[s for s,y in zip(sel,led_p) if y==p]
            assert q==[None] or not q or sorted(q)==sorted(prof.row_splits(*z,U,r['mode'],p)),(i,'splits',p)
        assert all(x['verdict']=='s VERIFIED UNSAT' and x['status']=='UNSAT' for x in r['profiles'])
        h=0
        for x,p,rw in list(zip(r['profiles'],led_p,sel))[:lim]:
            top,cl=penc.build(*z,p,U,r['mode'],*(() if rw is None else (rw,)))
            assert all(abs(l)<=top and l!=0 for c in cl for l in c)
            s='p cnf %d %d\n'%(top,len(cl))+''.join(' '.join(map(str,c))+' 0\n' for c in cl)
            nh+=1
            if hashlib.sha256(s.encode()).hexdigest()!=x['cnf_sha']: bad+=1; h+=1
        print(i,(m,n),K,r['side']+r['mode'],len(P),'hash mismatches',h,note,'%.0fs'%(time.time()-t0),flush=True)
    print('hashes compared',nh,'mismatch',bad)
