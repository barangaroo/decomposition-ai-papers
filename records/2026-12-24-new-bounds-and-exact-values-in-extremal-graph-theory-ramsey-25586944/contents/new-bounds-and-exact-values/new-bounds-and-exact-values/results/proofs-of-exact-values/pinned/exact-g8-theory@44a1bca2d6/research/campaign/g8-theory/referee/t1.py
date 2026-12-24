"""B1: exhaustive (small) and random graphs against membership + CNF-with-the-graph-assumed.  args: mode seconds seed [symflag]"""
import time, json
from rlib import *
def Us(K,M,N,rng):
    yield 'true',T
    if K>star()(M-1,N) and K>star()(M,N-1): yield 'star',star()
    for p,mx in (rng.choice(((.3,1),(.5,3),(.9,2))),): yield f'noise{p}/{mx}',noisy(K,M,N,rng,p,mx)
if __name__=='__main__':
    kind,sec,seed=sys.argv[1],float(sys.argv[2]),int(sys.argv[3]); rng=random.Random(seed); P,E=load(); t0=time.time()
    C1=Checker(P,E,True); C0=Checker(P,E,False); fails=[]; ng=0; cells={}; feat={'irregular':0,'disconnected':0,'deg1':0}
    def test(rows,N,full=True):
        global ng
        M=len(rows); K=edges(rows); assert girth8(rows,N); ng+=1; cells[M,N,K]=cells.get((M,N,K),0)+1
        co=cols_of(rows,N); dg=[bin(x).count('1') for x in rows]+[bin(x).count('1') for x in co]
        feat['deg1']+=1 in dg; feat['irregular']+=len(set(dg))>2
        R=1; 
        for _ in range(M+N):
            for c in co:
                if c&R: R|=c
        feat['disconnected']+=R!=(1<<M)-1
        for tag,U in Us(K,M,N,rng):
            for C in ((C0,C1) if full else (rng.choice((C0,C1)),)):
                f=C.check(rows,N,U,tag,2,rng)
                for x in f: print('FAIL',x,flush=True)
                fails.extend(f)
    if kind=='exh':
        lo,hi=int(sys.argv[4]),int(sys.argv[5]); done=0
        for s in range(lo,hi+1):
            for m in range(2,s//2+1):
                n=s-m
                for K in range(max(T(m-1,n),T(m,n-1))+1,T(m,n)+1):
                    if time.time()-t0>sec: print('time limit at',(m,n,K)); break
                    L=enum_all(m,n,K)
                    for q,g in enumerate(L):
                        if time.time()-t0>sec: print('PARTIAL',(m,n,K),q,'of',len(L)); break
                        test(g,n)
                    done+=1; print((m,n),K,'graphs',len(L),'%.0fs'%(time.time()-t0),flush=True)
    else:
        lo,hi=int(sys.argv[4]),int(sys.argv[5]); pool={}
        while time.time()-t0<sec:
            s=rng.randint(lo,hi); m=rng.randint(max(2,s//3),s//2); n=s-m; Ks=range(max(T(m-1,n),T(m,n-1))+1,T(m,n)+1)
            if not Ks: continue
            K=rng.choice(Ks)
            if (m,n,K) not in pool:
                pool[m,n,K]=[plain_sat(m,n,K)]
            g=rng.choice(pool[m,n,K]); seen={inv(x,n) for x in pool[m,n,K]}
            for h in walk(g,n,rng,60,K):
                i=inv(h,n)
                if i not in seen: seen.add(i); pool[m,n,K].append(h); test(shuffle(h,n,rng),n,False)
                if len(seen)>400 or time.time()-t0>sec: break
    print(kind,'graphs',ng,'features',feat,'root checks',C0.n+C1.n,'CNF solves',C0.cnf+C1.cnf,'by config',{k:C0.stat.get(k,0)+C1.stat.get(k,0) for k in C1.stat},'cells',len(cells),'row splits checked',C1.sp,'split CNFs',C1.sps,'FAILURES',len(fails))
