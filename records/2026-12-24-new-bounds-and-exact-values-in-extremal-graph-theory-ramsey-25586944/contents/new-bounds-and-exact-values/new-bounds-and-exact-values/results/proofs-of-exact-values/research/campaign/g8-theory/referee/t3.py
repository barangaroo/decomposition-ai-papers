"""B3: large cells: witnesses (graph6) relabelled, and plateau-walk neighbours with K edges, U = ledger bounds (own recomputation).
args: seconds seed lo hi part parts"""
import glob, re, time, json, signal
import networkx as nx
from rlib import *
import replay
def g6(f):
    G=nx.from_graph6_bytes(open(f).read().strip().encode()); m,n,e=map(int,re.search(r'_m(\d+)_n(\d+)_e(\d+)',f).groups())
    opts=[nx.bipartite.sets(G.subgraph(c)) for c in nx.connected_components(G)]
    for ch in itertools.product((0,1),repeat=len(opts)):
        A=set().union(*(o[c] for o,c in zip(opts,ch)))
        if len(A)==m: break
    else: raise ValueError(f)
    B=sorted(set(G)-A); A=sorted(A); ix={v:j for j,v in enumerate(B)}
    rows=[sum(1<<ix[u] for u in G[v]) for v in A]; assert len(B)==n and edges(rows)==e and girth8(rows,n); return rows,n,e
class Late(Exception): pass
def al(*a): raise Late
if __name__=='__main__':
    sec,seed,lo,hi,part,parts=float(sys.argv[1]),*map(int,sys.argv[2:7]); rng=random.Random(seed); P,E=load(); t0=time.time()
    L=[json.loads(l) for l in open(os.environ['LED'])]; U=replay.myU([(r['m'],r['n'],r['ub']) for r in L])
    C1=Checker(P,E,True); C0=Checker(P,E,False); fails=[]; ng=late=skip=0; per={}; signal.signal(signal.SIGALRM,al)
    F=[f for f in glob.glob(SRC+'/../../results/bipartite-girth8-rect/certs/*.g6') if lo<=sum(map(int,re.search(r'_m(\d+)_n(\d+)',f).groups()))<=hi]
    F=sorted(F)[part::parts]
    for f in F:
        rows,n,K=g6(f); m=len(rows)
        if time.time()-t0>sec: print('time limit, remaining from',os.path.basename(f)); break
        assert K<=U(m,n),('WITNESS BEATS BOUND',f)
        if K<=max(U(m-1,n),U(m,n-1)): skip+=1; continue
        G=[shuffle(rows,n,rng)]; seen={inv(rows,n)}; t1=time.time()
        try:
            signal.alarm(6)
            for h in walk(rows,n,rng,120,K,4):
                i=inv(h,n)
                if i not in seen: seen.add(i); G.append(shuffle(h,n,rng))
                if len(G)>=4: break
        except Late: pass
        finally: signal.alarm(0)
        for g in G:
            for side in 'rc':
                for mode in 'dw':
                    signal.alarm(12)
                    try:
                        x=[]
                        for C in ((C1,C0) if g is G[0] and mode=='d' else (C1,)): x+=C.check(g,n,U,'true',1,rng,side,mode)
                        signal.alarm(0)
                        fails+=x; [print('FAIL',f,y,flush=True) for y in x]
                    except Late: late+=1
                    finally: signal.alarm(0)
            ng+=1
        C1.c2.clear(); C0.c2.clear()
        print(os.path.basename(f),'graphs',len(G),'%.0fs'%(time.time()-t0),flush=True)
    print('large: graphs',ng,'cells skipped (K<=U of a neighbour)',skip,'timeouts',late,'checks',C1.n+C0.n,'CNF',C1.cnf+C0.cnf,{k:C1.stat.get(k,0)+C0.stat.get(k,0) for k in C1.stat},'row splits checked',C1.sp,'split CNFs',C1.sps,'FAILURES',len(fails))
