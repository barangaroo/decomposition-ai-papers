#!/usr/bin/env python3
"""Referee controls. (a) ref_solve vs plain backtracking on small profiles (referee's own brute force,
no layers, no counting lemma).  (b) planted: random girth>=10 graphs, relabelled by ref_solve's rule,
must satisfy ref_solve's CNF of their own (w,t) case; Lemma 2 equality is checked numerically on each.
(c) the same planted graphs, plus disconnected ones with isolated rows, relabelled by the README's
Lemma 4, against encode_col.build (the encoder under review), if --theirs is given."""
import itertools, random, sys, os
import ref_solve as R
from pysat.solvers import Solver

def brute(m,sizes):
    """is there a girth>=10 graph on m rows with these column sizes? columns in size order, lex in ties"""
    sizes=sorted(sizes,reverse=True)
    subs={s:list(itertools.combinations(range(m),s)) for s in set(sizes)}
    def ok(cols,c):
        for a in c:                                    # rows within 3 column-steps of a must avoid c
            S={a}
            for _ in range(3): S|={y for d in cols if S&set(d) for y in d}
            if S&(set(c)-{a}): return False
        return True
    def rec(i,cols,start):
        if i==len(sizes): return True
        L=subs[sizes[i]]
        if i==0: return rec(1,[L[0]],1 if len(sizes)>1 and sizes[1]==sizes[0] else 0)
        for k in range(start,len(L)):
            if ok(cols,L[k]) and rec(i+1,cols+[L[k]],k+1 if i+1<len(sizes) and sizes[i+1]==sizes[i] else 0): return True
        return False
    return rec(0,[],0)

def rand_graph(rng,m,big,want3,pool):
    cols=[tuple(sorted(rng.sample(pool,big)))] if big else []
    def add(c):
        for a in c:
            S={a}
            for _ in range(3): S|={y for d in cols if S&set(d) for y in d}
            if S&(set(c)-{a}): return
        cols.append(c)
    T=list(itertools.combinations(pool,3)); rng.shuffle(T)
    for c in T:
        if sum(len(d)==3 for d in cols)>=want3: break
        add(c)
    P=list(itertools.combinations(pool,2)); rng.shuffle(P)
    lim=rng.choice((0,3,8,99,99,99))
    for c in P[:lim if lim<99 else None]: add(c)
    return cols

def dist2(m,cols): 
    N=[set() for _ in range(m)]
    for c in cols:
        for a in c: N[a]|=set(c)-{a}
    return N

def lemma2(m,cols):
    N=dist2(m,cols); W=sum(map(len,N)); Q=sum(len(c)*(len(c)-1)**2 for c in cols)
    assert W==sum(len(c)*(len(c)-1) for c in cols)
    far=sum(1 for a in range(m) for b in range(m) if a!=b and b not in N[a] and not N[a]&N[b])
    for q in range(0,8):
        assert sum((len(x)-q)*(len(x)-q-1) for x in N)+far==m*m-m-W+Q-(2*q+1)*W+q*(q+1)*m

def mine(rng,m,cols,big):
    s=big or 3; t3=sum(len(c)==3 for c in cols); t2=sum(len(c)==2 for c in cols)
    N=dist2(m,cols); root=rng.choice([c for c in cols if len(c)==s])
    t=lambda r:sum(1 for c in cols if len(c)==3 and r in c and c!=root)
    rt=sorted(root,key=lambda r:(-len(N[r]),-t(r))); order=list(rt); bl=[]
    for r in rt:
        pr=[v for c in cols if len(c)==3 and r in c and c!=root for v in c if v!=r]
        b=pr+[v for v in N[r] if v not in root and v not in pr]; bl.append(b); order+=b
    rest=[v for v in range(m) if v not in order]
    rest.sort(key=lambda v:next((i for i,b in enumerate(bl[0]) if v in N[b]),99)); order+=rest
    pos={v:i for i,v in enumerate(order)}; assert len(pos)==m
    ws=tuple(len(N[r]) for r in rt); ts=tuple(map(t,rt))
    assert (ws,ts) in set(R.cases(m,t2,t3,big)),(ws,ts)
    f,e,x=R.build(m,t2,t3,big,ws,ts); E2={tuple(sorted(pos[v] for v in c)) for c in cols if len(c)==2}
    with Solver("cadical153",bootstrap_with=[list(c) for c in f.c]) as S:
        # fix e fully and p fully; free column rows follow, their order is the solver's (lex)
        assert S.solve(assumptions=[l if p in E2 else -l for p,l in e.items()]),("mine rejects",m,cols)
        M=set(S.get_model()); got=sorted(tuple(i for i in range(m) if X[i] in M) for X in x)
        # planted size-3 columns must also be accepted explicitly
        want=sorted([tuple(sorted(pos[v] for v in c)) for c in cols if len(c)==3])   # ascending tuples = decreasing incidence vectors
        fx=[tuple(i for i in range(m) if [-X[i]] not in [list(c) for c in f.c if len(c)==1] and [X[i]] in [list(c) for c in f.c if len(c)==1]) for X in x]
        freeX=[X for X,k in zip(x,fx) if not k]; freeC=[c for c in want if c not in fx]
        assert len(freeX)==len(freeC)
        ass=[l if p in E2 else -l for p,l in e.items()]
        for X,c in zip(freeX,freeC): ass+=[X[i] if i in c else -X[i] for i in range(m)]
        assert S.solve(assumptions=ass),("mine rejects planted cols",m,cols)

def theirs(rng,m,cols,big):
    sys.path.insert(0,"/home/user/decomposition.ai/research/campaign/g10-c"); sys.dont_write_bytecode=True
    import encode_col as ec
    N=dist2(m,cols); n=len(cols); E=sum(map(len,cols)); L=next((c for c in cols if len(c)==big),()) if big else ()
    cand=list(L or range(m)); w0=max(len(N[a]) for a in cand); r0=rng.choice([a for a in cand if len(N[a])==w0])
    pr=[c for c in cols if len(c)==3 and r0 in c]; rng.shuffle(pr); t0=len(pr)
    nb=[a for a in L if a!=r0]; nb+=[v for c in pr for v in c if v!=r0]; nb+=[v for v in N[r0] if v not in nb]
    rest=[v for v in range(m) if v!=r0 and v not in nb]; rng.shuffle(rest)
    rest.sort(key=lambda v:next((i for i,b in enumerate(nb) if v in N[b]),99))
    o=[r0]+nb+rest; assert (w0,t0) in ec.cases(m,n,E,big),("case missing",w0,t0)
    enc,g=ec.build(m,n,E,big,w0,t0)
    with Solver("cadical153",bootstrap_with=enc.clauses) as S:
        A=[g[i,j] if o[j] in N[o[i]] else -g[i,j] for i in range(m) for j in range(i+1,m)]
        assert S.solve(assumptions=A),("THEIRS rejects",m,cols)
        # corrupting the graph must be rejected: drop one edge
        k=rng.randrange(len(A)); A[k]=-A[k]; assert not S.solve(assumptions=A)

if __name__=="__main__":
    mode=sys.argv[1]
    if mode=="brute":
        cnt={}
        for m in range(4,int(sys.argv[2])+1):
            for big in (0,4,5):
                if big>m: continue
                for t3 in range(0 if big else 1,4):
                    fail=0
                    for t2 in range(0,12):
                        b=brute(m,[2]*t2+[3]*t3+([big] if big else []))
                        r=R.solve(m,t2,t3,big,log=lambda *z:None,workers=1).get("SAT",0)>0
                        assert b==r,(m,t2,t3,big,b,r); cnt[b]=cnt.get(b,0)+1; fail+=not b
                        if fail>=2: break
            print("m<=%d"%m,"agree",cnt,flush=True)
    else:
        seed,N=int(sys.argv[2]),int(sys.argv[3]); rng=random.Random(seed); c=dict(tot=0,mine=0,theirs=0,iso=0,big=0)
        for _ in range(N):
            m=rng.randint(6,20); big=rng.choice((0,0,4,5,6)); pool=list(range(m)); rng.shuffle(pool)
            pool=pool[:max(big+1,m-rng.choice((0,0,0,1,3)))]
            if big>len(pool): continue
            cols=rand_graph(rng,m,big,rng.randint(0,6),pool)
            if not cols: continue
            assert R.girth_ok(m,cols); lemma2(m,cols); c["tot"]+=1; N_=dist2(m,cols); c["iso"]+=any(not x for x in N_); c["big"]+=big>0
            if big or any(len(k)==3 for k in cols): mine(rng,m,cols,big); c["mine"]+=1
            theirs(rng,m,cols,big); c["theirs"]+=1
        print("planted seed",seed,c)
