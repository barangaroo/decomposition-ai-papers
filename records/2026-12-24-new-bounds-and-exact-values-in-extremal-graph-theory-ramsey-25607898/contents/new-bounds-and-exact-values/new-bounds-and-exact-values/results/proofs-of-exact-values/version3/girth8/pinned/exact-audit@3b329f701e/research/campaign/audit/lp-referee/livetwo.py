#!/usr/bin/env python3
"""livetwo.py DIR m n e PAIR JOBS LIMIT [plant SEED COUNT] : second encoding of g8-c's step Q (maxlive.py: "every vertex has a type that is still in the lists"), written from the statement, no code of maxlive.py.
The other way round: for every vertex and every CONCEIVABLE type that is NOT in the lists one clause says "not this type".  All degrees are 3 or 4.
Kind of a neighbour u of v: (deg u, number of degree-3 vertices among the OTHER neighbours of u).  Type of v = multiset of the kinds.  For v and each kind, z(v,u,kind) is forced true when u is a neighbour of that kind;
a totalizer counts the z; if v had the forbidden type t, for each kind c at least t(c) of the z would be true, so the clause OR_c not(count_c >= t(c)) would fail.  Hence a matrix with a vertex of a type outside the lists
is always rejected.  A matrix with all types inside is accepted: give z its true value; the counts of the kinds add up to deg v, so they reach a type t' of the same degree only if t' is the type of v.
Without 'plant': for each step Q of maxlive_m_n_e_PAIR.json (or every row of its .csv) the state is rebuilt from the steps before it, the CNF is maxsat.cnf2 + these clauses, solved with cadical + cake_lpr."""
import os,sys,itertools,json
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE+'/..'); import aenc
EL=[(k,q) for k in (3,4) for q in itertools.combinations_with_replacement((3,4),k-1)]; ALLT=[t for d in (3,4) for t in itertools.combinations_with_replacement(EL,d)]
kind=lambda x:(x[0],x[1].count(3))
def forbid(F,E,dv,du,allowed):
    """E[v][u]: incidence literals; dv[v], du[u]: literal or bool 'degree is 4'; allowed: set of types for the vertices v"""
    neg=lambda g:(not g) if isinstance(g,bool) else -g
    def clause(*l):
        if any(x is True for x in l): return
        F.add(*[x for x in l if x is not False])
    V,N=range(len(E)),range(len(E[0])); low=[]            # low[u]: counter of degree-3 vertices on u
    for u in N:
        b=[]
        for v in V:
            if dv[v] is True: continue
            if dv[v] is False: b.append(E[v][u]); continue
            y=F.new(); clause(-E[v][u],dv[v],y); clause(-y,E[v][u]); clause(-y,neg(dv[v])); b.append(y)
        low.append(aenc.count_bits(F,b,0,min(4,len(b))) if b else None)
    ge=lambda u,k:(k<=0) if low[u] is None else low[u].ge(k)
    for v in V:
        cnt={}
        for own3 in (0,1):                                 # own degree 3 or 4
            if (own3 and dv[v] is True) or (not own3 and dv[v] is False): continue
            for k in (3,4):
                for a in range(k):
                    z=[]
                    for u in N:
                        y=F.new(); clause(-E[v][u],dv[v] if own3 else neg(dv[v]),neg(du[u]) if k==4 else du[u],neg(ge(u,a+own3)),ge(u,a+own3+1),y); z.append(y)
                    cnt[own3,(k,a)]=aenc.count_bits(F,z,0,min(4,len(z)))
            d=3 if own3 else 4
            for t in ALLT:
                if len(t)==d and t not in allowed: clause(dv[v] if own3 else neg(dv[v]),*[neg(cnt[own3,c].ge(q)) for c,q in Counter(map(kind,t)).items()])
def types(G):
    r=[sum(x) for x in G]; c=[sum(x) for x in zip(*G)]; return [tuple(sorted((c[j],tuple(sorted(r[h] for h in range(len(G)) if h!=i and G[h][j]))) for j in range(len(c)) if G[i][j])) for i in range(len(G))]
if __name__=='__main__' and 'plant' in sys.argv:
    import random; from pysat.solvers import Cadical153; i=sys.argv.index('plant'); rnd=random.Random(int(sys.argv[i+1])); st=Counter()
    while st['matrices']<int(sys.argv[i+2]):
        M,N=rnd.randint(6,15),rnd.randint(6,15); rd=[rnd.choice((3,4)) for _ in range(M)]; G=[[0]*N for _ in range(M)]; bad=False
        for i0 in sorted(range(M),key=lambda x:-rd[x]):
            cd=[sum(G[h][j] for h in range(M)) for j in range(N)]; free=sorted((j for j in range(N) if cd[j]<4),key=lambda j:(cd[j],rnd.random()))
            if len(free)<rd[i0]: bad=True; break
            for j in free[:rd[i0]]: G[i0][j]=1
        cd=[sum(z) for z in zip(*G)]
        if bad or not set(cd)<={3,4}: continue
        st['matrices']+=1; tr=set(types(G)); tc=set(types([list(z) for z in zip(*G)])); assert tr|tc<=set(ALLT)
        def ok(A,B):
            F=aenc.CNF(); X=[[F.new() for _ in range(N)] for _ in range(M)]; f=[F.new() for _ in range(N)]
            for i1 in range(M):
                for j in range(N): F.add(X[i1][j] if G[i1][j] else -X[i1][j])
            for j in range(N): F.add(f[j] if cd[j]==4 else -f[j])
            dr=[x==4 for x in map(sum,G)]; forbid(F,X,dr,f,A); forbid(F,[list(z) for z in zip(*X)],f,dr,B)
            with Cadical153(bootstrap_with=[list(z) for z in F.cl]) as s: return s.solve()
        st['accepted, exact lists']+=ok(tr,tc); st['accepted, longer lists']+=ok(tr|set(rnd.sample(ALLT,30)),tc|set(rnd.sample(ALLT,30)))
        a,b=rnd.choice(sorted(tr)),rnd.choice(sorted(tc)); st['rejected, a row type missing']+=not ok(set(ALLT)-{a},set(ALLT)); st['rejected, a column type missing']+=not ok(set(ALLT),set(ALLT)-{b})
    print(dict(st)); sys.exit()
if __name__=='__main__':
    A1=sys.argv; PK=int(A1[5]); J1,lim=int(A1[6]),int(A1[7]); sys.argv=['maxroot.py',*A1[1:6],'0']; exec(open(HERE+'/maxroot.py').read().split("\nif __name__=='__main__':")[0]); sys.argv=['maxsat.py',*A1[1:5]]; exec(open(HERE+'/maxsat.py').read().split("\nif __name__=='__main__':")[0]); pt=lambda f:tuple((int(x.split(':')[0]),tuple(map(int,x.split(':')[1].split('.')))) for x in f.split())
    names,row,A,rhs=table(tuple(json.load(open(f'gaps_{t}.json'))[PK][0]),tuple(json.load(open(f'gaps_{t}.json'))[PK][1])); start={(q[0],q[2]) for q in names}; P=json.load(open(f'maxlive_{t}_{PK}.json')); R,C=P['R'],P['C']; assert [R,C]==json.load(open(f'gaps_{t}.json'))[PK] and set(R)|set(C)<={3,4}
    todo=[(x[0],x[1],int(x[2])) for x in (l.strip().split(';') for l in open(f'maxlive_{t}_{PK}.csv'))]
    def go(q):
        s,f,k=q; L=start-{(a,b) for a,b,*_ in P['steps'][:k]}; assert (s,f) in L and W(pt(f))==max(W(pt(b)) for a,b in L if a==s); T=pt(f); F,X,deg=cnf2(R,C,int(s=='col'),len(T),T,e)
        mine={pt(b) for a,b in L if a==s}; other={pt(b) for a,b in L if a!=s}; four=[F.cols[j].ge(4) for j in range(len(X[0]))]; dr=[x==4 for x in deg]
        forbid(F,X,dr,four,mine); forbid(F,[list(z) for z in zip(*X)],four,dr,other); r=drive.solve(F,lim)
        with drive.CL: print(t,'pair',PK,s,f,'state',k,'live',len(mine),len(other),r['status'],r.get('verdict'),r['solve_s'],r['cnf_sha'][:16],flush=True)
    with ThreadPoolExecutor(J1) as ex: list(ex.map(go,todo))
