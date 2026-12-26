"""Check 5: equations (a),(a'),(b),(c) on real graphs, in both orientations. U = table values (true bounds), e = number of edges of the graph."""
import sys,csv,random,signal,time,itertools; from collections import Counter,defaultdict; from ref_u import *
import networkx as nx, numpy as np
sys.path.insert(0,TH); import local
T={(int(r['m']),int(r['n'])):int(r['ex']) for r in csv.DictReader(open(RES+'/exact_table.csv'))}; U0=ubounds(T,33,33)
def sides(G,m):
    cs=[nx.bipartite.sets(G.subgraph(c)) for c in nx.connected_components(G)]
    for b in itertools.product((0,1),repeat=len(cs)):
        A=set().union(*(c[x] for c,x in zip(cs,b)))
        if len(A)==m: return A,set(G)-A
def alarm(*a): raise TimeoutError
signal.signal(signal.SIGALRM,alarm)
rnd=random.Random(int(sys.argv[1])); lim=float(sys.argv[2]); big=len(sys.argv)>3 and sys.argv[3]=="big"; mid=len(sys.argv)>3 and sys.argv[3]=="mid"; t0=time.time(); st=Counter(); cells=[]
ks=[k for k in T if k[0]>=7 and (not mid or 36<=sum(k)<=52)]; rnd.shuffle(ks)
if big: ks=[k for k in [(22,31),(23,31),(23,32),(22,32),(22,33),(23,33),(22,30),(23,30),(22,29),(21,32),(24,32)] if k in T]
for m,n in ks:
    if time.time()-t0>lim: break
    G=nx.from_graph6_bytes(open(f'{RES}/certs/b468_m{m}_n{n}_e{T[m,n]}.g6','rb').read().strip()); S=sides(G,m)
    if not S: st['sides?']+=1; continue
    assert nx.girth(G)>=10 and G.number_of_edges()==T[m,n]; U=dict(U0)
    if not big and rnd.random()<.5: G=G.copy(); G.remove_edge(*rnd.choice(sorted(G.edges()))); st['edge removed']+=1
    e=G.number_of_edges()
    for A,B,a,b in((S[0],S[1],m,n),(S[1],S[0],n,m)):
        if e<=U[a-1,b] or e<=U[a,b-1]: st['deg0 not excluded']+=1; continue
        V={k:v for k,v in U.items() if k!=(a,b)}
        signal.alarm(100 if big else 60 if mid else 15)
        try: c=local.Cell(a,b,e,V,3e6 if big else 1.5e6,6e5 if big else 1e5); signal.alarm(0)
        except (local.TooBig,TimeoutError) as x: signal.alarm(0); st['too big']+=1; print('skip',a,b,e,type(x).__name__,flush=True) if big else 0; continue
        ty=[tuple(t[1]) for t in c.ty]; ix={}; 
        for i,(t,ch,_) in enumerate(c.cf): ix[ty[t],tuple(sorted((int(k),tuple(sorted(ty[int(u)] for u in c.g[k][j]))) for k,j in ch))]=i
        rt={v:tuple(sorted(G.degree(x) for x in G[v])) for v in A}; ct={x:(G.degree(x),tuple(sorted(rt[v] for v in G[x]))) for x in B}
        fc={v:(rt[v],tuple(sorted(ct[x] for x in G[v]))) for v in A}
        assert all(f in ix for f in fc.values()),('CONFIG LOST',a,b,e)
        assert {q for q in ct.values()}<={(int(k),tuple(sorted(ty[int(u)] for u in r))) for k,g in c.g.items() for r in g}
        P=lambda t:sum(x-1 for x in t); np_=Counter(P(t) for t in rt.values()); ck=Counter(G.degree(x) for x in B)
        for v in A: assert P(rt[v])==len({w for x in G[v] for w in G[x]}-{v})      # p(v)=S(v)= rows at distance 2
        # restriction to the case + own closure keeps every configuration of G
        L={f for f in ix if P(f[0]) in np_ and all(q[0] in ck and all(P(t) in np_ for t in q[1]) for q in f[1])}; N0=len(L)
        while True:
            h={(f[0],q) for f in L for q in f[1]}; M={f for f in L if all((t,q) in h for q in f[1] for t in q[1])}
            if len(M)==len(L): break
            L=M
        assert set(fc.values())<=L,('CLOSURE LOST',a,b)
        y=Counter(fc.values()); x=Counter(ct.values()); qs={q for f in L for q in f[1]}; assert set(x)<=qs
        for p in {P(f[0]) for f in L}|set(np_): assert sum(k for f,k in y.items() if P(f[0])==p)==np_[p]
        nt=Counter(rt.values())
        for t in {f[0] for f in L}: assert sum(k for f,k in y.items() if f[0]==t)==nt[t]
        for k in ck: assert sum(z for q,z in x.items() if q[0]==k)==ck[k]
        for q in qs:
            for t in set(q[1]): assert sum(k*f[1].count(q) for f,k in y.items() if f[0]==t)==q[1].count(t)*x[q],('EQ c',a,b)
        st['ok']+=1; st['roots']+=a; st['equations c']+=sum(len(set(q[1])) for q in qs); cells.append((a,b,e,len(ix),N0,len(L)))
        if big: print('ok',cells[-1],'n_p',dict(np_),'c_k',dict(ck),flush=True)
print(dict(st)); print('cells (rows,cols,e,configs,in case,live in case):',cells)
