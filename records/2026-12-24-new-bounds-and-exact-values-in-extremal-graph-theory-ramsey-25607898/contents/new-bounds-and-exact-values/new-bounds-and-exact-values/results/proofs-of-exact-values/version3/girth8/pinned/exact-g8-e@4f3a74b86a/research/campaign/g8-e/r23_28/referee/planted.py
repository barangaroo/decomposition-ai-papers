#!/usr/bin/env python3
"""False-UNSAT test of enc.py.  Valid girth>=8 configurations with the same ball (random greedy; and pieces of the generalized quadrangle W(3)),
arbitrary degrees; enc.build is run from its own source with ONE change: the degree table is the one of the configuration.
Then P is fixed to the configuration and the CNF must be SAT: (a) without symmetry breaking as numbered, (b) with it after climbing to a
numbering that no degree-preserving generator increases (the lex-largest numbering is one).  Also (c): with symmetry breaking in a numbering that some
generator does increase, the CNF must be UNSAT (the clauses do something, in the stated direction)."""
import sys,os,random,itertools as I
D=os.path.dirname(os.path.abspath(__file__)); src=open(D+'/../enc.py').read()
i=src.index("    k = 3 - len(low)"); j=src.index("    top = 0; cl = []")
ns={'__name__':'enc_patched'}; exec(src[:i]+"    deg = DEG\n"+src[j:],ns)
sys.path.insert(0,D); import own
from pysat.solvers import Cadical153
R=random.Random(int(sys.argv[1]))
BALL=[(0,1,2,3)]+[(g,4+4*g+a,5+4*g+a) for g in range(4) for a in(0,2)]
def girth(L):
    v={t for t in L}; return own_girth(L)
def own_girth(L):
    adj={}
    for i,l in enumerate(L):
        for x in l: adj.setdefault(('p',x),set()).add(i); adj.setdefault(i,set()).add(('p',x))
    g=99
    for s in adj:
        d={s:(0,None)}; q=[s]
        for x in q:
            for y in adj[x]:
                if y not in d: d[y]=(d[x][0]+1,x); q.append(y)
                elif d[x][1]!=y: g=min(g,d[x][0]+d[y][0]+1)
    return g
def greedy():
    T=[tuple(v+4 for v in t) for t in own.TR]; best=[]
    for _ in range(5):
        R.shuffle(T); L=list(BALL); J={}
        for l in L:
            for a,b in I.permutations(l,2): J.setdefault(a,{})[b]=1
        for t in T:
            a,b,c=t
            if b in J.get(a,{}) or c in J.get(a,{}) or c in J.get(b,{}): continue
            n=lambda x:set(J.get(x,{}))
            if n(a)&n(b) or n(a)&n(c) or n(b)&n(c): continue
            L.append(t)
            for x,y in I.permutations(t,2): J.setdefault(x,{})[y]=1
        if len(L)>len(best): best=L
    return best
def w3():
    pts=[p for p in I.product(range(3),repeat=4) if any(p) and next(x for x in p if x)==1]
    f=lambda a,b:(a[0]*b[1]-a[1]*b[0]+a[2]*b[3]-a[3]*b[2])%3
    Ls=set()
    for a in range(40):
        for b in range(a):
            if f(pts[a],pts[b])==0: Ls.add(frozenset(c for c in range(40) if f(pts[a],pts[c])==0 and f(pts[b],pts[c])==0))
    assert len(Ls)==40 and all(len(l)==4 for l in Ls); return sorted(map(tuple,map(sorted,Ls)))
GQ=w3()
def fromgq():
    best=None
    for _ in range(300):
        c=list(R.choice(GQ)); R.shuffle(c); num=dict((p,i) for i,p in enumerate(c)); used=[set(c)]
        for g,p in enumerate(c):
            for a,l in zip((0,2),R.sample([l for l in GQ if p in l and set(l)!=set(c)],2)):
                x=R.sample([q for q in l if q!=p],2); num[x[0]]=4+4*g+a; num[x[1]]=5+4*g+a; used.append(set(l))
        for i,q in enumerate(R.sample([q for q in range(40) if q not in num],3)): num[q]=20+i
        L=list(BALL)
        for l in GQ:
            m=[num[q] for q in l if q in num]
            if set(l) in used or any(v<4 for v in m): continue
            if len(m)>=3: L.append(tuple(sorted(R.sample(m,3))))
        if best is None or len(L)>len(best): best=L
    return best
ORD=list(I.combinations(range(23),2))
def jn(L): return {tuple(sorted(p)) for l in L for p in I.combinations(l,2)}
def solve(L,sb):
    ns['DEG']={v:sum(v in l for l in L) for v in range(23)}; top,cl=ns['build']((),sb); J=jn(L)
    with Cadical153(bootstrap_with=cl+[[n+1 if p in J else -n-1] for n,p in enumerate(ORD)]) as s: return s.solve()
G=ns['generators']()
def st(L): J=jn(L); return [p in J for p in ORD]
stat={}
for it in range(int(sys.argv[2])):
    kind='gq' if it%2 else 'greedy'; L=fromgq() if it%2 else greedy()
    assert own_girth(L)>=8
    a=solve(L,False); c=None; ups=0
    while 1:
        deg=[sum(v in l for l in L) for v in range(23)]; s0=st(L)
        H=[p for p in G if all(deg[v]==deg[p[v]] for v in range(23))]
        up=[M for M in ([tuple(sorted(p[v] for v in l)) for l in L] for p in H) if st(M)>s0]
        if not up: break
        if c is None: c=solve(L,True)
        L=R.choice(up); ups+=1
    b=solve(L,True); assert own_girth(L)>=8
    k=(kind,len(L)-9,'nosb',a,'sb at max',b,'sb before climbing',c); stat[k]=stat.get(k,0)+1
for k,v in sorted(stat.items(),key=str): print(v,k)
