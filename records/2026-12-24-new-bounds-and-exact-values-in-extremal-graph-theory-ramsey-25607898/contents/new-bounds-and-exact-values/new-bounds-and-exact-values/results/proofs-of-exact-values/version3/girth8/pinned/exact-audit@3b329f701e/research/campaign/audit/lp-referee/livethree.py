#!/usr/bin/env python3
"""livethree.py : second encoding of "every vertex has a type of the lists" for ANY degrees (g8-c's livegen.py, CASE.md), written from the statement; no code of livegen.py.
Turned round against it: there the chosen type forces AT LEAST t(c) neighbours of every kind c; here it forces AT MOST t(c), and every neighbour must have a kind that occurs in the lists.  Since the neighbours of v number deg v = sum t(c)
and each has exactly one kind, "at most for every kind" is "exactly".  Kind of a neighbour u of v = (deg u, how many neighbours of each degree u has, v included).
livethree.py plant LIVEGEN.py SEED COUNT : fixed random matrices, both encodings: accepted iff all types are listed.
livethree.py real  LIVEGEN.py BOUNDS.csv SEED COUNT : known girth-8 graphs with some edges removed at random (degrees 2 to 5), root = ANY vertex, through the whole CNF maxsat.cnf2 with the cap of addition (b) = largest w of the lists on
the root's side; the graph is fixed after relabelling by captest.layout.  Must be accepted with its own types and with longer lists; must be rejected when an occurring type is missing, and when the cap is one below the true maximum."""
import sys,os,random,csv,glob,re,tempfile
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE+'/..'); import aenc
from livetwo import types
def atmost(F,E,DV,DU,lists,only={}):
    """E[v][u] incidence literals; DV[v], DU[u]: {degree: literal or bool}; lists: allowed types of the vertices v; only: {v: T} vertices with a prescribed type"""
    neg=lambda g:(not g) if isinstance(g,bool) else -g
    def cl(*l):
        if not any(x is True for x in l): F.add(*[x for x in l if x is not False])
    V,N=range(len(E)),range(len(E[0])); degs=sorted({d for z in DV for d in z}); K={}                        # kinds, with the own degree included
    for T in lists:
        K[T]=Counter((k,tuple(sorted(q+(len(T),)))) for k,q in T)
    kinds=sorted({c for z in K.values() for c in z}); IS=[]
    for u in N:
        cnt={}
        for d in degs:
            b=[]
            for v in V:
                g=DV[v].get(d,False)
                if g is False: continue
                if g is True: b.append(E[v][u]); continue
                y=F.new(); cl(-E[v][u],neg(g),y); cl(-y,E[v][u]); cl(-y,g); b.append(y)
            cnt[d]=aenc.count_bits(F,b,0,len(b)) if b else None
        z={}
        for c in kinds:
            k,q=c; p=Counter(q); cond=[DU[u].get(k,False)]
            for d in set(degs)|set(p):
                nd=cnt.get(d); ge=lambda x,nd=nd:(x<=0) if nd is None else nd.ge(x)
                cond+=[ge(p[d]),neg(ge(p[d]+1))]
            y=F.new(); cl(y,*map(neg,cond)); [cl(-y,x) for x in cond]; z[c]=y
        IS.append(z)
    for v in V:
        for u in N: cl(-E[v][u],*IS[u].values())                                                             # a neighbour of no listed kind is impossible
        up={}
        for c in kinds:
            b=[]
            for u in N: y=F.new(); cl(-E[v][u],-IS[u][c],y); b.append(y)
            up[c]=aenc.count_bits(F,b,0,len(b))
        sel=[]
        for T in lists:
            g=DV[v].get(len(T),False)
            if g is False or only.get(v,T)!=T: continue
            y=F.new(); sel.append(y); cl(-y,g)
            for c in kinds: cl(-y,neg(up[c].ge(K[T][c]+1)))
        F.add(*sel)
def both(enc,LG,F,X,deg,isd,LO,LX,only={}):
    if enc=='theirs': LG.live(F,X,deg,isd,sorted(LO),sorted(LX))
    else: dr=[{d:True} for d in deg]; atmost(F,X,dr,isd,sorted(LO)); atmost(F,[list(z) for z in zip(*X)],isd,dr,sorted(LX),only)
def near(S,rnd,ds,ok=lambda T:True):
    o=set(S)
    for T in rnd.choices(sorted(S),k=12):
        T=list(T); k=rnd.choice(ds[1]); T[rnd.randrange(len(T))]=(k,tuple(sorted(rnd.choices(ds[0],k=k-1)))); T=tuple(sorted(T)); o|={T} if ok(T) else set()
    return o
def exact(F,g,D):                                                                                            # own version of 'degree d' from the counters
    z={}
    for d in D:
        a,b=g.ge(d),g.ge(d+1)
        if a is False or b is True: z[d]=False
        elif b is False: z[d]=a
        elif a is True: z[d]=-b
        else: y=z[d]=F.new(); F.add(-y,a); F.add(-y,-b); F.add(y,-a,b)
    return z
if __name__=='__main__':
    from pysat.solvers import Cadical153; mode=sys.argv[1]; sys.path.insert(0,os.path.dirname(os.path.abspath(sys.argv[2]))); import livegen as LG; st=Counter()
    def solve(F,u=()):
        with Cadical153(bootstrap_with=[list(z) for z in F.cl]) as s: return s.solve(assumptions=list(u))
    def note(k,good,*info):
        st[k]+=good; st[k,'of']+=1
        if not good: print('WRONG',k,*info,flush=True)
if __name__=='__main__' and mode=='plant':
    rnd=random.Random(int(sys.argv[3]))
    while st['matrices']<int(sys.argv[4]):
        M,N=rnd.randint(4,11),rnd.randint(4,11); G=[[int(rnd.random()<rnd.uniform(.2,.5)) for _ in range(N)] for _ in range(M)]; r=[sum(x) for x in G]; c=[sum(x) for x in zip(*G)]
        if min(r+c)<2 or max(r+c)>5: continue
        st['matrices']+=1; tr,tc=set(types(G)),set(types([list(z) for z in zip(*G)])); ds=((2,3,4,5),(2,3,4,5)); a,b=rnd.choice(sorted(tr)),rnd.choice(sorted(tc)); lr,lc=near(tr,rnd,ds),near(tc,rnd,ds)
        for enc in ('theirs','own'):
            for tag,A,B,want in (('accepted, exact lists',tr,tc,1),('accepted, longer lists',lr,lc,1),('rejected, a row type missing',lr-{a},lc,0),('rejected, a column type missing',lr,lc-{b},0)):
                F=aenc.CNF(); X=[[F.new() for _ in range(N)] for _ in range(M)]; f=[{d:F.new() for d in (2,3,4,5)} for _ in range(N)]
                for i in range(M):
                    for j in range(N): F.add(X[i][j] if G[i][j] else -X[i][j])
                for j in range(N): [F.add(y if c[j]==d else -y) for d,y in f[j].items()]
                both(enc,LG,F,X,r,f,A,B); note((enc,tag),solve(F)==bool(want))
if __name__=='__main__' and mode=='real':
    B0=list(csv.DictReader(open(sys.argv[3]))); rnd=random.Random(int(sys.argv[4])); cnt=int(sys.argv[5]); d0=tempfile.mkdtemp(); lay=open(HERE+'/captest.py').read(); lay=lay[lay.index('def layout'):lay.index('def sat(')].replace('key=lambda x:-deg(x)','key=lambda x:deg(x)')
    fs=[f for f in sorted(glob.glob(HERE+'/../../../results/bipartite-girth8-rect/certs/b46_m*_n*_e*.g6')) if 14<=int(re.search(r'm(\d+)_',f).group(1))<=26 and int(re.search(r'n(\d+)_e',f).group(1))<=29]
    while st['graphs']<cnt:
        f=rnd.choice(fs); M,N,E=map(int,re.search(r'm(\d+)_n(\d+)_e(\d+)',f).groups()); __file__=HERE+'/maxsat.py'; drop=rnd.randint(0,3)
        import acheck; G=acheck.matrix(acheck.g6(open(f).read()),M)
        for i,j in rnd.sample([(i,j) for i in range(M) for j in range(N) if G[i][j]],drop): G[i][j]=0
        r=sorted(map(sum,G)); c=sorted(map(sum,zip(*G)))
        if min(r+c)<2 or max(r+c)>5: continue
        with open(f'{d0}/minimal_{M}_{N}.csv','w') as o: o.write('m,n,ex_at_most\n'); [o.write('%s,%s,%s\n'%(q['m'],q['n'],q['ex_at_most'])) for q in B0 if int(q['m'])<=M and int(q['n'])<=N and int(q['m'])+int(q['n'])<M+N]
        sys.argv=['maxsat.py',d0,str(M),str(N),str(E-drop)]; exec(open(__file__).read().split("\nif __name__=='__main__':")[0]); exec(lay); assert acheck.check_matrix(G,'g8')==e; W1=W
        ty=[types(G),types([list(x) for x in zip(*G)])]; s=rnd.randint(0,1); g=[list(x) for x in zip(*G)] if s else G; a=[{j for j,x in enumerate(q) if x} for q in g]; b=[{j for j,x in enumerate(q) if x} for q in zip(*g)]
        v=rnd.randrange(len(g)); T=ty[s][v]; w0=max(map(W1,ty[s])); own,oth=set(ty[s]),set(ty[1-s]); Q=layout(a,b,v); lo=1+sum(len(q) for _,q in T); d=len(T); st['graphs']+=1; st['root not of largest w']+=W1(T)<w0; st['degrees']=0
        D=(sorted(set(c if s else r)),sorted(set(r if s else c))); ds=D; st['graphs with a degree 2']+=2 in r+c; st['graphs with a degree 5']+=5 in r+c
        L1=near(own,rnd,D,lambda T:W1(T)<=w0); L2=near(oth,rnd,D[::-1]); cases=[('accepted, own types',own,oth,w0,1),('accepted, longer lists',L1,L2,w0,1)]
        if own-{T}: cases.append(('rejected, root side',L1-{rnd.choice(sorted(own-{T}))},L2,w0,0))
        el=lambda u:(len(b[u]),tuple(sorted(len(a[x]) for x in b[u] if x!=v))); nbr=[(j,u) for j,z in enumerate(T) if T.count(z)==1 for u in a[v] if el(u)==z]                              # neighbours known by their element
        if nbr:
            j,u=rnd.choice(nbr); f=ty[1-s][u]; me=(len(T),tuple(sorted(z[0] for i,z in enumerate(T) if i!=j))); alt=[q for q in L2 if q!=f and len(q)==len(f) and me in q]; ONLY=[('accepted, own type of one neighbour',{j:f},1)]+([('rejected, wrong type of one neighbour',{j:rnd.choice(alt)},0)] if alt else [])
            for tag,on,want in ONLY:
                W=lambda _:w0; F,X,dg=cnf2(r,c,s,d,T,e); W=W1; both('own',LG,F,X,dg,[exact(F,z,D[1]) for z in F.cols],L1,L2,on); note(('own',tag),solve(F,[(1 if Q[i][j_] else -1)*X[lo+i][d+j_] for i in range(len(Q)) for j_ in range(len(Q[0]))])==bool(want),(M,N,e),s,T)
        cases.append(('rejected, other side',L1,L2-{rnd.choice(sorted(oth))},w0,0)); cases.append(('rejected, cap one too small',None,None,w0-1,0))
        for tag,LO,LX,cap,want in cases:
            for enc in ('theirs','own'):
                W=lambda _:cap; F,X,dg=cnf2(r,c,s,d,T,e); W=W1; isd=[exact(F,z,D[1]) for z in F.cols]; st['constant degree literal']+=sum(isinstance(x,bool) for z in isd for x in z.values())
                if LO is not None: both(enc,LG,F,X,dg,isd,LO,LX)
                u=[(1 if Q[i][j] else -1)*X[lo+i][d+j] for i in range(len(Q)) for j in range(len(Q[0]))]; note((enc,tag),solve(F,u)==bool(want),(M,N,e),s,T)
if __name__=='__main__':
    for k,v in st.items(): print(k,v)
