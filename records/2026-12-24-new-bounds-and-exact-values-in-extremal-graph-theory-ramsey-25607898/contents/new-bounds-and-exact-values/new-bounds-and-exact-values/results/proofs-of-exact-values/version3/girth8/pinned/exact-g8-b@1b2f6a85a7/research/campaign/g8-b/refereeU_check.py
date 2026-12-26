#!/usr/bin/env python3
"""Referee's checks of PROOF5.md (confU.py, encU.py, runU.py); report: REFEREE_U.md.  Needs pysat, g++ and cadical.  COL4 = folder of the files under review, WORK = scratch folder.
 patterns             confU.meets against a labelled count (C++, no isomorphism used), own |Aut|, brute-force canonical forms (4 min)
 cases                confU.cases against an own orbit enumeration of all root degrees
 graphs SEED SECS [hard]   real graphs: own case is in the list, own numbering satisfies the CNF without and with symmetry breaking; changed data refused
 mutants              the same test on ten wrong encoders / lists: each should be caught
 near                 the published (26,28) graph with 92 edges (columns 3x20,4x8) in the production case and edge count
 plant SEED SECS      free solving (nothing fixed) of the cases of real graphs, own encoder and encU
 indep mix|prod SEED SECS T    own incidence encoder against encU on random listed cases, at lower / at the production edge counts
 rows                 rows of the production CSV, hashes, split i/n, row sequences"""
import sys,itertools,random,subprocess,os,time
from collections import Counter,defaultdict
sys.dont_write_bytecode=True
COL=os.environ.get('COL4','/tmp/claude-0/s/078015901243/scratchpad/w3/g8e/research/campaign/g8-e/col4'); sys.path.insert(0,COL)
CAD='/home/user/decomposition.ai/research/f42-work/bin/cadical'; TMP=os.environ.get('WORK','/tmp')
import confU,encU,enc4,decode,csv,hashlib,glob
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
def nbr(S,y):
    A=[set() for _ in range(y)]
    for s in S:
        for a in s: A[a]|=set(s)-{a}
    return A
def isos(S,T,y,first=False):
    """all maps q with q(S)=T.  Members are the maximal cliques of the pair graph (no triangle outside members), so graph isomorphism of pair graphs suffices; checked again on the members"""
    if len(S)!=len(T): return []
    A,B=nbr(S,y),nbr(T,y); inv=lambda A,l:(len(A[l]),tuple(sorted(len(A[x]) for x in A[l]))); ia=[inv(A,l) for l in range(y)]; ib=[inv(B,l) for l in range(y)]
    if sorted(ia)!=sorted(ib): return []
    order=[];left=set(range(y))
    while left:
        l=max(left,key=lambda l:(len(A[l]&set(order)),len(A[l]))); order.append(l); left.remove(l)
    res=[];q={}
    TT=set(map(frozenset,T))
    def go(i):
        if i==y:
            assert {frozenset(q[l] for l in s) for s in S}==TT; res.append([q[l] for l in range(y)]); return first
        l=order[i]
        for t in range(y):
            if t in q.values() or ia[l]!=ib[t]: continue
            if all((o in A[l])==(q[o] in B[t]) for o in order[:i]):
                q[l]=t
                if go(i+1): return True
                del q[l]
        return False
    go(0); return res
CERT='/home/user/decomposition.ai/research/results/bipartite-girth8-rect/certs/'
def g6(f):
    b=open(f,'rb').read().strip(); n=b[0]-63; k=1; assert n<63
    bits=[(c-63)>>i&1 for c in b[k:] for i in range(5,-1,-1)]; m=int(f.split('_m')[1].split('_')[0]); E=[]; i=0
    for v in range(n):
        for u in range(v):
            if bits[i]: E.append((u,v))
            i+=1
    L=defaultdict(set)
    for u,v in E: assert u<m<=v; L[v].add(u)
    return m,[set(l) for l in L.values()]
def good(M,L):
    """girth >= 8, straight from the definition"""
    J=defaultdict(set)
    for l in L:
        for a in l:
            if J[a]&(l-{a}): return False
        for a in l: J[a]|=l-{a}
    for a in range(M):
        for b in J[a]:
            for c in J[a]&J[b]:
                if not any({a,b,c}<=l for l in L): return False
    return True
def dual(M,L): return len(L),[{i for i,l in enumerate(L) if p in l} for p in range(M)]
def w3():
    P=[v for v in itertools.product(range(3),repeat=4) if any(v) and next(x for x in v if x)==1]; f=lambda u,v:(u[0]*v[1]-u[1]*v[0]+u[2]*v[3]-u[3]*v[2])%3
    L={frozenset(i for i,w in enumerate(P) if f(u,w)==0 and f(v,w)==0) for u,v in itertools.combinations(P,2) if f(u,v)==0}; assert len(L)==40; return 40,[set(l) for l in L]
def gq24():
    # doily style GQ(2,4): points of the elliptic quadric in PG(5,2)
    Q=lambda x:(x[0]*x[1]+x[2]*x[3]+x[4]+x[4]*x[5]+x[5])%2
    P=[x for x in itertools.product((0,1),repeat=6) if any(x) and Q(x)==0]; ix={p:i for i,p in enumerate(P)}; L=set()
    for a,b in itertools.combinations(P,2):
        c=tuple((x+y)%2 for x,y in zip(a,b))
        if c in ix: L.add(frozenset((ix[a],ix[b],ix[c])))
    assert len(P)==27 and len(L)==45; return 27,[set(l) for l in L]
SRC=None
def sources():
    global SRC
    if SRC is None:
        SRC=[]
        for f in sorted(glob.glob(CERT+'*.g6')):
            m,L=g6(f)
            if m>=22 : SRC.append((os.path.basename(f),m,L)); SRC.append((os.path.basename(f)+'^T',)+dual(m,L))
        SRC.append(('W3',)+w3()); SRC.append(('GQ42',)+dual(*gq24())); SRC.append(('GQ24',)+gq24())
    return SRC
def reduce(rnd,M,L,ymax,Mt,mark):
    """delete points, lines, incidences at random until columns are 3/4 (plus one of size 2 iff mark), rows 3..5"""
    L=[set(l) for l in L]; alive=set(range(M)); want2=False
    if len(alive)>Mt:
        while len(alive)>Mt:
            deg=Counter(v for l in L for v in l); w=[(deg[v] + 2*sum(len(l)<=3 for l in L if v in l) + rnd.random()*rnd.choice([1,4]),v) for v in alive]; v=min(w)[1]
            alive.discard(v); L=[l-{v} for l in L]; L=[l for l in L if len(l)>=3]
    two=mark and rnd.random()<.5
    for _ in range(400):
        deg=Counter(v for l in L for v in l); bad=[v for v in alive if deg[v]<3]
        if bad: v=rnd.choice(bad); alive.discard(v); L=[l-{v} for l in L]; continue
        z=[l for l in L if len(l)<2]
        if z: L=[l for l in L if len(l)>=2]; continue
        big=[v for v in alive if deg[v]>5]
        if big: v=rnd.choice(big); ls=[l for l in L if v in l]; rnd.shuffle(ls); max(ls,key=len).discard(v); continue
        five=[l for l in L if len(l)>4]
        if five: l=rnd.choice(five); l.discard(max(l,key=lambda v:(deg[v],rnd.random()))); continue
        t=[l for l in L if len(l)==2]
        if len(t)>(1 if mark else 0): x=rnd.choice(t); L=[l for l in L if l is not x]; continue
        four=[l for l in L if len(l)==4]
        if len(four)>ymax:
            l=rnd.choice(four); c=[v for v in l if deg[v]>3]
            if not c:
                cand=[l for l in four if any(deg[v]>3 for v in l)]
                if not cand: return None
                continue
            l.discard(rnd.choice(c)); continue
        break
    else: return None
    if len(alive)<20: return None
    ix={v:i for i,v in enumerate(sorted(alive))}; L=[{ix[v] for v in l} for l in L]; M=len(ix); t=[l for l in L if len(l)==2]; deg=Counter(v for l in L for v in l)
    if not mark: return (M,L,None) if not t else None
    if not t and rnd.random()<.6:                                   # shrink a size-3 line at a point of degree >= 4
        c=[(i,v) for i,l in enumerate(L) if len(l)==3 for v in l if deg[v]>3]
        if c: i,v=rnd.choice(c); L[i]=L[i]-{v}; t=[L[i]]
    if t: uv=tuple(sorted(t[0])); return M,[l for l in L if len(l)>2],uv
    J=[set().union(*[l for l in L if v in l]) for v in range(M)]    # otherwise add a new line of size 2
    c=[(a,b) for a,b in itertools.combinations(range(M),2) if deg[a]<5 and deg[b]<5 and not (J[a]-{a})&(J[b]-{b}) and b not in J[a]]
    return (M,L,rnd.choice(c)) if c else None
def chk(M,y,mark,smin,C):
    lo=2 if mark else 3; by=defaultdict(lambda:defaultdict(list)); errs=0; tot=0; nr=0
    for S,r,rd in C: by[S][r].append(rd)
    reps=confU.meets(y,5,40)      # certified separately by pat.cpp; own fan condition here
    for S in reps:
        fan=[sum(len(s)-1 for s in S if l in s) for l in range(y)]
        if max(fan)>M-(19 if mark else 20): assert S not in by; continue          # no line of any graph may exceed its cap
        A=isos(S,S,y); R=by.get(S,{})
        if smin: orb={min(a[l] for a in A) for l in range(y)}; want=[l for l in range(y) if True]; roots={}
        else: roots=None
        lines=range(y) if smin else ([max(R,key=lambda l:0)] if R else [max(range(y),key=lambda l:fan[l])])
        if not smin and len(R)>1: errs+=1
        for r in lines:
            at=[s for s in S if r in s]; k=len(at); G={tuple(at.index(tuple(sorted(a[l] for l in s))) for s in at) for a in A if a[r]==r}
            need=set()
            for d in itertools.product(range(lo,6),repeat=4):
                if tuple(sorted(d[k:]))!=d[k:] or any(d[i]<len(at[i]) for i in range(k)): continue
                two=d.count(2); ball=4+sum(3*(len(at[i])-1)+2*(d[i]-len(at[i])) if i<k else 2*(d[i]-1) for i in range(4))+(two>0)
                sc=sum(2*(x-3) for x in d)+fan[r]
                if two>1 or ball>M or (smin and sc<smin): continue
                need.add(min(tuple(d[p.index(i)] for i in range(k)) for p in G)+d[k:])
            if smin:  # any line of the orbit of r may be the listed root
                t=[(q,a) for a in A for q in [a[r]] if q in R]
                if not t:
                    if need: errs+=1; print('no root',S,r,need)
                    continue
                q,a=t[0]; at2=[s for s in S if q in s]; m=[at.index(tuple(sorted(x for x in range(y) if a[x] in s))) for s in at2]
                have=[rd for rd in R[q]]; conv=[]
                for rd in have:
                    d=[0]*k
                    for i in range(k): d[m[i]]=rd[i]
                    conv.append(min(tuple(d[p.index(i)] for i in range(k)) for p in G)+tuple(rd[k:]))
            else:
                have=R.get(r,[]); conv=[min(tuple(rd[p.index(i)] for i in range(k)) for p in G)+tuple(rd[k:]) for rd in have]; tot+=len(need); nr+=1
            if set(conv)!=need or len(conv)!=len(set(conv)): errs+=1; print('DIFF',S,r,need^set(conv))
        if smin:
            for r in R: tot+=len(R[r])
    print('M',M,'y',y,'mark',mark,'smin',smin,'cases',len(C),'counted',tot,'patterns in list',len(by),'of',len(reps),'errors',errs,flush=True); return errs
MEETS={}
def meets(y,cap):
    if (y,cap) not in MEETS: MEETS[y,cap]=confU_meets(y,5,cap)
    return MEETS[y,cap]
confU_meets=confU.meets
def cases_for(S,M,y,mark,smin=0):
    """confU.cases restricted to one pattern (cases treats each pattern separately)"""
    confU.meets=lambda *a:[S]
    try: return confU.cases(M,y,mark=mark,smin=smin)
    finally: confU.meets=confU_meets
def pattern(M,L):
    F=[l for l in L if len(l)==4]; pat={v:tuple(i for i,l in enumerate(F) if v in l) for v in range(M)}; return F,pat,tuple(sorted(s for s in pat.values() if len(s)>1))
sigS=lambda S,y:sorted((len(s) for s in S)),
def find(M,L,mark,smin=0,line=None):
    """listed case of the graph H=(M,L) and the renaming q (graph line i -> listed number); None if the list lacks it.  smin: root must be `line`"""
    F,pat,S=pattern(M,L); y=len(F); deg=Counter(v for l in L for v in l); key=lambda S:(sorted(map(len,S)),sorted(tuple(sorted(len(s) for s in S if l in s)) for l in range(y)))
    k=key(S); cap=M-20 if mark else M-21; T=[(T,q) for T in meets(y,cap) if key(T)==k for q in isos(S,T,y,True)]
    if len(T)!=1: return 'pattern found %d times'%len(T)
    T,q0=T[0]; C=cases_for(T,M,y,mark,smin); A=isos(T,T,y)
    for a in A:
        q=[a[q0[i]] for i in range(y)]
        for r in {c[1] for c in C}:
            i=q.index(r)
            if line is not None and i!=line: continue
            at=[s for s in T if r in s]; nm={v:tuple(sorted(q[x] for x in pat[v])) for v in F[i]}; rd=tuple(next(deg[v] for v in F[i] if nm[v]==s) for s in at)+tuple(sorted(deg[v] for v in F[i] if len(nm[v])==1))
            if (T,r,rd) in C: return (T,r,rd),q
    return 'degrees not listed'
def layout(M,L,F,deg,r,name):
    """own numbering: positions of the points; name[i] = number of size-4 line i in the pattern"""
    ro=sorted(F[r],key=lambda v:(-deg[v],-sum(v in f for f in F),sorted(name[i] for i,f in enumerate(F) if v in f and i!=r))); o=list(ro); blocks=[]
    for g,v in enumerate(ro):
        big=sorted((name[i],i) for i,f in enumerate(F) if v in f and i!=r)
        for n,i in big: b=sorted(F[i]-{v}); blocks.append((g,range(len(o),len(o)+3),True)); o+=b
        for l in L:
            if len(l)==3 and v in l: b=sorted(l-{v}); blocks.append((g,range(len(o),len(o)+2),False)); o+=b
    n2=len(o); assert len(set(o))==n2; o+=sorted(set(range(M))-set(o)); return {v:i for i,v in enumerate(o)},[(deg[v],sum(v in f for f in F)-1) for v in ro],blocks,n2
def gens(M,ty,blocks,n2):
    """own generators, from Lemma D5: anything allowed must keep root points with f>0 and every size-4 block"""
    G=[]
    def tr(prs):
        p=list(range(M))
        for a,b in prs: p[a],p[b]=b,a
        G.append(p)
    for g,b,big in blocks:
        for a,c in itertools.combinations(b,2): tr([(a,c)])
    for (g,b,x),(h,c,z) in itertools.combinations(blocks,2):
        if g==h and not x and not z: tr(zip(b,c)); tr(zip(b,reversed(c)))
    for g,h in itertools.combinations(range(4),2):
        if ty[g]==ty[h] and ty[g][1]==0:
            B=[b for k,b,_ in blocks if k==g]; C=[b for k,b,_ in blocks if k==h]
            for q in itertools.permutations(C): tr([(g,h)]+[t for b,c in zip(B,q) for t in zip(b,c)])
    for a,b in itertools.combinations(range(n2,M),2): tr([(a,b)])
    return G
def lexmax(M,N,G,hi,lo,n0=4):
    prs=list(itertools.combinations(range(M),2))
    def key(N):
        d=Counter(v for l in N for v in l); J={x for l in N for x in itertools.combinations(sorted(l),2)}; return [d[v]>=k for k in range(hi,lo,-1) for v in range(n0,M)]+[x in J for x in prs]
    best=key(N); ch=True
    while ch:
        ch=False
        for p in G:
            Z=[{p[v] for v in l} for l in N]; k=key(Z)
            if k>best: best,N,ch=k,Z,True
    return N
ENC=enc4.build
def build(M,y,E,top5,c,mark,hi=5,sb=True):
    """encU.build with the variables P, X, m read out"""
    V={}
    def wrap(R,y_,ty,sb_,units,lab,hook,keep,counts):
        def h2(rest,NL,X,S_,P,ge,cl,new,card):
            V.update(P=P,X=X,ge=ge,NL=NL,lab=lab,m=[],ty=ty)
            def c2(kind,lits,b):
                if mark and len(V['m'])<2: assert kind=='equals' and b==1 and len(lits)==M; V['m'].append(list(lits))
                card(kind,lits,b)
            hook(rest,NL,X,S_,P,ge,cl,new,c2)
        return ENC(R,y_,ty,sb_,units,lab,h2,keep,counts)
    encU.enc4.build=wrap
    try: top,cl=encU.build(M,y,E,top5,c,None,sb,mark,hi)
    finally: encU.enc4.build=ENC
    return top,cl,V
def solve(cl,ass=()):
    with Solver('cadical153',bootstrap_with=[c for c in cl]) as s:
        if any(len(c)==0 for c in cl): return False
        return s.solve(assumptions=list(ass))
def assume(M,V,N,uv,F,name,y,r,out,sb=True,x=True):
    """the graph in the numbering N, with its own marked pair and its own X-lines"""
    J={x for l in N for x in itertools.combinations(sorted(l),2)}; A=[V['P'][p] if p in J else -V['P'][p] for p in itertools.combinations(range(M),2)]
    if uv: u,v=sorted(uv); A+=[V['m'][0][u],V['m'][1][v]]
    if x:
        rows=[F[name.index(l)] for l in out]; rest=range(4,M)
        if True:                                                     # twins: enc4 orders them also with sb=False
            for i in range(len(out)):
                for j in range(i+1,len(out)):
                    if V['lab'][i]==V['lab'][j] and [v in rows[i] for v in rest]<[v in rows[j] for v in rest]: rows[i],rows[j]=rows[j],rows[i]
        A+=[V['X'][i,v]*(1 if v in rows[i] else -1) for i in range(len(out)) for v in rest]
    return A
def one(M,L,uv,rnd,st,smin_try=True):
    mark=uv is not None; F=[l for l in L if len(l)==4]; y=len(F); deg=Counter(v for l in L for v in l); Gd=[deg[v]+(mark and v in uv) for v in range(M)]; assert 3<=min(Gd) and max(Gd)<=5; bad=[]
    E=sum(map(len,L)); five=Gd.count(5); todo=[]; st['graphs']+=1; st['M%d y%d %s'%(M,y,'mark' if mark else 'plain')]+=1
    r=find(M,L,mark)
    if isinstance(r,str): bad.append(r)
    else: todo.append(r)
    if not mark:
        n3=Gd.count(3); sm=max(0,-(-2*(4*y-n3)//y)); sc=[sum(2*(deg[v]-3)+sum(v in f for f in F)-1 for v in l) for l in F]
        if max(sc)<sm: bad.append('Lemma 2')
        if sm>0:
            for i,s in enumerate(sc):
                if s>=sm:
                    r=find(M,L,False,sm,None); st['smin cases']+=1
                    if isinstance(r,str): bad.append('smin '+r)
                    else: todo.append(r)
                    # every line of score >= smin has an orbit mate among the roots
                    break
    for (S,r,rd),q in todo:
        root=q.index(r); pos,ty,blocks,n2=layout(M,L,F,deg,root,q); N=[{pos[v] for v in l} for l in L]; tyU,ball,out,lab=encU.place(S,y,r,rd)
        blk=[n for v in sorted(F[root],key=lambda v:pos[v]) for n in sorted(q[i] for i,f in enumerate(F) if v in f and i!=root)]
        if list(tyU)!=ty or blk!=ball or sorted(out)!=sorted(set(range(y))-{r}-set(ball)): bad.append('layout')
        lo=2 if mark else 3; NF=lambda N:[l for l in N if len(l)==4]; U=lambda N:None
        top,cl,V=build(M,y,E,five,(S,r,rd),mark,sb=False); p=[pos[v] for v in uv] if mark else None
        if not solve(cl,assume(M,V,N,p,NF(N),q,y,r,out,False)): bad.append('graph fails CNF, no sb')
        st['neg']+=2
        if solve(build(M,y,E+1,M,(S,r,rd),mark,sb=False)[1],assume(M,V,N,p,NF(N),q,y,r,out,False)): bad.append('NEG edges')
        if five and solve(build(M,y,E,five-1,(S,r,rd),mark,sb=False)[1],assume(M,V,N,p,NF(N),q,y,r,out,False)): bad.append('NEG top5')
        # marked pair followed through the renumbering: append it as a pseudo-line for bookkeeping
        G=gens(M,ty,blocks,n2); K=lexmax(M,N,G,5,lo); top,cl,V=build(M,y,E,five,(S,r,rd),mark,sb=True); J=[set() for _ in range(M)]
        for l in K:
            for a in l: J[a]|=l-{a}
        if mark:
            d=[len([1 for l in K if v in l]) for v in range(M)]; ok=[(a,b) for a,b in itertools.combinations(range(M),2) if b not in J[a] and not J[a]&J[b] and d[a]<5 and d[b]<5 and all(d[v]>2 or v in (a,b) for v in range(M)) and sum(d[v]+(v in (a,b))==5 for v in range(M))<=five]
            acc=[ab for ab in itertools.combinations(range(M),2)]
            with Solver('cadical153',bootstrap_with=cl) as s:
                base=assume(M,V,K,None,NF(K),q,y,r,out)
                for ab in ok:
                    if not s.solve(assumptions=base+[V['m'][0][ab[0]],V['m'][1][ab[1]]]): bad.append('marked pair refused')
                st['marked pairs']+=len(ok)
                if not ok: bad.append('no pair?')
                no=[ab for ab in acc if ab not in ok]
                for ab in rnd.sample(no,min(12,len(no))):
                    st['neg']+=1
                    if s.solve(assumptions=base+[V['m'][0][ab[0]],V['m'][1][ab[1]]]): bad.append('NEG pair')
        elif not solve(cl,assume(M,V,K,None,NF(K),q,y,r,out)): bad.append('graph fails CNF with sb')
        st['cases']+=1; st['three on a point']+=any(len(s)>2 for s in S); st['twins']+=len(set(lab))<len(lab); st['2 on root']+=2 in rd; st['deg5']+=five>0; st['sym changed']+=K!=N; st['outside lines']+=len(out)>0; st['H-degree 2']+=min(deg.values())==2
        # one meeting of outside lines dropped -> must fail
        z=[s for s in S if r not in s]
        if z:
            s=rnd.choice(z); S2=tuple(t for t in S if t!=s); st['neg']+=1
            _,cl2,V2=build(M,y,E,five,(S2,r,rd),mark,sb=False)
            if solve(cl2,assume(M,V2,N,p,NF(N),q,y,r,encU.place(S2,y,r,rd)[2],False)): bad.append('NEG meeting')
    return bad
def main(seed,secs,ymax=8,hard=False):
    rnd=random.Random(seed); st=Counter(); t=time.time(); nb=0; see=set()
    while time.time()-t<secs:
        n,m,L=rnd.choice(sources()); mk=rnd.random()<.65; g=reduce(rnd,m,L,rnd.choice([ymax,ymax,ymax-1,6,5]),rnd.choice([22,24,25,26,26,26,27,28,30]),mk)
        if not g: continue
        M,L,uv=g; F,_,S=pattern(M,L)
        if len(F)<2: continue
        if hard:                                                     # only graphs with a point of G-degree 5 (or a member of size >= 4)
            d=Counter(v for l in L for v in l); d.update(uv or ())
            if max(d.values())<5 and max(map(len,S),default=0)<4: continue
        k=(M,tuple(sorted(map(tuple,map(sorted,L)))),uv)
        if k in see: continue
        see.add(k); assert good(M,L+([set(uv)] if uv else [])); p=list(range(M)); rnd.shuffle(p); L=[{p[v] for v in l} for l in L]; rnd.shuffle(L); uv=uv and tuple(p[v] for v in uv)
        b=one(M,L,uv,rnd,st)
        if b: nb+=1; print('BAD',n,M,b,L,uv,flush=True)
    print(dict(sorted(st.items())),'bad',nb,'secs',round(time.time()-t)); return nb
def enc(M,y,E,top5,c,mark,sym=True,hi=5):
    """incidence model written from the statement: H has y lines of size 4 with pattern S, x of size 3; the ball of r is fixed; other lines are explicit columns"""
    S,r,rd=c; assert (E-4*y)%3==0; x=(E-4*y)//3; at=[s for s in S if r in s]; at+=[(r,)]*(4-len(at)); cl=[]; top=[0]
    def new(): top[0]+=1; return top[0]
    def card(k,l,b):
        if k=='le' and b>=len(l): return
        if b<0 or (k!='le' and b>len(l)): cl.append([]); return
        q=getattr(CardEnc,{'le':'atmost','ge':'atleast','eq':'equals'}[k])(lits=l,bound=b,top_id=top[0],encoding=EncType.totalizer); cl.extend(q.clauses); top[0]=max(top[0],q.nv)
    v=4; blocks=[]; name={}; tri=0
    for g,(s,d) in enumerate(zip(at,rd)):
        for l in s:
            if l!=r: name[l]=range(v,v+3); blocks.append((g,range(v,v+3),0)); v+=3
        for _ in range(d-len(s)): blocks.append((g,range(v,v+2),1)); v+=2; tri+=1
    assert v<=M; n2=v; rest=range(4,M); inb={p:i for i,(g,b,_) in enumerate(blocks) for p in b}; out=[l for l in range(y) if l!=r and l not in name]; sz=[4]*len(out)+[3]*(x-tri)
    if x<tri: return 1,[[]]
    I={(p,j):new() for p in rest for j in range(len(sz))}; J={}
    for p,q in itertools.combinations(rest,2): J[p,q]=J[q,p]=new()
    for g in range(4):
        for h in range(4): J[g,h]=None
    for j,k in enumerate(sz):
        card('eq',[I[p,j] for p in rest],k)
        for p,q in itertools.combinations(rest,2):
            cl.append([-I[p,j],-I[q,j],J[p,q]])
            for w in rest:
                if w not in (p,q): cl.append([-I[p,j],-I[q,j],-J[p,w],-J[q,w],I[w,j]])
    for i,j in itertools.combinations(range(len(sz)),2):
        W=[]
        both=[new() for p in rest]
        for p,b in zip(rest,both): cl.extend([[-I[p,i],-I[p,j],b],[-b,I[p,i]],[-b,I[p,j]]])
        for a,b in itertools.combinations(both,2): cl.append([-a,-b])
        if i<len(out) and j<len(out):
            if any(out[i] in s and out[j] in s for s in S): cl.append(both)
            else: cl.extend([-b] for b in both)
    for g,b,_ in blocks:
        for p,q in itertools.combinations(b,2):
            cl.append([J[p,q]])
            for w in rest:
                if w not in b: cl.append([-J[p,w],-J[q,w]])
            for j in range(len(sz)): cl.append([-I[p,j],-I[q,j]])
    for p,q in itertools.combinations(sorted(inb),2):
        if inb[p]!=inb[q] and blocks[inb[p]][0]==blocks[inb[q]][0]: cl.append([-J[p,q]])
    for i,l in enumerate(out):                                      # meetings with the ball lines
        for h,b in name.items():
            if any(l in s and h in s for s in S): cl.append([I[p,i] for p in b])
            else: cl.extend([-I[p,i]] for p in b)
    for s in S:                                                     # one common point for each member
        o=[out.index(l) for l in s if l in out]; b=[name[l] for l in s if l in name]
        if r in s or len(s)<3: continue
        assert len(b)<=1; w=[]
        for p in (b[0] if b else rest):
            z=new(); w.append(z); cl.extend([-z,I[p,i]] for i in o)
        cl.append(w)
    D={}                                                            # D[p,k]: H-degree >= k (both directions)
    for p in rest:
        ls=[I[p,j] for j in range(len(sz))]; a=int(p in inb)
        for k in range(1,hi+2):
            D[p,k]=z=new()
            if k<=a: cl.append([z]); continue
            n=len(cl); card('ge',ls,k-a); cl[n:]=[c+[-z] for c in cl[n:]]
            n=len(cl); card('le',ls,k-a-1); cl[n:]=[c+[z] for c in cl[n:]]
        cl.append([-D[p,hi+1]]); cl.append([D[p,2 if mark else 3]])
    T=new(); cl.append([T]); 
    for g in range(4):
        for k in range(1,hi+2): D[g,k]=T if rd[g]>=k else -T
    F=[new() for _ in range(M)]
    for p in range(M): cl.append([-D[p,hi],F[p]])
    if mark:
        nb=lambda p,q: (J[p,q] if p>3 and q>3 else (T if (p<4 and q<4) or blocks[inb[max(p,q)]][0]==min(p,q) else -T) if max(p,q) in inb or max(p,q)<4 else -T)
        U=[new() for _ in range(M)]; V=[new() for _ in range(M)]; card('eq',U,1); card('eq',V,1)
        for a in range(M):
            cl.append([D[a,3],U[a],V[a]])
            for K in (U,V): cl.extend([[-K[a],-D[a,hi]],[-K[a],-D[a,hi-1],F[a]]])
            for b in range(M):
                if a>=b: cl.append([-U[a],-V[b]]); continue
                cl.append([-U[a],-V[b],-nb(a,b)])
        AU=[new() for _ in range(M)]
        for a in range(M):
            for w in range(M):
                if a!=w: cl.append([-U[a],-nb(a,w),AU[w]]); cl.append([-V[a],-nb(a,w),-AU[w]])
    card('le',F,top5)
    if sym:
        def geq(A,B):
            e=None
            for a,b in zip(A,B):
                pre=[] if e is None else [-e]; n=new(); cl.extend([pre+[a,-b],pre+[a,n],pre+[-b,n]]); e=n
        cols=range(len(sz)); row=lambda p:[I[p,j] for j in cols]
        for g,b,k in blocks:
            for p,q in zip(b,b[1:]): geq(row(p),row(q))
        for (g,b,k),(h,d,m) in zip(blocks,blocks[1:]):
            if g==h and k and m: geq(row(b[0]),row(d[0]))
        for p in range(n2,M-1): geq(row(p),row(p+1))
        for j in range(len(out),len(sz)-1): geq([I[p,j] for p in rest],[I[p,j+1] for p in rest])
    return top[0],cl,I,sz,blocks
def sat_run(top,cl,t):
    f=TMP+'/ind.cnf'; enc4.write(f,top,cl); t0=time.time(); p=subprocess.run([CAD,'-q','-t',str(t),f],capture_output=True,text=True); val={int(w) for l in p.stdout.splitlines() if l[:1]=='v' for w in l.split()[1:]}; os.remove(f)
    return {10:'SAT',20:'UNSAT'}.get(p.returncode,'?'),val,round(time.time()-t0,1)
def check(M,E,y,c,top5,mark,Ls):
    """solution as a graph: girth, sizes, degrees"""
    L=[set(l) for l in Ls]; d=Counter(v for l in L for v in l); return good(M,L) and sum(map(len,L))==E and Counter(map(len,L))==Counter({4:y,3:(E-4*y)//3}) and max(d.values())<=5 and min(d.get(v,0) for v in range(M))>=(2 if mark else 3)
src=open(COL+'/encU.py').read(); csrc=open(COL+'/confU.py').read()
MU=[('enc','keep all generators','def keep(p, _): return all(p[g] == g and {p[v] for v in L} == set(L) for g, L in big)','def keep(p, _): return True'),
('enc','all outside lines are twins','[i for i, C in enumerate(cls) for _ in C]','[0 for C in cls for _ in C]'),
('enc','marked H-degree <= 3','t = hd(v, hi)                                                       # a marked','t = hd(v, hi - 1)                                                       # a marked'),
('enc','top5 counts marked H-degree 3','s1 = hd(v, hi - 1)','s1 = hd(v, hi - 2)'),
('enc','edges off by one','edges - lo * M - fixed','edges - 1 - lo * M - fixed'),
('enc','no degree-2 exemption for second mark','+ [m[0, v], m[1, v]])','+ [m[0, v]])'),
('enc','point on two of three lines never on the third','([] if x[2] is False else [x[2]])','[]'),
('case','score cap one less','cap = M - 20;','cap = M - 21;'),
('case','no root point of H-degree 2','if two <= 1 and','if two <= 0 and'),
('case','at most 3 members on a line','for t in T) > 4','for t in T) > 3')]
def mut_run(m):
    exec(compile(src,'encU','exec'),encU.__dict__); exec(compile(csrc,'confU','exec'),confU.__dict__)
    if m: s=src if m[0]=='enc' else csrc; assert s.count(m[2])==1,m[1]; exec(compile(s.replace(m[2],m[3]),'m','exec'),(encU if m[0]=='enc' else confU).__dict__)
    globals()['confU_meets']=confU.meets; MEETS.clear()
    rnd=random.Random(77); st=Counter(); bad=Counter(); n=0; t=time.time()
    while n<40 and time.time()-t<24 and sum(bad.values())<3:
        a,mm,L=rnd.choice(sources()); g=reduce(rnd,mm,L,rnd.choice([7,6,5]),rnd.choice([24,26,26,28]),rnd.random()<.7)
        if not g: continue
        M,L,uv=g; F,_,S=pattern(M,L); d=Counter(v for l in L for v in l); d.update(uv or ())
        if len(F)<2 or (rnd.random()<.6 and max(d.values())<5): continue
        n+=1; bad.update(set(one(M,L,uv,rnd,st)))
    print(m[1] if m else 'unchanged',': graphs',n,'caught' if bad else 'not caught',dict(bad),flush=True)
PAT=r"""// pat y dmax maxfan < reps  (one per line, members as digit strings; "-" = empty).  Referee's count of labelled patterns, |Aut| and brute-force canonical form of each rep.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; int y,dm,mf; vector<int> sub; long long cnt=0; int adj[8],dg[8],fn[8]; map<int,long long> bys;
bool ok(int s){ // may s be added?
  for(int a=0;a<y;a++) if(s>>a&1){ if(adj[a]&s) return false; if(dg[a]==4) return false; if(fn[a]+__builtin_popcount(s)-1>mf) return false;}
  int na[8]; for(int a=0;a<y;a++) na[a]=adj[a]|((s>>a&1)?s&~(1<<a):0);
  for(int a=0;a<y;a++)for(int b=a+1;b<y;b++) if((s>>a&1)&&(s>>b&1)&&(na[a]&na[b]&~s)) return false;
  return true;}
void put(int s,int d){for(int a=0;a<y;a++) if(s>>a&1){adj[a]^=s&~(1<<a);dg[a]+=d;fn[a]+=d*(__builtin_popcount(s)-1);}}
void rec(size_t i,int k){cnt++;bys[k]++;for(size_t j=i;j<sub.size();j++) if(ok(sub[j])){put(sub[j],1);rec(j+1,k+1);put(sub[j],-1);}}
int main(int c,char**v){y=atoi(v[1]);dm=atoi(v[2]);mf=atoi(v[3]);for(int s=0;s<1<<y;s++){int p=__builtin_popcount(s);if(p>=2&&p<=dm)sub.push_back(s);}
 rec(0,0); long long f=1;for(int i=2;i<=y;i++)f*=i; long long sum=0; set<V> can; string line; int n=0,bad=0;
 while(getline(cin,line)){ V S; stringstream ss(line);string w;while(ss>>w)if(w!="-"){int m=0;for(char ch:w)m|=1<<(ch-'0');S.push_back(m);} n++;
  memset(adj,0,sizeof adj);memset(dg,0,sizeof dg);memset(fn,0,sizeof fn);for(int s:S){int p=__builtin_popcount(s);if(p<2||p>dm||!ok(s))bad++;put(s,1);}
  V o=S;sort(o.begin(),o.end());V q(y);iota(q.begin(),q.end(),0);V best=o;long long au=0;
  do{V T;for(int s:S){int m=0;for(int a=0;a<y;a++)if(s>>a&1)m|=1<<q[a];T.push_back(m);}sort(T.begin(),T.end());if(T==o)au++;if(T<best)best=T;}while(next_permutation(q.begin(),q.end()));
  sum+=f/au;can.insert(best);}
 printf("y=%d reps=%d invalid=%d pairwise non-isomorphic=%s labelled=%lld sum y!/aut=%lld %s\n",y,n,bad,(int)can.size()==n?"yes":"NO",cnt,sum,(!bad&&cnt==sum&&(int)can.size()==n)?"OK":"MISMATCH");}
"""
def c_patterns(a):
    open(TMP+"/pat.cpp","w").write(PAT); subprocess.run(["g++","-O2","-o",TMP+"/pat",TMP+"/pat.cpp"],check=True)
    def t(y,d,cap,mut=None):
        L=confU.meets(y,d,cap)
        if mut: L=mut(L)
        print('mut' if mut else '', d,cap, subprocess.run([TMP+'/pat',str(y),str(min(d,y)),str(cap+1)],input='\n'.join(' '.join(''.join(map(str,s)) for s in S) or '-' for S in L)+'\n',capture_output=True,text=True).stdout.strip(),flush=True)
    for y in range(2,9):
        for d in (4,5):
            for cap in ((2,4,6,9) if y<7 else (3,6)): t(y,d,cap)
    t(6,5,5)
    t(8,5,6,lambda L:L[:700]+L[701:]); t(8,5,6,lambda L:L[:-1]+L[-2:-1])
def c_cases(a):
    C=confU.cases(26,8,mark=True); chk(26,8,True,0,C); chk(26,6,False,5,confU.cases(26,6,mark=False,smin=5))
    for M in (22,24,25,28): 
        for y in (3,4,5,6): chk(M,y,True,0,confU.cases(M,y,mark=True)); chk(M,y,False,0,confU.cases(M,y,mark=False)); chk(M,y,False,3,confU.cases(M,y,mark=False,smin=3))
    print('controls'); chk(26,8,True,0,C[:5000]+C[5001:]); C6=confU.cases(26,6,mark=False,smin=5); chk(26,6,False,5,C6[:500]+C6[501:])
def c_graphs(a): main(int(a[0]),int(a[1]),8,len(a)>2)
def c_mutants(a):
    for m in [None]+MU: mut_run(m)
def c_near(a):
    # the published 26 x 28 graph with 92 edges: columns 3x20,4x8 = exactly H of the production cell, minus a possible {u,v}
    m,L=g6(CERT+'b46_m26_n28_e92.g6'); assert good(m,L); d=Counter(v for l in L for v in l); print(Counter(map(len,L)),Counter(d.values()),sum(map(len,L)))
    J=[set().union(*[l for l in L if v in l])-{v} for v in range(m)]; print('free pairs:',[(a,b) for a,b in itertools.combinations(range(m),2) if b not in J[a] and not J[a]&J[b]])
    st=Counter(); print('as mark=0, E=92:',one(m,L,None,random.Random(1),st),dict(st))
    r,q=find(m,L,True); S,ro,rd=r; print('listed production case:',r); F=[l for l in L if len(l)==4]
    pos,ty,bl,n2=layout(m,L,F,d,q.index(ro),q); N=lexmax(m,[{pos[v] for v in l} for l in L],gens(m,ty,bl,n2),5,2)
    top,cl,V=build(26,8,92,3,r,True); out=encU.place(S,8,ro,rd)[2]; As=assume(26,V,N,None,[l for l in N if len(l)==4],q,8,ro,out)
    print('with the pair clauses:',solve(cl,As))
    nv={abs(x) for ms in V['m'] for x in ms}; n0=min(nv); # drop every clause that has a mark variable or an n variable, except deg/top5 parts
    mv=nv; nvars=set(range(max(mv)+1,max(mv)+53)); cl2=[c for c in cl if not ({abs(x) for x in c}&nvars and len(c)==2)]
    print('without "not joined / no common joined point":',len(cl)-len(cl2),'clauses dropped ->',solve(cl2,As))
def c_plant(a):
    rnd=random.Random(int(a[0])); st=Counter(); T0=time.time()
    while time.time()-T0<int(a[1]):
        n,m,L=rnd.choice(sources()); g=reduce(rnd,m,L,rnd.choice([8,8,7,6]),26,rnd.random()<.6)
        if not g or g[0] not in (25,26,27): continue
        M,L,uv=g; F,_,S=pattern(M,L)
        if len(F)<3: continue
        mark=uv is not None; c,q=find(M,L,mark); d=Counter(v for l in L for v in l); d.update(uv or ()); five=sum(k==5 for k in d.values()); E=sum(map(len,L))
        b=enc(M,len(F),E,five,c,mark); r=sat_run(b[0],b[1],10)[0]; z=sat_run(*encU.build(M,len(F),E,five,c,mark=mark),10)[0]; st['mark' if mark else 'plain','own',r]+=1; st['mark' if mark else 'plain','encU',z]+=1
        if 'UNSAT' in (r,z): print('BAD',M,L,uv,r,z)
    print(sorted(st.items()))
def c_indep(a):
    mode,seed,secs,t=a[0],int(a[1]),int(a[2]),int(a[3]); rnd=random.Random(seed); T0=time.time(); st=Counter()
    CL=[(26,8,3,True,confU.cases(26,8))]+[(26,6,2,False,confU.cases(26,6,mark=False,smin=5))]
    while time.time()-T0<secs-2*t:
        M,y,top5,mark,C=CL[rnd.random()<.35]; c=rnd.choice(C)
        E={'prod':92 if mark else 96,'mix':rnd.choice([80,83,86,86,89]) if mark else rnd.choice([78,81,84,87,90])}[mode]
        if sum(c[2])>E-(2 if mark else 3)*(M-4): continue            # encU raises an exception here (negative count); cannot occur at the production edge counts
        z=sat_run(*encU.build(M,y,E,top5,c,mark=mark),t)
        if z[0]=='SAT': assert check(M,E,y,c,top5,mark,decode.lines_of(M,z[1]))
        b=enc(M,y,E,top5,c,mark); b2=sat_run(b[0],b[1],t)
        if b2[0]=='SAT':
            I,sz,bl=b[2:]; assert check(M,E,y,c,top5,mark,[l for l in [set(range(4))]+[{g,*q} for g,q,_ in bl]+[{p for p in range(4,M) if I[p,j] in b2[1]} for j in range(len(sz))]])
        st[mark,E,z[0],b2[0]]+=1
        if {z[0],b2[0]}=={'SAT','UNSAT'}: print('MISMATCH',M,y,E,c,z[0],b2[0],flush=True)
    print(mode,seed,dict(sorted(st.items(),key=str)))
def c_rows(a):
    rows=[r for r in csv.DictReader(open(COL+'/run_U_26_29_b.csv'))]; C={(' '.join(''.join(map(str,s)) for s in c[0])+' | %d | '%c[1]+''.join(map(str,c[2]))):c for c in confU.cases(26,8)}
    print(len(rows),'rows',Counter(r['verdict'] for r in rows),Counter(r['cell'] for r in rows),'all in list',all(r['case'] in C for r in rows),'distinct',len({r['case'] for r in rows}))
    ok=0
    for r in random.Random(3).sample(rows,25):
        enc4.write(TMP+'/h.cnf',*encU.build(26,8,92,3,C[r['case']])); ok+=hashlib.sha256(open(TMP+'/h.cnf','rb').read()).hexdigest()==r['cnf_sha']
    print('hashes reproduced',ok,'of 25'); L=list(C); print('split covers', all(sorted(sum((L[i::n] for i in range(n)),[]))==sorted(L) for n in range(1,9)))
    ws=[(a,b,c) for a in range(27) for b in range(27-a) for c in [26-a-b] if 3*a+4*b+5*c==94 and c<=3]; print('row sequences (n3,n4,n5) at 94:',ws,' at 96 with <=2:',[(a,b,26-a-b) for a in range(27) for b in range(27-a) if 3*a+4*b+5*(26-a-b)==96 and 26-a-b<=2])
if __name__=='__main__': globals()['c_'+sys.argv[1]](sys.argv[2:])
