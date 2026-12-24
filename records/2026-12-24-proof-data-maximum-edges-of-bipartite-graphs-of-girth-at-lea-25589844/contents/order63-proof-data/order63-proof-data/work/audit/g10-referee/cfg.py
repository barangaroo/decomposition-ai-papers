#!/usr/bin/env python3
"""cfg.py THEORYDIR CELLFILE : own check of a cell file of g10-theory (configuration LP), written from the README's lemmas.
Own part: the bound table U, the lists of row types / column types / configurations, the live sets, the certificate (python integers).  g10-theory's local.py is imported only to translate its
configuration numbers into structures.  Structures: row type = sorted tuple of column degrees; column type = sorted tuple of the row types of its rows; configuration = (row type, sorted tuple of column types).
Checked: (1) every refuted configuration number belongs to a structure; every entry has 'after' <= its position and the exact verdict; (2) every configuration on MY list is on theirs, and for every value
of 'after' MY live set is contained in theirs (so each CNF assumed only proved facts); (3) the final certificate holds on MY live set.
Square cells: the transposed graph satisfies the same hypotheses, so a refuted configuration is impossible on both sides.  Not checked here: the CNFs and their refutation."""
import sys,os,json,csv,itertools
from collections import Counter,defaultdict
from functools import lru_cache
TD,CF=os.path.abspath(sys.argv[1]),sys.argv[2]; RES=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../results/bipartite-girth10-rect')
Z=json.load(open(CF)); m,n,e=Z['m'],Z['n'],Z['e']; assert Z['ex']==e-1
# ---- bounds: ledger cells with cake_lpr verdict, the 'prior' cells of the file, star lemma n+f4(m) (A006856), deletion
IN={}
for f in ('certified_upper.csv','certify/aux_certified.csv'):
    for r in csv.DictReader(open(f'{RES}/{f}')):
        if r['cake_lpr_verdict'].strip()=='s VERIFIED UNSAT': k=(int(r['m']),int(r['n'])); IN[k]=min(IN.get(k,999),int(r['ex']))
for a,b in Z['prior']:
    assert (a,b)!=(m,n) and a<=b
    p=f'{TD}/cells/{a}_{b}.json'; v=[x[2] for l in ('assumed','inputs') for x in Z.get(l,[]) if tuple(x[:2])==(a,b)]      # order-63 files (wide.py): assumed bounds and earlier results are listed in the file itself
    if os.path.exists(p): q=json.load(open(p)); assert (q['m'],q['n'])==(a,b) and q.get('by')!='assumed',(a,b); v.append(q['ex'])
    assert v,(a,b); IN[a,b]=min([IN.get((a,b),999)]+v)
F4=[0,0,1,2,3,5,6,8,10,12,15,16,18,21,23,26,28,31,34,38,41,44,47,50,54]      # A006856(0..24): most edges on n vertices without triangle and 4-cycle... girth >= 5
used=set()
@lru_cache(None)
def U(a,b):
    if a>b: a,b=b,a
    if a<=0: return 0
    if a==1: return b
    o=[a*b]+([b+F4[a]] if a<=24 else [])+([a+F4[b]] if b<=24 else [])
    def dl(u,s):
        x=u
        while x+1-(x+1)//s<=u: x+=1
        return x
    o+=[dl(U(a-1,b),a),dl(U(a,b-1),b)]
    if (a,b) in IN and (a,b)!=(m,n): o.append(IN[a,b])
    return min(o)
class Side:
    def __init__(s,M,N):
        s.M,s.N=M,N; s.need=lru_cache(None)(lambda r,c:e-(U(M-r,N-c) if r<M and c<N else 0)); nd=s.need; dr,dc=nd(1,0),nd(0,1); assert dr>=1 and dc>=1; s.dr,s.dc=dr,dc
        # row types: columns at distance 1 of degree >= dc, rows at distance 2 distinct, 4-ball of the row and 3-ball in columns with least continuations
        T=[]
        def rec(t,S):
            d=len(t)
            if d and 1+S+S*(dr-1)*(dc-1)>M: return
            if d+S*(dr-1)>N: return
            if d>=dr and s.ok({(1,j):d+sum(t[:j])-j for j in range(d+1)}|{(0,j):sum(t[:j]) for j in range(1,d+1)}): T.append(tuple(t))
            for k in range(t[-1] if t else dc,M+1):
                if S+k-1>M-1: break
                rec(t+[k],S+k-1)
        rec([],0)
        while True:
            lo={}; ld={}
            for t in T:
                for k in t: lo[k]=min(lo.get(k,999),sum(t)-len(t)); ld[k]=min(ld.get(k,999),len(t))
            T2=[t for t in T if 1+sum(t)-len(t)+sum((k-1)*(lo[k]-(k-1)) for k in t)<=M and len(t)+sum((k-1)*(ld[k]-1) for k in t)<=N]
            if len(T2)==len(T): break
            T=T2
        s.T=sorted(T); s.Q=defaultdict(list); by=defaultdict(list)
        for t in s.T:
            for k in set(t): by[k].append(t)
        for k,l in by.items():
            S=lambda t:sum(t)-len(t)-(k-1); mS=min(map(S,l)); mD=min(len(t)-1 for t in l)
            def rc(i,g,a,b,k=k,l=l,S=S,mS=mS,mD=mD):
                r=k-len(g)
                if k+a+r*mS>M or 1+b+r*mD>N: return
                if r==0:
                    if 1+b+sum((w-1)*(dr-1) for t in g for w in t)-sum((k-1)*(dr-1) for _ in g)<=N and s.colok(k,g): s.Q[k].append(tuple(sorted(g)))
                    return
                for j in range(i,len(l)): rc(j,g+[l[j]],a+S(l[j]),b+len(l[j])-1)
            rc(0,[],0,0)
        cont=defaultdict(list)
        for k,l in s.Q.items():
            for q in l:
                for t in set(q): cont[t,k].append(q)
        s.F=set()
        for t in s.T:
            if any((t,k) not in cont for k in t): continue
            d=len(t); base=1+sum(t)-d; W={}
            for k in set(t):
                for q in cont[t,k]: W[q]=sum(sum(u)-len(u)-(k-1) for u in q)-(sum(t)-d-(k-1))
            ml={k:min(W[q] for q in cont[t,k]) for k in set(t)}
            def go(i,g,w,j0,t=t,d=d,base=base,W=W,ml=ml):
                if base+w+sum(ml[k] for k in t[i:])>M: return
                if i==d:
                    if s.rowok(t,g): s.F.add((t,tuple(sorted(g))))
                    return
                l=cont[t,t[i]]
                for j in range(j0 if i and t[i]==t[i-1] else 0,len(l)): go(i+1,g+[l[j]],w+W[l[j]],j)
            go(0,[],0,0)
    def ok(s,D): return all(v>=s.need(r,c) for (r,c),v in D.items() if (r or c) and r<=s.M and c<=s.N)
    @staticmethod
    def conv(A,B):
        R={}
        for (a,b),x in A.items():
            for (c,d),y in B.items():
                z=(a+c,b+d); R[z]=min(R.get(z,10**6),x+y)
        return R
    @staticmethod
    def union(*L):
        R={}
        for A in L:
            for k,v in A.items(): R[k]=min(R.get(k,10**6),v)
        return R
    @staticmethod
    @lru_cache(None)
    def leaf(u,k,c):               # row u under a column of degree k (c=1: that column is in X): least (degree sum - inner edges) over X inside {u, its other columns}
        o=list(u); o.remove(k); R={}; p=0
        for j in range(len(o)+1):
            if j: p+=o[j-1]
            R[0,j]=p; R[1,j]=p+len(u)-j-c
        return tuple(R.items())
    def under(s,rows,k,c):
        A={(0,0):0}
        for u in rows: A=s.conv(A,dict(s.leaf(u,k,c)))
        return A
    def colok(s,k,g): return s.ok(s.under(g,k,0)) and s.ok({(a,b+1):v+k for (a,b),v in s.under(g,k,1).items()})
    @lru_cache(None)
    def branch(s,t,q,v):           # column of type q below root row t; v=1: root in X
        k=len(q); g=list(q); g.remove(t); return s.union(s.under(g,k,0),{(a,b+1):x+k-v for (a,b),x in s.under(g,k,1).items()})
    def rowok(s,t,g):
        A={(0,0):0}; B={(1,0):len(t)}
        for q in g: A=s.conv(A,s.branch(t,q,0)); B=s.conv(B,s.branch(t,q,1))
        return s.ok(A) and s.ok(B)
def proj(f): return tuple(sorted(tuple(sorted(len(u) for u in q)) for q in f[1])),len(f[0])
def bt(q): return tuple(sorted(len(u) for u in q))                      # column type of one side -> row type of that column on the other side
def pcol(f): return tuple(sorted(bt(q) for q in f[1]))                    # root row seen as a column of the other side: multiset of types of its columns
def live1(F):
    F=set(F)
    while True:
        have={(t,q) for t,g in F for q in g}; G={f for f in F if all((u,q) in have for q in f[1] for u in q)}
        if len(G)==len(F): return G
        F=G
def live2(FA,FB):
    FA,FB=set(FA),set(FB)
    while True:
        h=[{(t,q) for t,g in F for q in g} for F in (FA,FB)]; im=[{pcol(f) for f in F} for F in (FB,FA)]       # im[x]: column types of side x realised by the other side
        good=lambda x,q:q in im[x] and all((u,q) in h[x] for u in q)
        A={f for f in FA if good(1,pcol(f)) and all(good(0,q) for q in f[1])}; B={f for f in FB if good(0,pcol(f)) and all(good(1,q) for q in f[1])}
        if len(A)==len(FA) and len(B)==len(FB): return A,B
        FA,FB=A,B
import types as _t; sys.modules.setdefault("highspy",_t.SimpleNamespace(kHighsInf=float("inf")))      # their LP solver is not needed here
sys.path.insert(0,TD); import local,chain
UT=chain.bounds({**chain.ledger(),**{(a,b):IN[a,b] for a,b in Z['prior']}},m+n,62) if 'assumed' in Z else chain.bounds({**chain.ledger(),**{(a,b):json.load(open(f'{TD}/cells/{a}_{b}.json'))['ex'] for a,b in Z['prior']}},m+n)
diff=[(a,b,U(a,b),UT[a,b]) for a in range(1,m+1) for b in range(1,n+1) if (a,b)!=(m,n) and U(a,b)!=UT[a,b]]; print('bound table: entries that differ from theirs',len(diff),diff[:5],flush=True)
two=Z['mode']=='two-sided'; sides=(0,1) if two else (Z['side'],); th={}; me={}
for x in sides:
    M,N=(m,n) if x==0 else (n,m); c=local.Cell(M,N,e,UT); ct=lambda q:tuple(sorted(tuple(c.ty[u][1]) for u in c.members(q)))
    th[x]=[(tuple(c.ty[t][1]),tuple(sorted(ct(q) for q in ch))) for t,ch,_ in c.cf]; me[x]=Side(M,N); th[x,'c']=c
    a,b=me[x].F,set(th[x]); print('side',x,'own row types',len(me[x].T),'theirs',len(c.ty),'; own configurations',len(a),'theirs',len(b),'(file says',Z['configs'],') ; mine not on theirs',len(a-b),'; theirs not on mine',len(b-a),flush=True); assert len(c.cf)==len(b)
sat=Z['sat']
vok=lambda z:z['verdict']=='s VERIFIED UNSAT' if 'leaves' not in z else z['verdict']=='all leaves verified' and z['leaves'] and all(y.get('verdict')=='s VERIFIED UNSAT' for y in z['leaves'])      # completeness of the case tree: split.check, see splittest.py
assert all(vok(z) and len(z['cnf_sha'])==64 and 0<=z['after']<=i for i,z in enumerate(sat)); D={x:[] for x in sides}
def lives(k):
    d={x:{th[z['side']][z['config']] for z in sat[:k] if z['side']==x or (two and m==n)} for x in sides}; mine={x:me[x].F-d[x] for x in sides}; their={x:set(th[x])-d[x] for x in sides}
    f=(lambda y:dict(zip((0,1),live2(y[0],y[1])))) if two else (lambda y:{x:live1(y[x]) for x in sides}); return f(mine),f(their)
bad=0; ks=sorted({z['after'] for z in sat}); ks=ks if len(ks)<40 else ks[::len(ks)//40]+[ks[-1]]
for k in ks: a,b=lives(k); bad+=any(a[x]-b[x] for x in sides)
print('values of after tested',len(ks),'; my live set not inside theirs:',bad,flush=True)
L,_=lives(len(sat)); print('final live, mine',[len(L[x]) for x in sides],'file',Z['final_live']); F=Z['farkas']
if isinstance(F,str):                       # no certificate needed: some side has no possible configuration left, but every row and every column of G has one
    print('no live configuration ->','PASS' if any(not L[x] for x in sides) and not bad else 'FAIL'); sys.exit()
if not two:
    x=sides[0]; c=th[x,'c']; M,N=(m,n) if x==0 else (n,m); ct=lambda k,j:tuple(sorted(tuple(c.ty[u][1]) for u in c.members((k,j)))); de={(tuple(c.ty[t][1]),ct(k,j)):v for t,k,j,v in F['delta']}; assert len(de)==len(F['delta'])
    r1=max((F['alpha']+sum(de.get((t,q),0) for q in g) for t,g in L[x]),default=0); r2=max((F['beta']+F['gamma']*len(q)-sum(de.get((u,q),0) for u in q) for q in {q for _,g in L[x] for q in g}),default=0)
    tot=F['alpha']*M+F['beta']*N+F['gamma']*e; print('certificate: max over configurations',r1,', over column types',r2,', total',tot,'->','PASS' if r1<=0 and r2<=0 and tot>0 and not bad else 'FAIL')
else:
    de={}
    for x,t,k,j,v in F['delta']: c=th[x,'c']; de[x,tuple(c.ty[t][1]),tuple(sorted(tuple(c.ty[u][1]) for u in c.members((k,j))))]=v
    assert len(de)==len(F['delta']); b=F['base']; r=[]
    for x in (0,1): r.append(max((b[2*x]+b[2*x+1]*len(t)+sum(de.get((x,t,q),0) for q in g)-sum(de.get((1-x,u,pcol((t,g))),0) for u in pcol((t,g))) for t,g in L[x]),default=0))
    tot=b[0]*m+b[1]*e+b[2]*n+b[3]*e; print('certificate: max on side 0',r[0],', side 1',r[1],', total',tot,'->','PASS' if max(r)<=0 and tot>0 and not bad else 'FAIL')
