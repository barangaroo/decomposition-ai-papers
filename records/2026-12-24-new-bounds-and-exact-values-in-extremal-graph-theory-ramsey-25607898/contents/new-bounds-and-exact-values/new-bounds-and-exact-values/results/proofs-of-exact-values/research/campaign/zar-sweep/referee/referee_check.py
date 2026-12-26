#!/usr/bin/env python3
"""Referee's independent checker, written from METHOD.md. Exact integers. Does not import check.py / sattype.py.
usage: referee_check.py CERTDIR N OUT.json   -> ledger, SAT leaves, dependencies between cells"""
import sys,json,gzip,os,collections
from math import comb
class Reject(Exception): pass
def req(c,m):
    if not c: raise Reject(m)
LED={}; TOUCH=set()
def cap(p,q):
    if min(p,q)<=0: return 0
    key=(min(p,q),max(p,q))
    if key[0]==1: return key[1]
    TOUCH.add(key); return LED[key]                    # KeyError = circular / undefined use
def isint(x): return type(x) is int
def minpairs(tot,cols):                               # least sum C(d,2) with 'cols' nonneg ints of sum tot
    if cols==0: return 0 if tot==0 else 10**9
    q,r=divmod(tot,cols); return (cols-r)*comb(q,2)+r*comb(q+1,2)
def start(p,q):
    a=max(t for t in range(p*q+1) if minpairs(t,q)<=comb(p,2)) if p*q<2000 else None
    b=max(t for t in range(p*q+1) if minpairs(t,p)<=comb(q,2))
    if a is None: a=max(t for t in range(p*q+1) if minpairs(t,q)<=comb(p,2))
    v=[a,b]
    if p>1: v.append(p*cap(p-1,q)//(p-1))
    if q>1: v.append(q*cap(p,q-1)//(q-1))
    return min(v)
def allseq(P,L,e):
    """class form [(k,n)..] descending; choose multiplicities size by size"""
    lim=[0]+[cap(P,j) for j in range(1,L)]+[e]; res=[]
    def rec(k,j,s,pr,acc):
        rc=L-j; rs=e-s
        if rc==0:
            if rs==0: res.append(tuple(acc))
            return
        if k<0 or rs>rc*k or pr+minpairs(rs,rc)>comb(P,2): return
        rec(k-1,j,s,pr,acc)
        for n in range(1,rc+1):
            if s+n*k>lim[j+n] or s+n*k>e or pr+n*comb(k,2)>comb(P,2): break   # each is monotone or a failed prefix
            rec(k-1,j+n,s+n*k,pr+n*comb(k,2),acc+[(k,n)])
    rec(P,0,0,0,[]); return res
def flat(cl): return tuple(k for k,n in cl for _ in range(n))
def rtypes(P,L,e,cl):
    """admissible vectors, in lexicographic order"""
    out=[]; ks=[k for k,_ in cl]; K=len(cl)
    slack=[e-cap(P-1,L-j) for j in range(L+1)]
    def ok(t):
        lens=sorted(k for k,x in zip(ks,t) for _ in range(x)); g=len(lens)
        if g<slack[0]: return False
        for j,k in enumerate(lens,1):
            g+=k-1
            if g<slack[j]: return False
        return True
    def rec(i,t,used):
        if i==K:
            if used<=P-1 and ok(t): out.append(tuple(t))
            return
        k,n=cl[i]
        for x in range(n+1):
            # NB size-0 columns contribute -1 each; a true row has t=0 there, prune only when k>=1 to match row order of check.py
            if k>1 and x*(k-1)>P-1: break
            rec(i+1,t+[x],used+x*(k-1))
    rec(0,[],0); return out
def refute(w,E,I,lo,hi,m):
    rows=E+I; acc=collections.defaultdict(int); rhs=0
    for it in w:
        req(len(it)==2 and isint(it[0]) and isint(it[1]) and 0<=it[0]<len(rows),'bad multiplier '+m)
        i,x=it; req(i<len(E) or x>=0,'negative multiplier on <= '+m)
        co,b=rows[i]; rhs+=x*b
        for v,a in co.items(): acc[v]+=a*x
    low=sum(a*(lo[v] if a>=0 else hi[v]) for v,a in acc.items())
    req(low>rhs,f'not a refutation ({low}<={rhs}) '+m)
def one_side(P,L,e,cl,w,m):
    T=rtypes(P,L,e,cl); K=range(len(cl)); n=[c[1] for c in cl]
    E=[({t:1 for t in T},P)]+[({t:t[i] for t in T},cl[i][0]*n[i]) for i in K]
    I=[({t:comb(t[i],2) for t in T},comb(n[i],2)) for i in K]
    for b in K:
        for a in range(b): I.append(({t:t[a]*t[b] for t in T},n[a]*n[b]))
    refute(w,E,I,{t:0 for t in T},{t:P for t in T},m)
def tosize(t,cl): 
    s=sum(t)
    for j,(k,_) in enumerate(cl):
        if k==s: return j
    return None
def both(M,N,e,cc,rr,fl):
    X=[(t,tosize(t,rr)) for t in rtypes(M,N,e,cc)]; X=[('x',t,j) for t,j in X if j is not None]
    Y=[(u,tosize(u,cc)) for u in rtypes(N,M,e,rr)]; Y=[('y',u,i) for u,i in Y if i is not None]
    I=range(len(cc)); J=range(len(rr)); E=[]; Q=[]
    for j in J: E.append(({x:1 for x in X if x[2]==j},rr[j][1]))
    for i in I: E.append(({y:1 for y in Y if y[2]==i},cc[i][1]))
    for i in I: E.append(({x:x[1][i] for x in X},cc[i][0]*cc[i][1]))
    for j in J: E.append(({y:y[1][j] for y in Y},rr[j][0]*rr[j][1]))
    for i in I:
        for j in J:
            d={x:x[1][i] for x in X if x[2]==j}
            for y in Y:
                if y[2]==i: d[y]=-y[1][j]
            E.append((d,0))
    for S,cl in ((X,cc),(Y,rr)):
        for i in range(len(cl)):
            Q.append(({v:comb(v[1][i],2) for v in S},comb(cl[i][1],2)))
            for j in range(i): Q.append(({v:v[1][i]*v[1][j] for v in S},cl[i][1]*cl[j][1]))
    for ma in range(1,2**len(cc)):
        A=[i for i in I if ma&(1<<i)]; oa=sum(cc[i][0]*cc[i][1] for i in A); na=sum(cc[i][1] for i in A)
        for mb in range(1,2**len(rr)):
            B=[j for j in J if mb&(1<<j)]; ob=sum(rr[j][0]*rr[j][1] for j in B); nb=sum(rr[j][1] for j in B)
            b=cap(nb,na)
            if b<oa and b<ob: Q.append(({x:sum(x[1][i] for i in A) for x in X if x[2] in B},b))
    F=[]
    if fl:
        by=collections.defaultdict(list)
        for x in X:
            for y in Y:
                if x[1][y[2]]>0 and y[1][x[2]]>0: f=('f',x,y); F.append(f); by[x].append(f); by[y].append(f)
        for S,mine,cl_o,cl_s in ((X,2,cc,rr),(Y,1,rr,cc)):
            # S=rows: opposite classes cc (their ones), same-side classes rr (reach)
            for x in S:
                for i,(k,n) in enumerate(cl_o):
                    if x[1][i]:
                        d={f:1 for f in by[x] if f[mine][2]==i}; d[x]=-x[1][i]; E.append((d,0))
                for j,(k,n) in enumerate(cl_s):
                    s=1 if j==x[2] else 0
                    d={f:f[mine][1][j]-s for f in by[x]}; d[x]=s-n; Q.append((d,0))
    lo={v:0 for v in X+Y+F}; hi={v:M for v in X}; hi.update((v,N) for v in Y); hi.update((f,e) for f in F)
    return X,Y,E,Q,lo,hi
def walk(nd,sysm,lo,hi,ctx,m,leaves):
    X,Y,E,Q=sysm; kinds=[k for k in ('w','sat','v') if k in nd]; req(len(kinds)==1,'node kind '+m)
    if kinds==['w']: refute(nd['w'],E,Q,lo,hi,m); return 1
    if kinds==['sat']:
        req(all(lo[v]==hi[v] for v in X+Y),'sat leaf not a point '+m)
        pt={v:lo[v] for v in X+Y}
        # is the point consistent with constraints not involving flows? (otherwise leaf is vacuous; report)
        fits=all(sum(a*pt[v] for v,a in d.items())==b for d,b in E if all(v in pt for v in d)) and all(sum(a*pt[v] for v,a in d.items())<=b for d,b in Q if all(v in pt for v in d))
        xs=[[list(v[1]),pt[v]] for v in X if pt[v]]; ys=[[list(v[1]),pt[v]] for v in Y if pt[v]]
        want={'x'+str(t):k for t,k in xs}; want.update({'y'+str(t):k for t,k in ys}); req(want=={k:v for k,v in nd['sat'].items() if v},'sat label differs from point '+m)
        leaves.append(dict(zip('mnecr',ctx),x=xs,y=ys,fits=fits)); return 1
    kind,t=nd['v']; a=nd['a']; req(isint(a),'branch value '+m); S={'x':X,'y':Y}[kind]
    v=[z for z in S if z[1]==tuple(t)]; req(len(v)==1,'branch variable '+m); v=v[0]
    h=dict(hi); h[v]=min(h[v],a); l=dict(lo); l[v]=max(l[v],a+1)
    return walk(nd['lo'],sysm,lo,h,ctx,m,leaves)+walk(nd['hi'],sysm,l,hi,ctx,m,leaves)
def cell(D,m,n):
    TOUCH.clear(); u=start(m,n); st=collections.Counter(); leaves=[]; fn=f'{D}/{m}_{n}.json.gz'
    if not os.path.exists(fn): LED[m,n]=u; return st,leaves,sorted(TOUCH-{(m,n)}),False
    d=json.load(gzip.open(fn,'rt')); req((d['m'],d['n'])==(m,n),'name')
    for R in d['ref']:
        LED[m,n]=u; req(R['e']==u,'order'); left={}; done=False; ms=f'({m},{n}) e={u}'
        for tag,(P,L) in dict(C=(m,n),R=(n,m)).items():
            if tag in R:
                Z=[]
                for cl in allseq(P,L,u):
                    st['seq']+=1; k=','.join(map(str,flat(cl))); w=R[tag].get(k)
                    if w is None: Z.append(cl)
                    else: one_side(P,L,u,cl,w,ms+' '+tag+k); st['l1']+=1
                left[tag]=Z; done|=not Z
        if not done:
            req(len(left)==2,'one side missing '+ms); P={}
            for p in R['pairs']: P[tuple(p['c']),tuple(p['r'])]=p
            for c in left['C']:
                for r in left['R']:
                    p=P.get((flat(c),flat(r))); req(p is not None,'pair missing '+ms); st['pair']+=1
                    X,Y,E,Q,lo,hi=both(m,n,u,c,r,p['flows'])
                    st['leaf']+=walk(p['tree'],(X,Y,E,Q),lo,hi,(m,n,u,flat(c),flat(r)),ms,leaves)
        u-=1; LED[m,n]=u
    req(u==d['ub'],'final'); LED[m,n]=u; return st,leaves,sorted(TOUCH-{(m,n)}),True
if __name__=='__main__':
    D,N,out=sys.argv[1],int(sys.argv[2]),sys.argv[3]; tot=collections.Counter(); LV=[]; DEP={}; NC=[]
    for n in range(2,N+1):
        for m in range(2,n+1):
            s,l,dep,has=cell(D,m,n); tot+=s; LV+=l; DEP[f'{m},{n}']=[f'{a},{b}' for a,b in dep]
            if not has: NC.append((m,n))
        print(n,dict(tot),len(LV),flush=True)
    json.dump(dict(ledger={f'{a},{b}':v for (a,b),v in LED.items()},leaves=LV,dep=DEP,nocert=NC),open(out,'w'))
    print('REFEREE CHECK PASS; no cert:',NC)
