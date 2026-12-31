"""Exact enumeration, on random small trees whose labels share coordinates, of the inequality for D_z
in the proof of Lemma 10 and of the integral over z. Weights may sum to less than one."""
if not __debug__: raise SystemExit("Refusing -O. Assertions are required.")
import random
from fractions import Fraction as F
from itertools import combinations
rnd=random.Random(1)
class N: pass
def mk(j,s,n,free,mm,wide):
    x=N(); x.ch=[]
    x.leaf=j>s
    if x.leaf: return x
    k=rnd.randint(1,wide if j==1 else 4); ws=[rnd.randint(1,4) for _ in range(k)]
    tot=sum(ws)+rnd.choice([0,0,0,1,2]); 
    for w in ws:
        a=frozenset(rnd.sample(free,min(len(free),rnd.choice([0,1,1,mm[j],mm[j]]))))
        x.ch.append((F(w,tot),a,mk(j+1,s,n,[e for e in free if e not in a],mm,wide)))
    return x
def eta(d,th): return min(F(1),th*d)
def defi(x,th):
    x.d=F(0) if x.leaf else 1-sum(w for w,_,_ in x.ch)+sum(w*eta(defi(b,th),th) for w,_,b in x.ch)
    return x.d
def spread_ok(x,sg):
    if x.leaf: return True
    Js={J for _,a,_ in x.ch for r in range(1,len(a)+1) for J in combinations(sorted(a),r)}
    return all(sum(w for w,a,_ in x.ch if set(J)<=a)<=sg**len(J) for J in Js) and all(spread_ok(b,sg) for *_,b in x.ch)
def red(x,j,W,mm,th):                       # output node (index j>=2)
    y=N(); y.leaf=x.leaf; y.ch=[]
    if x.leaf: y.d=F(0); return y
    out=[red(b,j+1,W,mm,th) for *_,b in x.ch]; got={}; g=1-sum(w for w,*_ in x.ch)
    for w,ac,_ in x.ch:
        ad=[(out[i].d,i) for i,(_,ab,_) in enumerate(x.ch) if ab<=(W|ac) and len(ab-W)<=mm[j-1]]
        G,i=min(ad) if ad else (F(1),-1)
        e=eta(G,th); g+=w*e
        if e<1: got[i]=got.get(i,0)+w
    y.ch=[(w,x.ch[i][1]-W,out[i]) for i,w in got.items()]; y.d=g
    return y
def paths(x):
    if x.leaf: return [frozenset()]
    return [a|p for _,a,b in x.ch for p in paths(b)]
def nodes(x,j):
    yield x,j
    for *_,b in x.ch: yield from nodes(b,j+1)
TRIALS=4000
cnt=0;best=0;mutA=0;
for trial in range(TRIALS):
    n=rnd.choice([4,5,6]); s=rnd.choice([1,2,3]); mm=[0]+sorted(rnd.choice([1,2,3]) for _ in range(4))
    th=rnd.choice([1,2,5]); x=mk(2,s+1,n,list(range(n)),mm,6)
    if x.leaf or not x.ch: continue
    defi(x,th); rho=F(rnd.randint(1,19),20); k=mm[1]
    Ws=[frozenset(i for i in range(n) if q>>i&1) for q in range(1<<n)]
    pr=[rho**len(W)*(1-rho)**(n-len(W)) for W in Ws]
    gb=[[red(b,3,W,mm,th).d for W in Ws] for *_,b in x.ch]
    m=len(x.ch); lab=[a for _,a,_ in x.ch]; nu=[w for w,*_ in x.ch]; ac=[eta(b.d,th) for *_,b in x.ch]
    G=[[min([eta(gb[b][q],th) for b in range(m) if lab[b]<=(W|lab[c]) and len(lab[b]-W)<=k] or [F(1)]) for q,W in enumerate(Ws)] for c in range(m)]
    tot=F(0); pts=sorted({F(0),F(1)}|set(ac)|{v for g in G for v in g}|{eta(v,th) for g in gb for v in g})
    for z,z2 in zip(pts,pts[1:]):
        S=[c for c in range(m) if ac[c]<=z]
        PF={c:sum(p for p,v in zip(pr,G[c]) if v>z) for c in S}; PV={b:sum(p for p,v in zip(pr,gb[b]) if eta(v,th)>z) for b in S}
        D=sum(nu[c]*PF[c] for c in S); tot+=D*(z2-z); hi=lo=F(0)
        for b in S:
            for c in S:
                r=len(lab[b]&lab[c]); w=nu[b]*nu[c]/rho**r
                if r>k: hi+=w*PF[c]
                else: lo+=w*PV[b]
        assert D*D<=hi+lo,("SHARP",D,hi,lo); mutA+=D*D>lo
        if D: cnt+=1; best=max(best,float(D*D/(hi+lo)))
    # layer cake identity
    assert tot==sum(nu[c]*sum(p*max(F(0),v-ac[c]) for p,v in zip(pr,G[c])) for c in range(m))
assert mutA>0 and cnt>0
print("tree_test:",TRIALS,"trials; levels with D_z>0:",cnt,"largest D_z^2/bound",best,"; dropping the r>k part is refuted",mutA,"times")
