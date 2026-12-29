if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from collections import Counter
from itertools import product, combinations_with_replacement
from fractions import Fraction
from math import prod, factorial
from pathlib import Path
import json, gzip
import numpy as np
P=Path(__file__).resolve().parent
early=json.loads(gzip.decompress((P/'free-duals.json.gz').read_bytes()))
late=json.loads((P/'hist-duals.json').read_text())
assert (len(early),len(late))==(545,3)
rows={tuple(map(int,r['case'].split('-'))):r for r in [*early,*late]}
assert len(rows)==548
U=np.array(list(product(range(9),repeat=2)))
rank=np.array([9,1])
ray=np.minimum(U@rank,(-U%9)@rank)
gl=np.array([[[a,b],[c,d]] for a,b,c,d in product(range(9),repeat=4) if (a*d-b*c)%3])
assert len(gl)==3888
actions=ray[((gl@U.T)%9).transpose((0,2,1))@rank]
rays=sorted(set(map(int,ray)))
assert len(rays)==41
census=Counter();mass=Counter();seen=set();ids=set()
for chart in combinations_with_replacement(rays,3):
    if chart in seen:continue
    codes=(1,9)+chart
    matrix=U[np.array(codes)]
    admissible=not np.any(np.isin((U[1:]@matrix.T)%9,[0,1,8]).all(axis=1))
    glob=np.unique(np.sort(actions[:,codes],axis=1),axis=0)
    equivalents=set()
    for v in glob:
        if 1 in v and 9 in v:
            a=list(v);a.remove(1);a.remove(9);equivalents.add(tuple(a))
    assert equivalents and not seen&equivalents
    seen.update(equivalents)
    certs=equivalents&rows.keys()
    assert len(certs)==int(admissible)
    ids.update(certs)
    census[admissible]+=1
    lab=len(glob)*factorial(5)*2**(5-codes.count(0))//prod(factorial(v) for v in Counter(codes).values())
    assert lab%len(gl)==0
    mass[admissible]+=lab//len(gl)
assert len(seen)==12341 and rows.keys()==ids
assert mass[1]+mass[0]==3**6*((243-1)*(243-3)//((9-1)*(9-3)))
print('Partition of',len(seen),'charts, orbit classes',census,'and labelled masses',mass,flush=True)

# Exact coefficients 1,t,t^2 of -2*cos(2*pi*k/9).  t^3-3t+1=0.
poly=np.array([[-2,0,0],[0,-1,0],[2,0,-1],[1,0,0],[-2,1,1],[-2,1,1],[1,0,0],[2,0,-1],[0,-1,0]],dtype=np.int64)
S=1<<90
lo,hi=S,2*S
def signnum(x): return x**3-3*x*S**2+S**3
assert signnum(lo)<0<signnum(hi)
while hi-lo>1:
    mid=(lo+hi)//2
    if signnum(mid)>0: hi=mid
    else: lo=mid
def positive(a,b,c):
    return a*S*S + min(b*lo,b*hi)*S + min(c*lo*lo,c*hi*hi) >= 0

# Group points are deliberately encoded least significant coordinate first.
points=np.array(list(product(range(9),repeat=3)))[:,::-1];base=np.array([1,9,81]); neg=(-points%9)@base
dom=np.array(list(product(range(9),repeat=5)),dtype=np.int16)
steps=np.array(list(product((-1,0,1),repeat=5)))
binary=np.array(list(product((0,1),repeat=5)))
recorded={tuple(map(int,line.split())) for line in (P/'histogram-facets.txt').read_text().splitlines()}
assert len(recorded)==968
def dual(row):
    mod=row['mod']; assert mod==[9]*3
    h=np.array(row['matrix'],dtype=np.int16)
    t=tuple(map(int,row['case'].split('-')))
    basis=np.vstack((np.eye(2,dtype=int),U[list(t)]))
    assert (h@basis%9==0).all()
    # Full map on all 59,049 original vertices. Certify each fibre, kernel, and signed differences independently.
    images=(dom@h.T%9)@base
    assert (np.bincount(images,minlength=729)==81).all()
    assert set(map(tuple,dom[images==0]))==set(map(tuple,(U@basis.T)%9))
    forbidden=set(map(int,((steps@h.T)%9)@base))
    B=binary@h.T%9
    assert len(set(B@base))==32
    assert set(map(int,((B[:,None,:]-B[None,:,:])%9@base).ravel()))==forbidden
    assert sum(np.isin(dom[images==0],[0,1,8]).all(axis=1))==1
    ok=np.array([z for z in range(729) if z not in forbidden and z<neg[z]])
    scale=row['scale']; assert type(scale) is int and scale>0
    budget=0
    cnt=np.zeros(729,dtype=np.int64)
    coefficients=np.zeros((len(ok),3),dtype=np.int64)
    activity=sum(w for key in ('boxes','fourier','sums','facets') for *_,w in row.get(key,[]))
    maxfacet=max((abs(z) for _,f,w in row.get('facets',[]) for z in f),default=1)
    assert (6+maxfacet)*activity+2*scale<2**61
    def verify(q,w):
        assert all(type(z) is int and 0<=z<9 for z in q) and len(q)==3 and type(w) is int and w>0
    for v,w in row['boxes']:
        verify(v,w)
        for x in (B+v)%9@base: cnt[x]+=w
        if 0 not in ((B+v)%9)@base: budget+=19*w
    coefficients[:,0]=cnt[ok]+cnt[neg[ok]]-2*scale
    for v,w in row.get('fourier',[]):
        verify(v,w);assert any(v)
        arg=points[ok]@v%9
        coefficients+=poly[arg]*w
        budget+=w*(19-int(all(i%3==0 for i in v)))
    for v,w in row.get('sums',[]):
        verify(v,w);assert any(i%3 for i in v)
        arg=points[ok]@v%9
        # Trace over three conjugate roots is the Ramanujan sum.
        coefficients[:,0]+=np.select([arg==0,arg%3==0],[-6,3],default=0)*w
        budget+=54*w
    for v,cut,w in row.get('facets',[]):
        verify(v,w);assert any(i%3 for i in v) and tuple(cut) in recorded
        arg=points[ok]@v%9
        coefficients[:,0]+=np.array([0]+cut[:4])[np.minimum(arg,9-arg)]*w
        budget+=cut[4]*w
    assert all(positive(*map(int,vals)) for vals in coefficients),row['case']
    assert budget<19*18*scale
    return 1+Fraction(budget,19*scale)
bounds=[(dual(r),r['case']) for r in early]
print('545 exact conjugate-field duals: maximum',*max(bounds),flush=True)
for r in late: print('histogram dual',r['case'],dual(r),flush=True)
for r in (early[0],late[0]):
    bad=dict(r); bad['fourier']=[]; bad['sums']=[]; bad['facets']=[]
    try: dual(bad)
    except AssertionError: print('rejected mutant',r['case'],flush=True)
    else: raise Exception('accepted mutant')
