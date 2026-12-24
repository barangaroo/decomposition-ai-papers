"""Independent integer traversal of Ed9Spec.Obstruction. Does not use Lean objects.
Execute with joblib and python-flint. The degree-12 charts are from Form.lean.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")
from math import gcd, isqrt, comb
from hashlib import sha256
from pathlib import Path
import json
from joblib import Parallel, delayed
from flint import fmpz

def square_cases():
    # Both signs of z and y are literal. Include x=0. No modular masks.
    for z in range(-768,769):
        if z:
            yield z

def zform(x,y,z):
    return [z,0,y*z,2*x*z,-3*y**2*z,-4*x*y*z,
            35*y**3*z+80*z**6,6*x*y**2*z,
            -7*y**4*z+128*y*z**6,-8*x*y**3*z+640*x*z**6,
            9*y**5*z-2016*y**2*z**6,10*x*y**4*z-5120*x*y*z**6,
            -11*y**6*z+11264*y**3*z**6+102400*z**11]

def yform(b):
    # chart Y at (b^3,-b^2,0), scaled on the second argument by 2.
    w=[0]*13
    w[1]=-2*b**3
    w[6]=-144*64*b**12
    w[11]=20736*2**11*b**21
    return w

D = [comb(12,i)//(7 if i==6 else 1) for i in range(13)]

def recover(v,d,k):
    # Expand F(U+kV,V) in the monomial basis. Demand exact division at every slot.
    a=[]
    for j in range(13):
        c=sum(v[i]*D[i]*comb(12-i,j-i)*k**(j-i) for i in range(j+1))
        t,r=divmod(c,d**j*D[j])
        if r:
            return
        a.append(t)
    return tuple(a)

def polynomial(v):
    # Ordinary coefficients and second partials. Divide by 12*11 only after evaluation.
    f=[t*u for t,u in zip(D,v,strict=True)]
    xx=[(12-i)*(11-i)*f[i] for i in range(11)]
    xy=[(11-i)*(i+1)*f[i+1] for i in range(11)]
    yy=[(i+2)*(i+1)*f[i+2] for i in range(11)]
    return f,xx,xy,yy

def value(f,m,n):
    t=f[0]; s=n
    for i in range(1,len(f)):
        t=t*m+f[i]*s
        s*=n
    return t

def point(P,m,n):
    z,xx,xy,yy=[value(f,m,n) for f in P]
    y,d=divmod(xx*yy-xy**2,132**2)
    assert d==0
    return z,y

def size(P,m,n):
    z,y=point(P,m,n)
    return max(abs(z)**5,abs(y)**3)

def reduced(v):
    if gcd(*v)!=1:
        return False
    P=polynomial(v)
    q=size(P,0,1)
    return size(P,1,0)<=16*q and q<=16*min(size(P,1,1),size(P,-1,1))

def frames(z):
    sq=slots=integral=0
    keep=[]
    if z==0:
        for b in range(1,301):
            w=yform(b)
            for c in range(-b,b+1):
                if 3*c*c%(4*b):
                    continue
                slots+=1
                v=recover(w,-2*b*b,-b*c)
                if v:
                    assert v[:3]==(0,b,c)
                    integral+=1
                    if reduced(v):
                        keep.append(v)
    else:
        zz=-z**5
        for y in range(-90000,90001):
            t=zz-y*y*y
            if t<0:
                continue
            x=isqrt(t)
            if x*x!=t:
                continue
            sq+=1
            w=zform(x,y,z)
            lim=(600+abs(z))//2
            for b in range(-lim,lim+1):
                c,r=divmod(y+b*b,z)
                if r or abs(c)>abs(b)+2*abs(z):
                    continue
                slots+=1
                v=recover(w,z,b)
                if v:
                    assert v[:3]==(z,b,c)
                    integral+=1
                    if reduced(v):
                        keep.append(v)
    return sq,slots,integral,keep

def all_values(v):
    P=polynomial(v)
    count=prims=cubes=0
    first=None
    hits=[]
    for n in range(44):
        for m in range(-71,72):
            if gcd(n,m)!=1:
                continue
            count+=1
            z,y=point(P,m,n)
            if not z or not y or gcd(y,z)!=1:
                continue
            a=-z**5-y**3
            # Strong test of the parametrization on the entire primitive set.
            assert a>=0 and isqrt(a)**2==a, (v,m,n)
            if not a:
                continue
            prims+=1
            t=int(fmpz(abs(y)).root(3))
            assert t**3<=abs(y)<(t+1)**3
            if t**3==abs(y):
                cubes+=1
            if max(abs(z)**5,abs(y)**3)<=2**360:
                hits.append(abs(y))
            if first is None or max(abs(z)**5,abs(y)**3)<first[0]:
                first=max(abs(z)**5,abs(y)**3),m,n,z,y,isqrt(a)
    return count,prims,cubes,first,hits

def certify(ns):
    out=[]
    for n in ns:
        # A prime to the first power suffices. We check only that divisor,
        # not the correctness of a factorization or of a primality guess.
        p=next(int(p) for p,e in fmpz(n).factor() if e==1)
        assert fmpz(p).is_prime()==1 and n%p==0 and n%(p*p)!=0
        out.append((n,p))
    return out

def run(workers=16):
    with Parallel(n_jobs=workers) as pool:
        result=pool(delayed(frames)(z) for z in [0,*square_cases()])
        rows=sorted({v for row in result for v in row[3]})
        assert rows
        stats=pool(delayed(all_values)(v) for v in rows)
        vals=sorted({n for r in stats for n in r[4]})
        assert vals and 1<vals[0]<=vals[-1]<=2**120
        pairs=pool(delayed(certify)(vals[i::128]) for i in range(128))
        pairs=sorted(p for batch in pairs for p in batch)
        assert [row[0] for row in pairs]==vals

    keys=['signed_zy_with_square','chart_slots','integral']
    d={key:sum(r[i] for r in result) for i,key in enumerate(keys)}
    d.update(signed_zy=1536*180001,z_zero_slots=result[0][1],z_zero_retained=len(result[0][3]),
             reduced=sum(len(r[3]) for r in result),distinct=len(rows),
             digest=sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest(),
             pairs=sum(r[0] for r in stats),primitive=sum(r[1] for r in stats),
             cubes=sum(r[2] for r in stats),
             without_cube=list(min(r[3] for r in stats if r[3])),
             in_range=sum(len(r[4]) for r in stats),distinct_hessians=len(vals),
             simple_witnesses=len(pairs),
             hess_hash=sha256(json.dumps(vals,separators=(',',':')).encode()).hexdigest())
    assert d['primitive']>0 and d['cubes']==0
    return d

if __name__=='__main__':
    d=run()
    print(json.dumps(d,sort_keys=True))
