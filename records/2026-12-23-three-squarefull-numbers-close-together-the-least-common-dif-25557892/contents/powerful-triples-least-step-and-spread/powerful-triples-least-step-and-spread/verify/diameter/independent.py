"""Reciprocal-frequency evaluation by concavity and full factorizations."""
if not __debug__:
    raise SystemExit("Assertions required")
from pathlib import Path
from fractions import Fraction as F
from math import gcd,prod
from sympy import factorint
ROOT=Path(__file__).resolve().parent

# For any chosen double slot the sum is concave in the actual defect e.
# Only e=0 (all zero) and e=delta are needed.
def penalty(p,d):
    jumps=(100,170,485,613,882,968)
    frequencies=sorted(F(100,j) for j in jumps)
    mass=frequencies[-1]-frequencies[0]+frequencies[2]-frequencies[1]+frequencies[4]-frequencies[3]
    cuts={F(1,p),F(1)}
    for y in frequencies:
        while y<1:
            if y>F(1,p):cuts.add(y)
            y*=p
    fee=F(0)
    c=sorted(cuts)
    for a,b in zip(c,c[1:]):
        weights=[]
        t=(a+b)/2
        k=F(1)
        while t>=frequencies[0]:
            w=sum(1 for v in frequencies if t>v)
            weights.append((k,1+(w%2==0)))
            t/=p;k/=p
        best=0
        with_two=False
        for h,j in weights:
            if j==1:continue
            # Use weighted lower coordinate valuation at each other frequency.
            candidate=h*d
            for w,r in weights:
                if h==w:continue
                v=min(w/2,h/2,h*d)
                candidate-=v
                if r==2:candidate+=max(0,w*d-v)
            if not with_two or candidate<best:best=candidate
            with_two=True
        fee+=max(0,best)*(b-a)
    return fee/mass

def powers(x):
    fs=factorint(x)
    assert prod(p**e for p,e in fs.items())==x
    return fs
def inspect_pairs():
    cases=dict()
    for dist in range(3,5):
        for s in range(1,dist):
            if 2*s==dist:continue
            for a in range(4):
                if any((a+t)%4==2 for t in (0,s,dist)):continue
                shift=0 if a%2 else s
                assert (a+shift)%2
                g=2 if dist==3 else dist-shift
                cases[dist,s,a]=(shift,g)
    assert len(cases)==6
    labels=set(tuple(map(int,row.split())) for row in (ROOT/'alternate.hits').read_text().splitlines())
    assert len(labels)==70
    upper={}
    for d,b,n in labels:
        p=powers(n)
        assert n%2 and gcd(n,d)==1 and all(e>=2 for e in p.values())
        assert b==prod(j for j,e in p.items() if e%2)
        assert n*b**3<=2**(104 if d%2==0 else 96)
        q=powers(n+d)
        assert all(e>=2 or j==2 for j,e in q.items())
        upper.setdefault(d,set()).add(n)
    ntest=0
    for (dist,s,a),(shift,g) in cases.items():
        for n in upper[g]|set(range(1,g+1,2)):
            start=n-shift
            if start<=0 or start%4!=a:continue
            ntest+=1
            assert any(1 in powers(start+j).values() for j in (0,s,dist))
    assert ntest==54
    print('Independent reconstruction of 54 exclusions')
def main():
    import bounds
    values=[penalty(2,F(3,2))]+[penalty(3,x) for x in (F(1,2),F(1),F(4,3))]
    assert tuple(values)==bounds.bounds()
    print('Four reciprocal-frequency integrals agree exactly')
    inspect_pairs()
if __name__=='__main__':main()
