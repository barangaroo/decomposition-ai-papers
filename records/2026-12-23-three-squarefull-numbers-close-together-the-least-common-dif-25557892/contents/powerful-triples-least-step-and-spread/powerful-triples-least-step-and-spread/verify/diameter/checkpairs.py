"""Direct identities for six offset patterns, including all 70 upper-neighbor labels."""
if not __debug__:
    raise SystemExit('Assertions required')
from pathlib import Path
from math import gcd,isqrt,prod
from collections import Counter
from bounds import positions
from replay import CASES,SPLITS
ROOT=Path(__file__).resolve().parent

def read(file):
    return [tuple(map(int,x.split())) for x in file.read_text().splitlines()]

def coverage(file,kind):
    table={(l,d,h):[] for l,d,h in CASES}
    for row in read(file):
        l,d,h,start,end,split,*counts=row
        assert len(counts)==7 and min(counts)>=0 and split==SPLITS[kind]
        assert 1<=start<=end<=500000
        assert end<split or start>=split
        if end<split:assert not counts[4] and not counts[5]
        if kind=='pairs':assert end<split
        table[l,d,h].append((start,end))
    for (l,d,h),parts in table.items():
        last=0
        for start,end in sorted(parts):
            assert start==last+1
            last=end
        assert (last+1)**6>l**6*2**h

def triples(pts,labels):
    """Only center oddness, positivity and the ordered position are used for this last test."""
    rows={d:(l,k) for l,d,k in CASES}
    z=set()
    for t,s,r,a,b,d,h in pts:
        assert d in rows and h==rows[d][1] and rows[d][0]==(1 if d%2==0 else 2)
        # For N <= d use direct checks, since the underlying enumerator requires N > d.
        starts=list(range(1,d+1))+[n for j,_,n in labels if d==j]
        for n in starts:
            first=n+min(0,a)
            if first<=0 or n%2==0 or first%4!=r:continue
            assert [first,first+s,first+t]==sorted((n+a,n,n+b))
            z.add((first,s,t))
    return sorted(z)
def gen():
    from flint import fmpz
    cert={}
    def pratt(p):
        if p in cert or p==2:return
        qs=sorted(int(q) for q,_ in fmpz(p-1).factor())
        for q in qs:pratt(q)
        for u in range(2,p):
            if pow(u,p-1,p)==1 and all(gcd(pow(u,(p-1)//q,p)-1,p)==1 for q in qs):
                cert[p]=[u]+qs
                return
        raise ArithmeticError(p)
    rows=[]
    for a,s,t in triples(positions(),read(ROOT/'pairs.hits')):
        ok=[(z,int(p)) for z in (a,a+s,a+t) for p,k in fmpz(z).factor() if k==1]
        assert ok,('candidate!',a,s,t)
        z,p=min(ok,key=lambda r:r[1])
        pratt(p)
        rows.append([a,s,t,z,p])
    for name,data in [('tests',rows),('primes',[[p]+qs for p,qs in sorted(cert.items())])]:
        f=ROOT/(name+'.txt')
        x=''.join(' '.join(map(str,row))+'\n' for row in data)
        assert not f.exists() or f.read_text()==x
        f.write_text(x)
def check(root=ROOT):
    pts=positions(root/'positions.txt')
    assert set(CASES)=={(1 if g%2==0 else 2,g,h) for t,s,r,a,b,g,h in pts}
    for name in SPLITS:coverage(root/(name+'.counts'),name)
    labels=read(root/'pairs.hits')
    assert labels==sorted(set(labels))==read(root/'alternate.hits')
    assert len(labels)==70
    for d,b,N in labels:
        assert N>d and N%2 and gcd(N,d)==1 and b>0 and N%b**3==0
        assert N==b*isqrt(N//b)**2
        assert N*b**3<=2**(104 if d%2==0 else 96)
    pr={2}
    for p,u,*q in read(root/'primes.txt'):
        assert p>2 and p not in pr and 1<u<p and q and set(q)<=pr
        assert pow(u,p-1,p)==1
        v=p-1
        for r in q:
            assert v%r==0 and gcd(pow(u,(p-1)//r,p)-1,p)==1
            while v%r==0:v//=r
        assert v==1
        pr.add(p)
    tests=read(root/'tests.txt')
    assert [r[:3] for r in tests]==triples(pts,labels)
    for a,s,t,x,p in tests:
        assert x in (a,a+s,a+t) and p in pr and x%p==0 and x%(p*p)
    assert (4,8,9)==(2**2,2**3,3**2) and 9-4==5
    return len(tests),len(pr)-1

if __name__=='__main__':
    import sys
    if sys.argv[1:]==['--make']:gen()
    print('70 matched labels. Triple tests and prime certificates beyond 2',*check())
