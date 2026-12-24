"""Check the coverage, the two label lists and the arithmetic of each exclusion."""
if not __debug__:
    raise SystemExit("Assertions required")
from pathlib import Path
from math import gcd,isqrt,prod
from margins import cases
ROOT=Path(__file__).resolve().parent
SWITCH=131072
def read(file):
    return [tuple(map(int,x.split())) for x in file.read_text().splitlines()]

def coverage(rows,name):
    short=name in ('pairs','alternate')
    counts={d:0 for d in range(2,6)}
    index={d:1 if short else SWITCH for d in counts}
    for item in rows:
        if short:
            l,d,h,first,last,stop,*c=item
            assert l==1+d%2 and stop==SWITCH and len(c)==7 and min(c)>=0
            assert c[4]==c[5]==0 and last<SWITCH
        else:
            first,last,d,h,n,g,k=item
            assert n>=g>=k==0
            counts[d]+=n
        assert h==(135 if d in (2,3) else 121)
        assert first==index[d] and last>=first
        index[d]=last+1
    for d,j in index.items():
        if short:assert j==SWITCH
        else:
            assert j==1<<(23 if d in (2,3) else 21)
            assert j**6>2**(135 if d in (2,3) else 121)
    return counts
def triples(data,labels):
    possibilities=set()
    for s,r,i,a,b,g,f in data:
        for n in list(range(1,g+1))+[n for d,k,n in labels if d==g]:
            x=n-i
            if x<1 or x%4!=r:continue
            assert sorted((n,n+a,n+b))==[x,x+s,x+5]
            possibilities.add((x,s))
    assert (4,4) in possibilities
    return sorted(possibilities)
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
    for x,s in triples(cases(),read(ROOT/'pairs.hits')):
        if (x,s)==(4,4):continue
        ok=[(z,int(p)) for z in (x,x+s,x+5) for p,k in fmpz(z).factor() if k==1]
        assert ok,('candidate!',x,s)
        z,p=min(ok,key=lambda r:r[1])
        pratt(p)
        rows.append([x,s,z,p])
    for name,data in [('tests',rows),('primes',[[p]+qs for p,qs in sorted(cert.items())])]:
        f=ROOT/(name+'.txt')
        x=''.join(' '.join(map(str,row))+'\n' for row in data)
        assert not f.exists() or f.read_text()==x
        f.write_text(x)
    print('Excluded triples',len(rows),'Pratt nodes',len(cert))
def check(root=ROOT):
    pts=cases(root/'classes.txt')
    assert {g for s,r,i,a,b,g,f in pts}=={2,3,4,5}
    for name in ('pairs','alternate'):
        coverage(read(root/(name+'.counts')),name)
    c,d=(coverage(read(root/(k+'.counts')),k) for k in ('rough','stepwise'))
    assert c==d=={2:307773835,3:307437349,4:9520008,5:15800493} and sum(c.values())==640531685
    labels=read(root/'pairs.hits')
    assert labels==sorted(set(labels))==read(root/'alternate.hits')
    for d,k,N in labels:
        assert 2<=d<=5 and N>d and gcd(N,d)==1 and 1<=k<SWITCH and N%k**3==0
        assert N==k*isqrt(N//k)**2
        assert N*k**3<=2**(135 if d<=3 else 121)
        if d<=3:assert N*k**2<=2**123 and N<=2**121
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
    assert [a[:2] for a in tests]==[u for u in triples(pts,labels) if u!=(4,4)]
    for x,s,z,p in tests:
        assert z in (x,x+s,x+5) and p in pr and z%p==0 and z%(p*p)
    assert (4,4+4,4+5)==(2**2,2**3,3**2)
    assert (len(labels),len(tests),len(pr)-1)==(75,59,33)
    return len(labels),len(tests),len(pr)-1,c
if __name__=='__main__':
    import sys
    if sys.argv[1:]==['--make']:gen()
    else:print('Labels, exclusions, prime certificates beyond 2, direct tests by gap',*check())
