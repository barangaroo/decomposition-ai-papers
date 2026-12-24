"""Verify the finite tables and exact lower-neighbor obstructions.
Run both enumerators for completeness. This file checks the outputs and certificates.
"""
if not __debug__:
    raise SystemExit('Assertions required')
from pathlib import Path
from hashlib import sha256
from math import gcd, isqrt
from fractions import Fraction as F
from collections import defaultdict
ROOT=Path(__file__).resolve().parent

def records(f):
    return [tuple(map(int,row.split())) for row in f.read_text().splitlines()]

def rows(f):
    content=f.read_bytes()
    extra=b'1 24 72\n2 6 72\n'
    assert content.endswith(extra)
    assert sha256(content[:-len(extra)]).hexdigest()=='c09a1c2d1bc741c209c1ba510756515195eea82215b5f13f1244d718f6b64ce9'
    values=records(f)
    table={(l,d):k for l,d,k in values}
    assert len(values)==len(table)==32
    assert set(table)=={(l,d) for l in (1,2,3) for d in range(1,25) if d*l*l<=24}
    # d=24, gcd 1,4,8 only, with reduced denominator 24,6,3.
    assert all((l,24//g) in table for l,g in [(1,1),(2,4),(2,8)])
    # ln 2 in (.69,.70), ln 3<1.10 from the atanh series.
    for p,a,b in [(2,69,70),(3,109,110)]:
        y=F(p-1,p+1)
        lo=sum(2*y**j/j for j in range(1,22,2))
        assert F(a,100)<lo<lo+2*y**23/(23*(1-y*y))<F(b,100)
    A=F(1812,100000);T=F(32504,100000)
    assert F(14156,100000)+T*(F(70,100)+F(4,3)*F(110,100))<72*A*F(69,100)
    assert (24*2**19)**2<2**48
    return table

def coverage(file,table,split):
    parts=defaultdict(list)
    for rec in records(file):
        l,d,h,lo,hi,c,n1,n2,n3,n4,n5,n6,n7=rec
        assert table[l,d]==h and c==split and min(rec[6:])>=0
        assert 1<=lo<=hi and hi<=500000
        assert (hi<c or lo>=c)
        if hi<c:assert n5==n6==0
        else:assert n1==n2==n3==n4==0
        parts[l,d].append((lo,hi))
    assert set(table)==set(parts)
    for key,h in table.items():
        l,d=key
        last=0
        for lo,hi in sorted(parts[key]):
            assert lo==last+1
            last=hi
        assert (last+1)**6>2**h*l**6
    return len(records(file))

def pratt(file):
    primes={2}
    for p,a,*q in records(file):
        assert p>2 and p not in primes and 1<a<p and set(q)<=primes
        assert q==sorted(set(q)) and q and max(q)<p
        assert pow(a,p-1,p)==1
        k=p-1
        for v in q:
            assert k%v==0 and gcd(pow(a,(p-1)//v,p)-1,p)==1
            while k%v==0:k//=v
        assert k==1
        primes.add(p)
    return primes

def witnesses(root):
    table=rows(root/'rows.txt')
    p=pratt(root/'primes.txt')
    first=records(root/'pairs.hits')
    assert first==records(root/'alternate.hits')==sorted(set(first))
    assert len(first)==344 and len({(d,n) for _,d,_,n in first})==283
    assert sum(l*l*d<24 for l,d,_,n in first)==339
    exceptional=(1,24,1,25)
    assert exceptional in first
    for l,d,b,n in first:
        assert n>d>0 and b>0 and gcd(n,d)==1
        assert n==b*isqrt(n//b)**2
        assert all(b%(v*v) for v in range(2,isqrt(b)+1))
        c=b//gcd(l,b)
        assert n%(b*c*c)==0 and n*c**3<=2**table[l,d]
        if d%2 and l!=2:assert n%4==0
    obs=records(root/'obstructions.txt')
    assert [r[:-1] for r in obs]==[r for r in first if r!=exceptional]
    for l,d,b,n,q in obs:
        assert q in p and q!=l and (n-d)%q==0 and (n-d)%(q*q)!=0
    assert [25+j*24 for j in (-1,0,1)]==[a*a for a in (1,5,7)]
    return len(first),len(obs),len(p)-1

def main():
    tab=rows(ROOT/'rows.txt')
    a=coverage(ROOT/'pairs.counts',tab,16384)
    b=coverage(ROOT/'alternate.counts',tab,14336)
    assert (a,b)==(444,1368)
    print('32 cases, both partitions complete',a,b)
    n,t,p=witnesses(ROOT)
    assert (n,t,p)==(344,343,205)
    print('Labeled candidates, excluded, Pratt entries beyond 2',n,t,p)
    print('Unique equality case 1 25 49 among the common lists')
if __name__=='__main__':main()
