"""Adversarial checks for the relative-frame and finite arguments."""
if not __debug__:
    raise SystemExit('Assertions required')
import sys,subprocess,shutil
from pathlib import Path
from fractions import Fraction as F
from tempfile import TemporaryDirectory
from math import isqrt,gcd
from bounds import positions,frequencies,value
from independent import main as second
from checkpairs import check
from replay import ROOT,CASES,compile_source

def anchors():
    count=0
    for p,D in [(2,F(3,2)),(3,F(1)),(3,F(4,3)),(3,F(1,2))]:
        for a,b,orders in frequencies(p):
            for i,k in enumerate(orders):
                if k!=2:continue
                l=value(p,orders,i,F(0))
                r=value(p,orders,i,D)
                assert l==0
                for j in range(31):
                    assert value(p,orders,i,D*j/30)>=r*j/30
                    count+=1
    assert count>300
    # Double-check all local congruences, with prime powers on the leftmost term.
    pts=positions()
    for t,s,r,a,b,g,h in pts:
        for N in range(1,2*36*8,2):
            if N+min(a,0)<=0:continue
            if any(x%4==2 or x%9 in (3,6) for x in (N+a,N+b,N)):continue
            if (N+min(a,0))%4!=r:continue
            assert gcd(N,g)==1
            if b-a==3:assert ((2*N+a+b)*(a+b))%3!=0
            else:assert N%3
            if b-a==4:assert (N+a)%4==(N+b)%4==0
    print('Defect interpolation and small-prime tests',count)

def mutations(q):
    files=['pairs.counts','alternate.counts','pairs.hits','alternate.hits','positions.txt','tests.txt','primes.txt']
    for f in files:shutil.copyfile(ROOT/f,q/f)
    k=0
    for f in files:
        p=q/f
        s=p.read_text()
        p.write_text(s.split('\n',1)[1])
        try:check(q)
        except (AssertionError,KeyError):k+=1
        p.write_text(s)
    p=q/'tests.txt';s=p.read_text();p.write_text(s.replace('1 2 3 3 3','1 2 3 3 2'))
    try:check(q)
    except AssertionError:k+=1
    assert k==8
    for f in ['stress.py','checkpairs.py','independent.py','bounds.py','replay.py','input/cutoff.py']:
        err=subprocess.run([sys.executable,'-O',ROOT/f],capture_output=True)
        assert err.returncode and b'assertions required' in err.stderr.lower()
    print('Eight corrupted tables and six optimized runs refused')
def pilot():
    f=2**28
    terms={a*a*b**3 for b in range(1,1+isqrt(f)) for a in range(1,isqrt(f//b**3)+1)}
    def sqfree_part(n):
        m=n
        w=2
        while w*w<=m:
            while m%(w*w)==0:m//=w*w
            w+=1
        return m
    nums=set()
    for l,d,h in CASES:
        upper=terms|{l*j for j in terms}
        for n in terms:
            if n<=d or not n%2 or gcd(n,d)>1 or (n+d) not in upper:continue
            b=sqfree_part(n)
            if n*b**3<=f:nums.add((d,b,n))
    for name in ['pairs','alternate']:
        exe=compile_source(name)
        for split in ([500001] if name=='pairs' else [1,14336]):
            hits=set()
            for l,d,h in CASES:
                result=subprocess.check_output([str(exe),str(l),str(d),'28','1','128',str(split)],text=True)
                for item in result.splitlines()[:-1]:
                    b,n=map(int,item.split()[1:])
                    if n%2:hits.add((d,b,n))
            assert hits==nums
    assert any((n-d) not in terms for d,b,n in nums)
    print('Small upper-neighbor lists agree',len(nums))
if __name__=='__main__':
    with TemporaryDirectory() as td:mutations(Path(td))
    second()
    anchors()
    pilot()
