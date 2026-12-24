"""Build Pratt certificates for the lower neighbors. Does not certify search coverage."""
if not __debug__:
    raise SystemExit('Assertions required')
from pathlib import Path
from flint import fmpz
from math import gcd
from functools import cache

ROOT=Path(__file__).resolve().parent
@cache
def factors(x):
    return {int(p):int(e) for p,e in fmpz(x).factor()}

def pratt(p,cert):
    if p in cert or p==2:return
    rr=sorted(factors(p-1))
    for r in rr:
        assert r<p
        pratt(r,cert)
    for a in range(2,p):
        if all(gcd(pow(a,(p-1)//r,p)-1,p)==1 for r in rr):
            assert pow(a,p-1,p)==1
            cert[p]=[a]+rr
            return
    raise ArithmeticError(p)

def gen():
    data=[]
    cert={}
    for line in (ROOT/'pairs.hits').read_text().splitlines():
        l,d,b,n=map(int,line.split())
        assert all(e>=2 or p==l for p,e in factors(n).items())
        assert all(e>=2 or p==l for p,e in factors(n+d).items()),(l,d,b,n,factors(n+d))
        simple=[p for p,e in factors(n-d).items() if p!=l and e==1]
        if not simple:
            assert (l,d,b,n)==(1,24,1,25),('candidate!',l,d,b,n,factors(n-d))
            continue
        p=min(simple)
        pratt(p,cert)
        data.append([l,d,b,n,p])
    for name,rows in [('obstructions',data),('primes',[[p]+v for p,v in sorted(cert.items())])]:
        out=ROOT/(name+'.txt')
        txt=''.join(' '.join(map(str,r))+'\n' for r in rows)
        assert not out.exists() or out.read_text()==txt
        out.write_text(txt)
    print(len(data),'lower-neighbor obstructions,',len(cert),'prime certificates beyond 2, max prime',max(cert))
if __name__=='__main__':gen()
