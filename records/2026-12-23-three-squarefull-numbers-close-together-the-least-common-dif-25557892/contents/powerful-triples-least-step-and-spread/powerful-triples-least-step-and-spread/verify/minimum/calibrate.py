"""Small complete comparison against square-times-cube generation, including d=24."""
if not __debug__:
    raise SystemExit('Assertions required')
from pathlib import Path
from math import gcd,isqrt
from subprocess import check_output
import sys
ROOT=Path(__file__).resolve().parent
def powerful(n):
    r=set()
    v=1
    while v**3<=n:
        for u in range(1,isqrt(n//v**3)+1):
            r.add(u*u*v**3)
        v+=1
    return r
def parts(n):
    b=n
    i=2
    while i*i<=b:
        while b%(i*i)==0:b//=i*i
        i+=1
    return b
def generate(l,D,bits,full):
    ok=full|{l*f for f in full}
    pairs=set(); triples=set()
    for N in ok:
        if N<=D or N>2**bits or N+D not in ok or gcd(N,D)!=1:continue
        if D%2 and l!=2 and N%4:continue
        b=parts(N); b0=b//gcd(b,l)
        if N*b0**3>2**bits:continue
        pairs.add((b,N))
        if N-D in ok:triples.add((b,N))
    return pairs,triples
def run(binfile,l,D,bits,split):
    cmd=[binfile,l,D,bits,1,256,split]
    rows=check_output(list(map(str,cmd)),text=True).splitlines()
    assert rows[-1].split()[:7]==['C']+list(map(str,cmd[1:]))
    assert all(r.startswith('P ') for r in rows[:-1])
    return set(tuple(map(int,r.split()[1:])) for r in rows[:-1])
def tests(binary,bits=24):
    full=powerful(2**bits+24)
    n=t=count=0
    for l in (1,2,3):
        for D in range(1,1+24//l**2):
            pairs,triples=generate(l,D,bits,full)
            n+=len(pairs);t+=len(triples);count+=1
            for split in [16384,1,3]:
                want={(b,N) for b,N in pairs if binary.name=='alternate' or b<split or (b,N) in triples}
                got=run(binary,l,D,bits,split)
                assert got==want,(l,D,split,'missing',sorted(want-got)[:6],'extra',sorted(got-want)[:6])
            if l*l*D<24:assert not triples,(l,D,triples)
            if l==1 and D==24:assert (1,25) in triples
    assert t>=1 and n>0 and count==32
    if bits==24:assert (n,t)==(94,1)
    if bits==32:assert (n,t)==(137,1)
    print(binary.name,count,'small rows, 3 splits,',n,'labeled pairs,',t,'positive controls at 24')
if __name__=='__main__':
    for name in sys.argv[1:]:tests(ROOT.parent/'scratch/binaries'/name)
