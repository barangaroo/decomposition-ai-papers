"""Exact finite candidates from the cyclotomic norm at length five."""
if not __debug__:
    raise SystemExit("Assertions required")
from pathlib import Path
from joblib import Parallel, delayed
from sympy import primerange
from flint import fmpz
import sys


def sieve(q, stage):
    # A candidate in this progression must be a value of Phi_5(+a) or Phi_5(-a).
    cap=(5*q**4-1)//81
    moduli=list(primerange(3,200))
    masks=[]
    for p in moduli:
        image={(i**4+i**3+i**2+i+1)%p for i in range(p)}
        masks.append([pow(j,q,p) in image for j in range(p)])
    total=survive=0
    for y in range(11,cap+1,10):
        total+=1
        if not all(t[y%p] for p,t in zip(moduli,masks)):
            continue
        survive+=1
        n=fmpz(y)**q
        root=int(n.root(4))
        assert root**4<=n<(root+1)**4
        for x in (root,-root-1):
            assert x**4+x**3+x**2+x+1!=n, (q,y,x)
    assert total==len(range(11,cap+1,10))
    row=(q,total,survive)
    if stage:
        file=stage/f'q{q}.tmp'
        file.write_text(' '.join(map(str,row))+'\n')
        file.replace(file.with_suffix('.txt'))
    return row


if __name__=='__main__':
    stage=Path(sys.argv[1]) if len(sys.argv)>1 else None
    if stage:stage.mkdir(parents=True,exist_ok=True)
    primes=[q for q in primerange(3,127) if q!=5]
    rows=Parallel(n_jobs=16)(delayed(sieve)(q,stage) for q in primes)
    assert [r[0] for r in rows]==primes
    assert len(rows)==28 and sum(r[1] for r in rows)==6250352 and sum(r[2] for r in rows)==0
    print('prime exponents',len(rows),'y values',sum(r[1] for r in rows),'exact roots',sum(r[2] for r in rows))
