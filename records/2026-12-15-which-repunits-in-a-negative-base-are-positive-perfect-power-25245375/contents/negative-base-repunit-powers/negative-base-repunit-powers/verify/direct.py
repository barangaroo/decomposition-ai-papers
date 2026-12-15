"""Independent floor-root exclusion, with no modular sieve."""
if not __debug__:
    raise SystemExit('Assertions required')
from flint import fmpz
from joblib import Parallel, delayed
from pathlib import Path
import sys


def prime(k):
    return k>1 and all(k%j for j in range(2,k))


def part(j, stage):
    counts={}
    for q in range(3,127,2):
        if q==5 or not prime(q):continue
        c=0
        y=11+10*j
        while 81*y < 5*q**4:
            v=fmpz(y)**q
            # Reconstruct the evaluated base from the partition index.
            assert v==fmpz(11+10*(j+16*c))**q, "input progression"
            u=v.isqrt().isqrt()
            assert u**4<=v<(u+1)**4
            # The negative base is -(u+1). Include both signs as a control.
            assert v*(u+2)!=(u+1)**5+1
            assert v*(u-1)!=u**5-1
            c+=1
            y+=160
        counts[q]=c
    if stage:
        file=stage/f'job{j}.tmp'
        file.write_text(''.join(f'{q} {c}\n' for q,c in counts.items()))
        file.replace(file.with_suffix('.txt'))
    return counts


if __name__=='__main__':
    stage=Path(sys.argv[1]) if len(sys.argv)>1 else None
    if stage:stage.mkdir(parents=True,exist_ok=True)
    rows=Parallel(n_jobs=16)(delayed(part)(j,stage) for j in range(16))
    assert all(row.keys()==rows[0].keys() for row in rows)
    totals={q:sum(row[q] for row in rows) for q in rows[0]}
    for q,tot in totals.items():
        assert tot==len(range(11,(5*q**4-1)//81+1,10))
    assert len(totals)==28 and sum(totals.values())==6250352
    print('28 exponents, 6250352 direct fourth roots, no solution at either sign')
