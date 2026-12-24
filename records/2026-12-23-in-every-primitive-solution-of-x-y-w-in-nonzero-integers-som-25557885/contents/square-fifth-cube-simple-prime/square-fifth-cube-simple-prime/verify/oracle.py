"""Generate hint trees for the Lean checker. Every part, including the hint lookup,
is untrusted. The checker accepts only a proved prime of exact order one.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")
from collections import Counter
from pathlib import Path
from math import prod
from hashlib import sha256
import json,argparse
from joblib import Parallel, delayed
from flint import fmpz
from sympy import primerange
from scan import cached,encode,digest,here

small=tuple(primerange(2,1026))
def easy(n):
    for p in small:
        if n%p==0:
            return n%(p*p)!=0
    return False

def lucas(p):
    if p<=2**24:
        return p
    factors=sorted((int(r),int(e)) for r,e in fmpz(p-1).factor())
    assert prod(r**e for r,e in factors)==p-1
    for a in range(2,1024):
        if all(pow(a,(p-1)//r,p)!=1 for r,e in factors):
            assert pow(a,p-1,p)==1
            return [p,a,[lucas(r) for r,e in factors for i in range(e)]]
    raise ValueError(p)

def batch(pairs):
    return [[n,lucas(p)] for n,p in pairs]

def tally(c,t):
    if isinstance(c,int):
        t['small']+=1
    else:
        p,a,f=c
        t['big']+=1
        t['max_base']=max(t['max_base'],a)
        t['powers']+=1+len({x if isinstance(x,int) else x[0] for x in f})
        for u in f:
            tally(u,t)

def build(work):
    d=work/'420'
    R=d/'tree'
    R.mkdir(exist_ok=True)
    facts=json.loads((d/'counts.json').read_bytes())
    vals=sorted(row for f in d.glob('witness*.json') for row in json.loads(f.read_bytes())['rows'])
    assert digest([(n,p) for n,p,_ in vals])==facts['witness_hash']
    use=[(n,p) for n,p,_ in vals if not easy(n)]
    print('hard',len(use),flush=True)
    seed=sha256(Path(__file__).read_bytes()).hexdigest()
    with Parallel(n_jobs=16) as pool:
        ans=pool(delayed(cached)(R/f'{i}.json',digest([seed,b]),batch,b) for i,b in
              ((j,use[j::256]) for j in range(256)))
    out=sorted(row for rows in ans for row in rows)
    assert [n for n,c in out]==[n for n,p in use]
    t=Counter()
    for n,c in out:
        tally(c,t)
    print('counts',t,'bytes',len(encode(out)),digest(out),flush=True)
    (here.parent/'lean'/'primes.json').write_bytes(encode(out)+b'\n')

if __name__=='__main__':
    cmd=argparse.ArgumentParser()
    cmd.add_argument('--work',type=Path,default=here/'work')
    build(cmd.parse_args().work)
