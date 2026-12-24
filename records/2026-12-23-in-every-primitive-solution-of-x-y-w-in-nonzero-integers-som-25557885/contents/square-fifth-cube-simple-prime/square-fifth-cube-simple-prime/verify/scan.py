"""Counterexample search by Edwards forms. Reuse the independent frame builder from Q.
The exact exclusion proof, including a justification of the range, is separate.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")
from collections import Counter
from hashlib import sha256
import json
from math import gcd,isqrt
from pathlib import Path
import argparse
from flint import fmpz
from joblib import Parallel, delayed
from sympy import primerange
here=Path(__file__).resolve().parent
from cross import polynomial,point,square_cases,frames

def encode(x):
    return json.dumps(x,separators=(',',':'),sort_keys=True).encode()

def digest(x):
    return sha256(encode(x)).hexdigest()

def cached(dest,key,job,*args):
    if dest.is_file():
        data=json.loads(dest.read_bytes())
        if data['key']==key and data['sha256']==digest(data['rows']):
            return data['rows']
    out=job(*args)
    tmp=dest.with_suffix('.partial')
    tmp.write_bytes(encode({'key':key,'sha256':digest(out),'rows':out}))
    tmp.replace(dest)
    return out

def traverse(v,h,M,N):
    P=polynomial(v)
    hits=[]
    count=prim=0
    for n in range(N+1):
        for m in range(-M,M+1):
            if gcd(m,n)!=1:
                continue
            count+=1
            z,y=point(P,m,n)
            if not z or not y or gcd(z,y)>1:
                continue
            A=-z**5-y**3
            assert A>=0 and isqrt(A)**2==A
            if not A:
                continue
            prim+=1
            if max(abs(z)**5,abs(y)**3)<=2**h:
                hits.append([abs(y),m,n,z,y,isqrt(A)])
    return [count,prim,hits]

def witness(ns,small):
    keep=[]
    for n in ns:
        assert n>0
        p=next((p for p in small if n%p==0 and n%(p*p)!=0),None)
        kind='small'
        if p is None:
            if fmpz(n).is_prime()==1:
                kind='prime'
                p=n
            else:
                fac=fmpz(n).factor()
                kind='factor'
                p=next((int(q) for q,e in fac if e==1),None)
                if p is None:
                    print('POTENTIAL EXCEPTION',n,fac,flush=True)
                    keep.append([n,0,'hard'])
                    continue
        assert n%p==0 and n%(p*p)!=0 and fmpz(p).is_prime()==1
        keep.append([n,p,kind])
    return keep

def run(h,workers,work):
    R=work/str(h)
    R.mkdir(parents=True,exist_ok=True)
    L=1
    while 10**12*L**30<=2**h:
        L+=1
    M,N=isqrt(31*L//10),isqrt(1156*L//1000)
    seed=digest([sha256(Path(__file__).read_bytes()).hexdigest(),sha256((here/'cross.py').read_bytes()).hexdigest(),h,M,N])
    print('range',h,L,M,N,flush=True)
    with Parallel(n_jobs=workers,backend='loky') as pool:
        def generate():
            vals=pool(delayed(frames)(z) for z in [0,*square_cases()])
            return sorted({v for r in vals for v in r[3]})
        rows=cached(R/'forms.json',seed,generate)
        assert digest(rows)==json.loads((here/'frames-Q.json').read_text())['digest']
        data=pool(delayed(cached)(R/f'points-{i}.json',digest([seed,v]),traverse,v,h,M,N) for i,v in enumerate(rows))
        values=sorted({t[0] for r in data for t in r[2]})
        print('values',len(values),'points',sum(r[0] for r in data),flush=True)
        small=list(primerange(2,1000))
        batches=[values[i::512] for i in range(512)]
        vals=pool(delayed(cached)(R/f'witness-{i}.json',digest([seed,ns]),witness,ns,small) for i,ns in enumerate(batches))
    test=sorted(x for b in vals for x in b)
    assert [row[0] for row in test]==values
    hard={n for n,p,kind in test if kind=='hard'}
    for i,r in enumerate(data):
        for t in r[2]:
            if t[0] in hard:
                print('check',i,t,flush=True)
    out=dict(bits=h,N_bound=L,M=M,N=N,frames=len(rows),raw=sum(r[0] for r in data),
        primitive=sum(r[1] for r in data),in_range=sum(len(r[2]) for r in data),distinct=len(test),
        types=dict(Counter(x[2] for x in test)),height_hash=digest(values),witness_hash=digest([(n,p) for n,p,k in test]))
    (R/'counts.json').write_bytes(encode(out)+b'\n')
    print(encode(out).decode())
    assert not hard

if __name__=='__main__':
    cmd=argparse.ArgumentParser()
    cmd.add_argument('bits',type=int)
    cmd.add_argument('--workers',type=int,default=16)
    cmd.add_argument('--work',type=Path,default=here/'work')
    args=cmd.parse_args()
    run(args.bits,args.workers,args.work)
