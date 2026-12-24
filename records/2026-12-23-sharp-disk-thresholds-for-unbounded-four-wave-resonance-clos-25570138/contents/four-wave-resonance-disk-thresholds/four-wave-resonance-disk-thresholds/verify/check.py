#!/usr/bin/env python3
"""Exact local replay of water-wave claims. No statistical tolerances."""
import json
from pathlib import Path
import subprocess
import sys
from math import comb, isqrt
from fractions import Fraction

if not __debug__:
    raise SystemExit("Assertions required. Refusing optimized Python.")

HERE = Path(__file__).resolve().parent


def run_node(name):
    value = subprocess.check_output(["node", str(HERE / name)], cwd=HERE, text=True)
    return json.loads(value)


def norm(k):
    return k[0] * k[0] + k[1] * k[1]


def orbit(k):
    return tuple(sorted((abs(k[0]), abs(k[1]))))


def scale_match(a, b, c, d):
    # The fourth-root ratios to the first frequency are rational.
    weights = []
    for v in [a, b, c, d]:
        ratio = Fraction(norm(v), norm(a))
        p, q = isqrt(isqrt(ratio.numerator)), isqrt(isqrt(ratio.denominator))
        assert p**4 == ratio.numerator and q**4 == ratio.denominator
        weights.append(Fraction(p, q))
    return weights[0]+weights[1] == weights[2]+weights[3]


def match(a, b, c, d):
    assert all(a[j]+b[j] == c[j]+d[j] for j in range(2)), "momentum"
    if sorted([norm(a), norm(b)]) != sorted([norm(c), norm(d)]):
        assert scale_match(a,b,c,d), "frequency"


def base():
    match((-9,0), (49,0), (20,15), (20,-15))
    match((4,0), (4,0), (9,0), (-1,0))
    assert norm((64,64)) == 8192
    assert norm((880,160)) == 800000
    assert sum((-1)**j*comb(4,j)*(2+j)**3 for j in range(5)) == 0
    print("Base case matched the trident, the collinear quartet and the two disks.")


def replay(rows, cutoff, initial=()):
    known = set(map(orbit,initial))
    for row in rows:
        assert len(row)==8 and all(type(u) is int for u in row)
        a,b,c,d = [tuple(row[j:j+2]) for j in range(0,8,2)]
        match(a,b,c,d)
        for u in (a,b,c):
            assert norm(u)<=cutoff or orbit(u) in known, ("unavailable parent",u,cutoff)
        assert norm(d)>cutoff and orbit(d) not in known
        known.add(orbit(d))
    return known


def arithmetic():
    for n in range(1,250):
        for power in (0,1,2,3):
            assert sum((-1)**j*comb(4,j)*(n+j)**power for j in range(5))==0
        u=2+2*n*n
        v=(u-1,2*n)
        x=norm(v)
        y=x*u**4
        k=u*(u*u-2)
        assert x==u*u-3 and y+4==(x+4)*(u*u-2)**2
        assert y*(y+4)**2==k**4*x*(x+4)**2
        assert k>=u*u and (k-u*u)%2==0
        assert (k+u*u)//2-(k-u*u)//2==u*u
    # Distinct finite marks are disjoint at good primes. Each index
    # represents a mark among 0 and the two nonzero conjugate shifts.
    for j in range(3):
        for k in range(3):
            for l in range(9):
                for r in range(9):
                    if not all(((l if j==0 else 2*l if j==s else 0) -
                                (r if k==0 else 2*r if k==s else 0))%4==0
                               for s in (1,2)):
                        continue
                    assert l+r!=1
                    if l and (not r or j!=k):
                        assert l%2==0
                        if j==0:
                            assert l%4==0


def candidate(mutate=False):
    w=json.loads(subprocess.check_output(
        ["node","--input-type=module","-e",
         "import w from './witness.mjs'; console.log(JSON.stringify(w))"],
        cwd=HERE,text=True))
    # False threshold control asks the same bridge to start one squared
    # unit lower. No changes are made to the witness or to the verifier.
    above=replay(w["bridge"],799999 if mutate else 800000)
    assert all(orbit(v) in above or norm(v)<=800000 for v in w["core"])
    frozen=replay(w["tail"],799999)
    assert len(frozen)==849 and max(map(norm,frozen))==2168541440
    repeated=replay(w["cycle"],0,w["core"])
    assert all(orbit((t*x,t*y)) in repeated for x,y in w["core"] for t in (4,9))
    arithmetic()
    A=run_node('verify-a.mjs')
    B=run_node('verify-b.mjs')
    assert A['geometry']['closureBound']==B['below']['count']==27288
    assert A['gravity']['closed']['tail']==B['gravity']['more']==6420
    assert A['gravity']['tested']==B['gravity']['steps']==1005
    assert A['gravity']['closed']['peak']==B['gravity']['frozenPeak']==2168541440
    assert A['gravity']['cyclePeakSquared']==B['gravity']['peak']==936943605
    assert len(run_node('stress.mjs')['rejected'])==16
    assert A['gravity']['normalizedLower']=='1/37778'
    assert B['gravity']['lower']['chordMax']==3515228290925<2**53
    assert len(w['core'])==20 and len(set(map(orbit,w['core'])))==20
    for data in run_node('verify-depth.mjs').values():
        assert int(data['left'][1])<0<int(data['right'][0])
        assert int(data['polarized'][1])<0 and data['excluded']==28
    subprocess.run(["node","verify-unique-depth.mjs"],cwd=HERE,check=True)
    inverse=run_node('verify-inverse.mjs')
    assert inverse['first']['lower']['paired']==inverse['second']['lower']['matches']==772
    assert inverse['first']['higher']['steps']==inverse['second']['higher']['checked']==288
    assert inverse['caught']==4
    print("Replayed both disk tests, the inward construction, depth enclosures and arithmetic examples.")


if __name__=='__main__':
    if sys.argv[1:]==['--base']:
        base()
    elif sys.argv[1:] in ([],['--mutate']):
        candidate(bool(sys.argv[1:]))
    else:
        raise SystemExit("expected --base, --mutate, or no option")
