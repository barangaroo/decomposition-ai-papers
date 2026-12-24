"""Integer checker for fixed-size Fourier/box duals on a quotient (library: check_dual)."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
D = 10**12


def cosine_upper():
    # Upper endpoints for cos(2 pi j / 9), ordered by j. Isolate all three
    # roots of 8x^3 - 6x + 1 using sign changes on disjoint intervals.
    u = (D,766044443119,173648177667,-D//2,-939692620785)
    cube = lambda x: 8*x**3 - 6*x*D**2 + D**3
    for i in (1,2,4):
        assert cube(u[i]-1)*cube(u[i])<0
    assert u[4]<-D//2<u[2]-1<u[2]<D//2<u[1]-1
    return tuple(u[min(j,9-j)] for j in range(9))


def check(row):
    name = row['case']
    mod = tuple(row['mod'])
    mat = row['matrix']
    assert mod in ((9,9,9),(9,9,3,3))
    assert mat[:2] == [[1,2,4,0,0],[0,0,0,1,2]]
    assert len(mat)==len(mod) and all(len(r)==5 for r in mat)
    def phi(v):
        return tuple(sum(x*y for x,y in zip(r,v))%m for r,m in zip(mat,mod))
    def add(x,y):
        return tuple((a+b)%m for a,b,m in zip(x,y,mod))
    def negative(x):
        return tuple(-a%m for a,m in zip(x,mod))
    # Enumerate the actual 81 symmetries acting on free coordinates x2,x3,x5.
    zero = (0,)*len(mod)
    domain = product(range(9),repeat=3)
    kernel = frozenset((b,c,e) for b,c,e in domain
                       if phi(((-2*b-4*c)%9,b,c,(-2*e)%9,e)) == zero)
    assert len(kernel)==81
    group = set(product(*(range(m) for m in mod)))
    assert len(group)==9**5//len(kernel)==729
    steps = set(phi(t) for t in product((-1,0,1),repeat=5))
    assert all(phi(t)!=zero for t in product((-1,0,1),repeat=5) if any(t))
    seed = {x for x in group if x[0]==0 and x[1] in (0,4)}
    assert len(seed)==18
    assert all(add(x,negative(y)) not in steps for x in seed for y in seed if x!=y)
    box = {phi(t) for t in product((0,1),repeat=5)}
    assert len(box)==32 and {add(x,negative(y)) for x in box for y in box}==steps

    return kernel,check_dual(row,group,steps,box)


def check_dual(row,group,steps,box):
    """Check weighted Fourier and clique rows for any exponent-nine quotient."""
    name=row['case']
    mod=tuple(row['mod'])
    zero=(0,)*len(mod)
    def add(x,y):
        return tuple((a+b)%m for a,b,m in zip(x,y,mod))
    def negative(x):
        return tuple(-a%m for a,m in zip(x,mod))
    scale = row['scale']
    assert type(scale) is int and scale>0
    numerator = 19*scale
    coeff = Counter()
    for p,w in row['fourier']:
        p=tuple(p)
        assert p in group-{zero} and type(w) is int and w>0
        coeff[p]+=w
        order3=all((3*x)%m==0 for x,m in zip(p,mod))
        numerator+=(18 if order3 else 19)*w
    for p,w in row['sums']:
        p=tuple(p)
        assert p in group and type(w) is int and w>0
        assert any((3*x)%m for x,m in zip(p,mod))
        for k in (1,2,4):
            coeff[tuple(k*x%m for x,m in zip(p,mod))]+=w
        numerator+=54*w
    mass = Counter()
    for t,w in row['boxes']:
        t=tuple(t)
        assert t in group and type(w) is int and w>0
        translate={add(t,x) for x in box}
        if zero not in translate: numerator+=19*w
        for x in translate: mass[x]+=w

    upper = cosine_upper()
    terms = [(tuple(x*(9//m) for x,m in zip(p,mod)),w) for p,w in coeff.items()]
    for q in group-steps:
        lo=(mass[q]+mass[negative(q)])*D
        for freq,w in terms:
            dot=sum(x*y for x,y in zip(q,freq))%9
            lo-=2*w*upper[dot]
        assert lo>=2*scale*D, (name,q,lo-2*scale*D)
    assert numerator < 19**2*scale, (name,numerator)
    return Fraction(numerator,19*scale)


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    kernels=set()
    bounds=[]
    types=Counter()
    maybe_boxes=Counter()
    for path in sorted((HERE/'anchored').glob('*.json')):
        row=json.loads(path.read_text())
        assert path.stem==row['case']
        kernel,bound=check(row)
        assert kernel not in kernels
        kernels.add(kernel)
        typ=tuple(row['mod'])
        types[typ]+=1
        maybe_boxes[(typ,bool(row['boxes']))]+=1
        bounds.append((bound,path.stem))
    assert types == {(9,9,9):117,(9,9,3,3):13}
    bound,name=max(bounds)
    print(f'Checked {len(kernels)} distinct kernels. Sizes: 18 quotient labels, 1458 lifted words for every kernel.')
    print(f'Largest certified conditional upper: {bound} in {name} ({float(bound):.9f}).')
    print('Certificates with or without a translated clique:',dict(maybe_boxes))


if __name__ == '__main__':
    raise SystemExit('library module: imported by replay_elementary.py (and through it by replay_mixed.py)')
