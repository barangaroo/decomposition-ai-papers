"""Independent finite checks on the multi-prime criterion and its lifts."""
from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Verification requires assertions. Rerun without -O.")

sys.path.insert(0,str(Path(__file__).resolve().parent))
from stress import rational_dimension


def powers(n):
    """The full primary factors of n."""
    factors = []
    t = 2
    while t*t<=n:
        if n%t==0:
            x = 1
            while n%t==0:
                x *= t
                n //= t
            factors.append(x)
        t += 1
    if n>1:
        factors.append(n)
    return factors


def binary():
    possible = []
    cases = 0
    for g in range(2,201):
        for b in (1,2):
            D = g**b
            # Enumerate all possible positive determinant-one diagonal pairs
            # within the norm window. The smaller entry is in [D/2,D].
            first = []
            for x in range((D+1)//2,D+1):
                y,m = divmod(D*D,x)
                if m:
                    continue
                # Smith entries for the order-two matrix are h and D^2/h.
                # Exactly one generator mod D^2 requires h=1.
                h = gcd(x,y)
                if D*D//h % (D*D):
                    continue
                e = Fraction((x-D)**2+(y-D)**2,2*D*D)
                if 16*e<=1:
                    first.append(e)
            # Generate prime-power assignments by subset selection instead.
            second = []
            primes = powers(g)
            for k in range(len(primes)+1):
                for active in combinations(primes,k):
                    u = prod(active)
                    v = g//u
                    if u>v:
                        continue
                    e = ((Fraction(u,v)**b-1)**2+(Fraction(v,u)**b-1)**2)/2
                    if 16*e<=1:
                        second.append(e)
            assert sorted(first)==sorted(second)
            cases += 1
            if first:
                possible.append((g,b,min(first)))
    assert min(possible)==(20,1,Fraction(41,800))
    assert (30,1,Fraction(61,1800)) in possible
    assert cases==398
    print(cases,"binary comparisons, first base 20 with squared relative error 41/800")


def crt(values,moduli):
    M = prod(moduli)
    total = 0
    for value,n in zip(values,moduli):
        q = M//n
        total += value*q*pow(q,-1,n)
    x = total%M
    assert all((x-y)%m==0 for y,m in zip(values,moduli))
    return x


def product_example(g,b,q,site_words,alphabets,active,untouched=False):
    # Columns of site_words are the local coordinates of each distinct word.
    size = len(active)
    sites = len(site_words[0])
    D = g**b
    M = g**(b+q)
    r,rem = divmod(size*q,b+q)
    assert not rem
    factors = powers(g)
    moduli = [t**(b+q) for t in factors]
    order = [[i for i,v in enumerate(active) if v%t==0] for t in factors]
    assert all(len(x)==r for x in order)
    # Force different assignment orders in the local decompositions.
    order[0].reverse()
    w = [(g//x)**(b+q) for x in active]
    parts = []
    for pos in range(r):
        term = []
        for site,alpha in enumerate(alphabets):
            term.append([crt([int(site_words[indices[pos]][site]==a)*
                         (w[indices[pos]] if site==0 else 1) for indices in order],moduli)
                         for a in range(alpha)])
        parts.append(term)
    T = {}
    err = 0
    for key in product(*(range(x) for x in alphabets)):
        value = sum(prod(f[j] for f,j in zip(term,key)) for term in parts)
        c = w[site_words.index(key)] if key in site_words else 0
        assert (value-c)%M==0
        err += (D*int(key in site_words)-c)**2
        if value:
            T[key] = value
    assert err==sum((x-D)**2 for x in w)
    if untouched:
        # An extra binary label on sites 0 and 2 crosses only the first cut.
        lifted = {}
        for word,value in T.items():
            for bit in (0,1):
                key = tuple((x,bit) if i in (0,2) else (x,) for i,x in enumerate(word))
                lifted[key] = value
        T = lifted
        cuts = [{0,3},{1,4}]
        targets = [2*r,r]
        N = 2*size
    else:
        cuts = [{i for i in range(sites) if mask>>i & 1} for mask in range(1,1<<(sites-1))]
        targets = [r]*len(cuts)
        N = size
    assert Fraction(err,size*D**2)<=Fraction(1,4*N*N)
    dimensions = []
    for S in cuts:
        mat = {(tuple(v for i,v in enumerate(k) if i in S),
                tuple(v for i,v in enumerate(k) if i not in S)):x for k,x in T.items()}
        dimensions.append(rational_dimension(mat))
    assert dimensions==targets
    return len(dimensions)


def main():
    binary()
    n = 0
    for m in range(4,15):
        for h in (3,4,5):
            n += product_example(m*(m+1),1,1,[(0,)*h,(1,)*h],[2]*h,[m,m+1])
    sides = [35,36,37]
    for b in (1,2):
        g = prod(sides)
        active = [g//x for x in sides] if b==1 else sides
        n += product_example(g,b,3-b,[(i,)*3 for i in range(3)],[3]*3,active)
    n += product_example(420,1,1,[(x,x,x,y,y,y) for x,y in product(range(2),repeat=2)],
                         [2]*6,[20,21,21,20],True)
    assert n==283
    print(n,"exact flattenings of CRT lifts, including two ternary ratios and six sites")


if __name__=="__main__":
    main()
