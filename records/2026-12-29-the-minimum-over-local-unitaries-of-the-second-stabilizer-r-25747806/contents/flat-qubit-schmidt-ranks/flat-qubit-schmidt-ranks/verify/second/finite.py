"""Exact finite auxiliaries for the independent flat-spectrum replay (stdlib)."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial
from functools import reduce
from operator import xor
from collections import Counter
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit('Assertions must be enabled')

rows = [
    (3, 19, -49, 63, -33, 7, 10, 0),
    (9, 58, -154, 210, -119, 28, 42, 0),
    (5, 33, -91, 133, -84, 21, 35, 0),
    (2, 16, -56, 105, -84, 21, 42, 0),
    (1, 8, -28, 56, -56, 14, 35, 0),
    (5, 34, -98, 154, -112, 28, 70, 15),
    (1, 8, -28, 54, -48, 12, 36, 9),
    (1, 8, -28, 56, -56, 14, 50, 15),
]


def finite(mutant):
    # Classify planes directly by the xor of the vertices, no parametrization.
    V = frozenset(range(8))
    subsets = [frozenset(x) for n in range(9) for x in combinations(V,n)]
    planes = {S for S in subsets if len(S)==4 and reduce(xor,S)==0}
    bases = {S for S in subsets if len(S)==4 and S not in planes}
    assert len(planes)==14 and len(bases)==56
    assert all(V-S in bases for S in bases)
    words = planes | {V, frozenset()}
    assert words == {frozenset(i for i in V if ((i & a).bit_count()+b)%2)
                     for a,b in product(range(8),range(2))}
    stats = Counter()
    for U,W in product(words,repeat=2):
        D = U ^ W
        if not D or D==V:
            stats['same' if not D else 'complement'] += 1
        else:
            assert D in planes
            R = U & W
            stats[len(R)] += 1
            odd = [h for h in V if h.bit_count()%2 and {i^h for i in D}==V-D]
            assert odd
            if len(R)==2:
                assert all(R | {i^h for i in R} in planes for h in odd)
    assert stats == Counter({'same':16, 'complement':16,0:28,2:168,4:28})
    for D in planes:
        assert sum(len(U-D) for U in words)==sum(len(V-D-U) for U in words)==32

    cpp = Path(__file__).with_name('independent.cpp').read_text()
    table = cpp.split('const Row rows[]={',1)[1].split('};',1)[0]
    assert [tuple(map(int, s.split(','))) for s in re.findall(r'\{([^{}]+)\}',table)] == rows
    if mutant:
        rows[0] = (3,25,*rows[0][2:])
    for S in subsets:
        k = len(S)
        b = sum(P<=S for P in planes)
        if k==5:
            assert b==1
        if k==6:
            assert Counter(len(U&S) for U in planes) == {2:3,3:8,4:3}
            for U in planes:
                required = min(3,len(U&S))
                assert any(F<=S and len(F&U)==required for F in bases)
        wt = comb(k,6)-comb(k,7)+comb(k,8)
        assert wt == [0,0,0,0,0,0,1,6,21][k] and 56*wt <= 21*comb(k,5)
        if k<=4:
            assert 4*(comb(k,2)-comb(k,3)+comb(k,4)) <= 3*k
        for n,a1,a2,a3,a4,K,L,J in rows:
            val = (n-a1*Q(k,8)-a2*Q(comb(k,2),28)-a3*Q(comb(k,3),56)
                   -a4*Q(comb(k,4)-b,56)+K*Q(b,14)-L*Q(comb(k,5),56)
                   +J*Q(comb(k,6),28))
            assert val >= n*(k==0), (S, n, val)
    # Normalize a basis of the chosen labels to the first coordinate vectors.
    triples = [0]*8
    for n in range(1,8):
        for r in range(1,n+1):
            basis = {1<<i for i in range(r)}
            for other in combinations(set(range(1,1<<r))-basis, n-r):
                S = basis | set(other)
                triples[n] = max(triples[n],sum(x^y==z for x,y,z in combinations(S,3)))
    assert triples == [0,0,0,1,1,2,4,7]
    print('Finite cases: 256 word pairs, 28 six-sets, 2048 dual tests, triple maxima',triples)


def counts(n):
    if not n:
        return 0,0
    a = 1 << (n.bit_length()-1)
    b = n-a
    f,g = counts(b)
    return a**4+14*a*g+f, a**3+6*a*b*b+g


def scalar():
    # Independent low-rank calibration: specifying a vertex and its three
    # neighbors makes a unique cube. The other four must be below rank.
    for n in range(1,17):
        f,g = counts(n)
        assert g == sum((a^b^c)<n for a,b,c in product(range(n),repeat=3))
        assert f == sum(max(a^b^c,a^b^d,a^c^d,b^c^d)<n
                        for a,b,c,d in product(range(n),repeat=4))
    gap,i = min((100*counts(i)[0]-43*(i+1)**4,i) for i in range(1024,2048))
    assert gap>0
    # The s >= r/4 exclusion uses monotonicity on every closed cell.
    margin,k = min((Q(counts(n)[0],(n+1)**4)**3-(Q(1,4)+Q(3*(n+1),16384))**4,n)
                   for n in range(1024,2048))
    assert margin > Q(17,1000) and k == 1385
    print('Section 6 mesh: 1024 strict comparisons, smallest margin > 17/1000 in cell',k)
    assert 2*(2*Q('.854')-1)**2 > 1
    J = Q('.91')
    assert Q('.94')**4 > 1-4*J*(1-J)*(2*J-1)**2
    assert Q(counts(3)[0],16) < (2*Q('.94')*J)**4
    assert Q('.455') < Q('.7')**2 and Q('.9')**2 < Q('.94')*J
    assert (1+Q('.41'))**2 < 2
    assert 1/(1+Q('.41')**2) > Q('.854')
    assert 4*Q('.1')/21 < Q('.41')**4
    assert comb(8,2)*Q(7,4)**2 >= 1
    ordinates = [(Q(a),Q(b)) for a,b in
                 [('.9','.94'),('.925','.94'),('.98','.972'),('1','1')]]
    for Y,U in ordinates:
        assert U>=Y**2 and (U-Y**2)**2 >= Q(16,9)**2*Q(21,4)*(1-Y)**3
    assert [(v-u)/(y-x) for (x,u),(y,v) in zip(ordinates,ordinates[1:])] == [0,Q(32,55),Q(7,5)]
    print('Calibration through rank 16, constants and 1024 profile cells. Minimum integer gap',gap,'at',i)


def normalization(mutant=False):
    # Real signed permutations X^x Z^k suffice inside absolute powers.
    # For E=F_R, Tr(E S E T) vanishes unless the two shifts coincide.
    # The surviving row consists up to phase of the Walsh sums of the
    # shift intersection. Every shift occurs d times in the Pauli sum.
    d = 16
    for R in range(1,d+1):
        intersections = [[i for i in range(R) if i^x<R] for x in range(d)]
        rows = [[sum((-1)**((i&k).bit_count()) for i in A) for k in range(d)]
                for A in intersections]
        B = [len(A) for A in intersections]
        G = [Q(sum(a**4 for a in row),d) for row in rows]
        f,g = counts(R)
        assert (sum(G),G[0]) == (f,g)
        for x in range(d):
            assert B[x] == Q(sum((-1)**((x&k).bit_count())*a*a
                                 for k,a in enumerate(rows[0])),d)
            assert G[x]**3 <= B[x]**6*g
        for unit in [1,2,4,8,16]:
            r,D = Q(R,unit),Q(d,unit)
            G0 = Q(g,unit**3)
            assert sum(d*(Q(b,unit))**2 for b in B)/(D*unit**2) == G0
            assert sum(d*v/unit**3 for v in G)/(D*unit**2) == Q(f,unit**4)
            assert G0/(D*unit**2*r**4) == Q(g,R**3)/(d*R)
        P,gamma,q = Q(f,R**4),Q(g,R**3),Q(R,d)
        assert q <= gamma <= 1 and P**3 <= gamma**4
        z = [Q(a*a,R**2) for a in rows[0]]
        assert z[0]==1 and sum(z)==1/q and sum(v*v for v in z)==gamma/q
        six = sum(Q(b,d)**3 for b in B)/(d*q**4)
        assert P <= six == q*q*sum(z[i]*z[j]*z[i^j] for i,j in product(range(d),repeat=2))
        if R==9:
            assert (P,gamma,q)==(Q(1403,2187),Q(187,243),Q(9,16))
            # Nonnegative terms make cubing the comparison with
            # q*gamma + gamma^(1/3)*(gamma-q) reversible.
            assert P > q*gamma and gamma > q
            gap = (P-q*gamma)**3-gamma*(gamma-q)**3
            assert gap == Q(6032847611,2677850419968) > 0
            assert gamma**4-P**3 == Q(906815056,10460353203) > 0
            assert gamma/(d*R) == Q(187,34992) and q*gamma == Q(187,432)
            if mutant:
                assert gap <= 0, 'obsolete normalized estimate rejected at F_9'
            print('F_9 in dimension 16: old cubed comparison fails by',gap,
                  'and corrected margin is',gamma**4-P**3)
    print('All 16 prefixes in dimension 16: (9), row averages at five scales, and (9a)')


def complex_product():
    # Two rank-one qubit projections with rational Bloch vectors. Both
    # Y coefficients are nonzero. Use I,X,Y,Z coded by 0,1,2,3.
    first = [Q(1),Q(3,13),Q(4,13),Q(12,13)]
    second = [Q(1),Q(2,3),Q(2,3),Q(1,3)]
    assert all(sum(c*c for c in v[1:])==1 for v in (first,second))
    def sign(i,j):
        return -1 if i and j and i!=j else 1
    def chi(i,j):
        return sign(i//4,j//4)*sign(i%4,j%4)
    def transposed(v,i):
        return sum(sign(i,k)*c*c*(-1 if k==2 else 1) for k,c in enumerate(v))/2
    labels = range(16)
    z = [(x*y)**2 for x in first for y in second]
    even = [transposed(first,i//4)*transposed(second,i%4) for i in labels]
    for i in labels:
        assert z[i] == sum(chi(i,k)*z[k] for k in labels)/4
        assert even[i] == sum(chi(i,k)*z[k]*(-1)**((k//4==2)+(k%4==2))
                              for k in labels)/4
    # ESE=Tr(ES) E. The purity of vec(E) is the product of the
    # one-register purities. Test odd and even omitted directions.
    q = Q(1,4)
    gamma = sum(t*t for t in z)/4
    P = gamma*gamma
    cubic = sum(z[i]*z[j]*z[i^j] for i,j in product(labels,repeat=2))
    assert P**3 <= gamma**4 and P <= q*q*cubic
    assert sum((b/4)**3 for b in z)/16 == q**6*cubic
    assert 0 <= sum((b/4)**3 for b in even)/16 < q**6*cubic
    Z = 12
    alpha,s = first[3],(1-first[3])/2
    c,mu = s*(1-s),alpha**2
    assert mu == z[Z] == max(z[1:])
    anti = [z[i] for i in labels if chi(i,Z)<0]
    u = sum(anti)
    cap = min(mu,4*c)
    assert 0 < u == 8*c and max(anti)<=cap
    comm = [z[i] for i in labels if i not in (0,Z) and chi(i,Z)>0]
    v = sum(comm)
    # Here X=1-s >= alpha. The clipped vertex (alpha,0) attains M0.
    M = 2*mu
    assert v==3-mu-u and v<=2*M
    assert max(z[i]+z[i^Z] for i in (1,2,3))<=M
    def S(l,m):
        n = l//m
        return n*m*m+(l-n*m)**2
    def A(l):
        return S(l,mu)+2*mu*mu*max(0,l-mu)
    G = max(A(min(v,M))+A(max(0,v-M)),S(v,mu)+2*mu*mu*max(0,v-2*mu))
    assert cubic <= 1+3*(mu**2+G+mu*u*u+(1-mu)*S(u,cap))
    print('Complex two-qubit product: both Bell parities and nonzero anticommuting mass in (9c)')


def compressed_lines():
    # Direct binary triple enumeration for checking the prefix counts.
    lines = []
    for n in range(33):
        count = sum(x^y==z for x,y,z in combinations(range(1,n+1),3))
        b = 1<<((n+1).bit_length()-1)
        assert count == (b-1)*(b-2)//6 + (n+1-b)*(n-b)//2
        lines.append(count)
    assert lines[:8]==[0,0,0,1,1,2,4,7]
    # Label 1 is Z. For four other classes mod Z, enumerate weights in
    # thirds. Work in integer numerators with common denominator 3^3.
    triples = [(i,j,k) for i,j,k in combinations(range(1,10),3) if i^j==k]
    n9b = n9c = 0
    def S(l,m):
        a,b = divmod(l,m)
        return a*m*m+b*b
    for mu in range(1,4):
        def A(l):
            return 3*S(l,mu)+2*mu*mu*max(0,l-mu)
        for rest in product(range(mu+1),repeat=8):
            z = (0,mu,*rest)
            V = sum(a*a for a in z)
            T = sum(z[i]*z[j]*z[k] for i,j,k in triples)
            h = sum(z)
            for m in range(mu,4):
                N,w = divmod(h,m)
                assert m*V+2*T <= m*S(h,m)+2*m*m*(m*lines[N]+w*(lines[N+1]-lines[N]))
                n9b += 1
            v = h-mu
            pair = max(z[i]+z[i+1] for i in (2,4,6,8))
            for M in range(max(mu,pair,(v+1)//2),2*mu+1):
                G = max(A(min(v,M))+A(max(0,v-M)),3*S(v,mu)+2*mu*mu*max(0,v-2*mu))
                assert 3*(V-mu*mu)+2*T <= G
                n9c += 1
    assert n9b > 0 and n9c > 0
    print('33 prefix line counts and rational weight tests: (9b)',n9b,'(9c) commuting part',n9c)


def identity(deg,func):
    # An exact zero test by unisolvent evaluation, with explicit degree bound.
    for i in range(deg+1):
        x = Q(i,deg)
        assert func(x)==0,(x,func(x))


def positive(deg,func,start,end):
    # Compose with start+(end-start)*x. Expand in Newton's forward
    # differences, then convert the ordinary coefficients to Bernstein.
    vals = [func(start+(end-start)*Q(i,deg)) for i in range(deg+1)]
    co = [Q(0)]*(deg+1)
    base = [Q(1)]
    for k in range(deg+1):
        for j,q in enumerate(base):
            co[j] += q*vals[0]/factorial(k)
        vals = [b-a for a,b in zip(vals,vals[1:])]
        base = [deg*l-k*r for l,r in zip([0]+base,base+[0])]
    bez = [sum(co[j]*Q(comb(k,j),comb(deg,j)) for j in range(k+1))
           for k in range(deg+1)]
    assert min(bez)>0,bez
    return min(bez)


def identities():
    identity(8,lambda z:(1+z*z)**4-4*z*z*(1-z*z)**2-(1+14*z**4+z**8))
    for n,a,b,c,d,*_ in rows:
        p2,p3,p4 = -4*b-6*c-6*d,2*c+4*d,-d
        assert p4>0 and (6*p3)**2 < 4*(2*p2)*(12*p4)
    def narrow(z):
        u = Q(1,2)+z
        h = 2*u-u*u
        a = u-Q(9,5)*z
        assert h-3*a*a==Q(17,5)*z-Q(73,25)*z*z
        H = (u**4+3*a**4+(h-3*a*a)**2)/2
        p = 1+14*(Q(1,8)-z+3*z*z-4*z**3)+Q(1,16)-z+7*z*z-28*z**3+56*z**4
        q = u/2
        return 2*p/16-(2-16*q+56*q*q-105*q**3+84*q**4+(21-42*q)*H/8)
    def endpoint(z):
        return (Q(21,160)-Q(11907,1600)*z+Q(107121,4000)*z**2
                -Q(327761,10000)*z**3+Q(70581,5000)*z**4)
    identity(5,lambda z:narrow(z)-z*endpoint(z))
    positive(4,endpoint,0,Q(1,64))
    assert Q(21,160)>Q(11907,1600)/64+Q(327761,10000)/64**3
    for b,last in ((Q(1,8),Q(1)),(Q(1,4),Q(1,2))):
        def lower(z):
            return 1-2*b+(7-4*b)*z-(1+2*b)*z*z+z**3
        def lower_difference(z):
            x = 1+z
            return 1+6*z*z+z**4 - b*x**4/2-(1-z)**2*(x-b*x*x/2)-z*lower(z)
        identity(4,lower_difference)
        assert 28-35*b*(1+last)>0
        def gap(z):
            return (28-35*b*(1+z))*lower(z)-21*b*(1+2*z*(1-z)-(1-z)*z**3)
        for start,end in ((0,Q(1,4)),(Q(1,4),last)):
            positive(4,gap,start,end)
    def upper(z,tail):
        x = 1+z
        return 16-64*x+112*x*x-112*x**3+56*x**4+(28-35*x)*(1+6*z*z+tail)
    for h in (Q(0),Q(1)):  # affine in g(z)
        identity(4,lambda z:upper(z,h)-(1-8*z+28*z*z-56*z**3+56*z**4+14*(1-4*z)*h)
                 -21*(z+2*z*z-2*z**3-(1-z)*h))
    identity(5,lambda z:upper(z,z**4)-(1-z)*(35*z**4-14*z**3+84*z*z+14*z+1))
    print('Endpoint polynomial, complement identities and all four Bernstein comparisons passed')


def grid(*degree):
    # Tensor product of distinct rational points for polynomial identities.
    return product(*([Q(i,n) for i in range(n+1)] for n in degree))


def substitutions():
    # The coefficient of 1+6/sqrt(8)+1/4 cancels, so treat it as an
    # independent variable A. The factor k is also free for the K1 identity.
    for z,L,j,A in grid(4,4,4,1):
        s = L*z
        v = Q(1,2)-z+s*(1-j)
        d1 = -6+3*L+4*z*(3-3*L+L*L)
        g1 = -1+3*z-4*z*z
        block = 28*j*j*A+16*j**4*s*s
        raw = (-8+28*s-42*s*s+21*s**3+1-7*z+28*z*z+56*z**3
               +14*((1-4*s)*(1+z*d1)-4*(Q(1,8)+z*g1)+6*s*v*v)+s*block)
        R1 = (L*(28-42*s+21*s*s)-7+28*z+56*z*z
              +14*(d1*(1-4*s)-4*L-4*g1+6*L*v*v)+L*block)
        assert raw==z*R1
    for z,L,j,k in grid(4,4,2,4):
        b = 1-L
        y = Q(1,2)-z*b
        beta = y-j*L*z-y*y
        M = (Q(1,2)-z*k)**2
        d2 = k*(1-z*k)
        K1 = (-b/2+3*z*b*b/2-2*z*z*b**3+z**3*b**4-d2/2+z*d2*d2
              +z*(d2-j*L-z*b*b)**2+1-3*z+4*z*z)
        assert y**4+M*M+(beta-M)**2-(Q(1,8)-z+3*z*z-4*z**3)==z*K1

    # Cancel the identical m, C0 and U terms on both sides of (32).
    for z,L,j,b in grid(4,4,1,1):
        x = 1+z
        w = L*z
        d = x-w
        a = x-2*w
        h = d-w*j
        G = 1+6*z*z+z**4
        J = -3+z*(3-z*(1-z))
        assert G-x**3==z*J
        assert (G-b*x**4/2-a*a*(x-b*x*x/2-2*j*w)
                == z*(J+(4-2*x*b)*x*L*d+2*j*L*a*a))
        assert (G-b*d**4-a*a*(h-b*d*d)
                == z*(J+L*(4*x*d+a*a*(1+j)-b*d*d*(2*x-3*w))))
        assert (6*(z*z-(z-w)**2)-6*w*w*h
                == w*z*((12-6*w)*(1-L)+6*j*w*L))
    print('Exact polynomial identities for R1, K1 and all three bounds in (32)')


def dependencies():
    # Extra finite checks for the supplied proofs. Only the positive
    # contraction theorem and the small-tail eighth moment are needed here.
    matrix = [[144,138,-36,90,120],[552,192,-312,270,222],
              [672,-24,-240,312,144],[288,-48,48,120,24]]
    for u,v in grid(5,4):
        z = u/(1+u)
        w = z*v/(1+v)
        x = 1+z
        D = 4*(x-2*w)**2-2*x*x
        L = x**3-x*(4-x)*w*(x-w)-1-6*z*z-z**4
        lhs = (12-6*w)*(z-w)*D-(8*x-14*w)*L
        rhs = sum(c*u**i*v**j for i,row in enumerate(matrix) for j,c in enumerate(row))
        assert 3*(1+u)**5*(1+v)**4*lhs==u*u*rhs
    for a,b,c,d,e in matrix:
        assert a+min(0,b)+min(0,c)+min(0,d)+min(0,e)>=24
        assert e>=24 and d+e-24+min(0,b)+min(0,c)>=0

    c = Q(63,64)**2
    u = Q(17,16)
    assert 1/u**4>Q(7,9) and c/u>Q(9,10)
    assert c**4+14*c*c*(u-c)**2+(u-c)**4<1
    assert 2*c>u*u
    V = frozenset(range(8))
    flats = [frozenset(x) for n in (0,1,2,4,8) for x in combinations(V,n)
             if n!=4 or reduce(xor,x)==0]
    assert len(flats)==52
    budget = Q(0)
    for H,K in product(flats,repeat=2):
        p,q = len(H^K),len(V-H-K)
        if p>=2:
            budget += Q(1,8)**(p-2)*Q(7,25)**q
        if p==1:
            assert max(len(H),len(K)) in (1,2)
            site = next(iter(H^K))
            assert any(reduce(xor,T)!=site for T in combinations(V-H-K,3))
    assert budget==Q(10741705123417,4000000000000)<Q('2.69')
    assert Q('2.69')+56*Q(5,64)**2+243*Q(5,64)**3<Q('3.15')<4-Q(6,64)-Q(3,4)
    assert all(len(H)<=4 or len(H)==8 for H in flats)
    print('Supporting checks for the fourth-moment polynomial and the small-tail lemmas')

if __name__ == '__main__':
    assert sys.argv[1:] in ([],['--mutate'],['--mutate-normalization'])
    normalization(sys.argv[1:]==['--mutate-normalization'])
    finite(sys.argv[1:]==['--mutate'])
    scalar()
    compressed_lines()
    complex_product()
    identities()
    substitutions()
    dependencies()
