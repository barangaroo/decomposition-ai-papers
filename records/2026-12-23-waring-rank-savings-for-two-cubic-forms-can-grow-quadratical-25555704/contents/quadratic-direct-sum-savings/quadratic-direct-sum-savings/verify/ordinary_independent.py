"""Independent finite checks. Only Python's exact integer operations are used."""
from itertools import product
from math import isqrt
from random import Random
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


def check_prices():
    # All numbers are in hundredths of the exponent, times scale.
    # Use a one-sided lower bound on a Euclidean length.
    scale = 10**6
    for cap,t,ab,dc,side in [(19,16,1173,800,491),(23,20,1467,900,589)]:
        assert 49*ab < 36*100*t
        assert side-100 == ab//3 and ab%3 == 0
        cross = isqrt((ab**2+dc**2)*scale**2)
        total = ab+dc+2*side
        assert 2000*(cross+side*scale-100*cap*scale) > total*scale
        # Retaining the two internal indices matters.
        assert (ab**2+dc**2) < (100*cap-side+100)**2


def check_orbit():
    # Two binary blocks, two binary internal indices and a binary output.
    support = list(product((0,1),repeat=4))
    bits = [(1<<(2*s+a)) | (1<<(4+2*s+b)) | (1<<(8+c))
            for s,a,b,c in support]
    # Average every coefficient of the rank-two projection after sign changes.
    u = list(range(1,17))
    v = [(-1)**i*u[i^1] for i in range(16)]
    norm = sum(x*x for x in u)
    assert sum(y*y for y in v)==norm and sum(x*y for x,y in zip(u,v))==0
    for i,j in product(range(16),repeat=2):
        character = bits[i]^bits[j]
        weight = sum((-1)**((character&mask).bit_count()) for mask in range(1024))
        assert weight == (1024 if i==j else 0)
    diagonal = [x*x+y*y for x,y in zip(u,v)]
    for s,a,b,c in support:
        avg = 0
        for move in product((0,1),repeat=6):
            dest = s^move[0],a^move[s+1],b^move[s+3],c^move[5]
            avg += diagonal[support.index(dest)]
        assert 16*avg == 64*2*norm


def check_products(a,n,h,w,field):
    # Test the aggregated circuit as a trilinear polynomial at every basis
    # triple and several dense points. Use the same Z for six choices of X.
    rand = Random((a+n+w)*field)
    def vector(m):
        return [rand.randrange(field) for i in range(m)]
    pairs = list(product(range(n),repeat=2))
    blocks = n*n//h
    names = {ij:(ij[1]*(n//(h*h))*h+(ij[0]//(h*h))*h)
             for ij in pairs}
    da,db,dc = a+blocks,n+blocks,n+w
    def dot(u,v):
        return sum(x*y for x,y in zip(u,v))
    def units(m):
        return [[int(j==i) for i in range(m)] for j in range(m)]
    z = {ij:vector(w) for ij in pairs}
    for rep in range(6):
        x = {ij:vector(a) for ij in pairs}
        def check(left,right,out):
            s = t = 0
            f = [[0]*w for _ in range(n)]
            g = [[0]*w for _ in range(a)]
            u = [0]*blocks
            v = [0]*blocks
            for i,j in pairs:
                l = names[i,j]+(i//h)%h
                r = names[i,j]+i%h
                X = dot(left,x[i,j])
                U = left[a+l]
                V = right[n+r]
                Z = dot(out[n:],z[i,j])
                s += (X+U)*(right[i]+V)*(out[j]+Z)
                t += X*right[i]*out[j]+U*V*Z
                for k in range(w):
                    f[i][k] += (X+U)*z[i,j][k]
                    for m in range(a):
                        g[m][k] += x[i,j][m]*V*z[i,j][k]
                u[l] += right[i]+V
                v[r] += X
            s -= sum(right[i]*dot(f[i],out[n:]) for i in range(n))
            s -= sum(left[m]*dot(g[m],out[n:]) for m in range(a))
            stride = n//h
            s -= sum(left[a+l]*u[l]*out[l//stride] for l in range(blocks))
            s -= sum(right[n+l]*v[l]*out[l//stride] for l in range(blocks))
            assert (s-t)%field==0
        if rep==0:
            for point in product(units(da),units(db),units(dc)):
                check(*point)
        for _ in range(15):
            check(vector(da),vector(db),vector(dc))
    return da*db*dc+90


def check_balance():
    # Check the two endpoints for each k. The gap is affine in e.
    for k in list(range(6,1300))+[2**100]:
        N = k**22
        L = k**21
        assert k*N >= (k+2)*(N-2*L)
        for e in [(k-2)**22+1,(k-1)**22]:
            assert 3*L <= N-e <= 48*L
            assert N+4*L+2*(N-e) <= e+148*L
    for d in range(4,29):
        for a,b,c in product(range((d+1)//2,d+1),repeat=3):
            if a<b or a<c:
                continue
            pairs = {(i%b,i%c) for i in range(max(b,c))}
            for pair in product(range(b),range(c)):
                if len(pairs)==a:
                    break
                pairs.add(pair)
            assert len(pairs)==a
            assert len({i for i,j in pairs})==b and len({j for i,j in pairs})==c


if __name__ == "__main__":
    check_prices()
    check_orbit()
    check_balance()
    count = sum(check_products(a,4,2,2,f) for a in (4,8) for f in (2,3,17))
    assert count==6588, count
    print(count, "contractions, exact sign orbit, price inequalities and balancing tests passed.")
