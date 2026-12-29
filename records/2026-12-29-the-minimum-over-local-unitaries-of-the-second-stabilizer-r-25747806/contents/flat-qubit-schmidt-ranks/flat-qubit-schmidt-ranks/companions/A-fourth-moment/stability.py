"""Stability and the obstruction by a separate computation in integer coordinates."""
from fractions import Fraction as Q
from itertools import product
from math import comb
import sys

if not __debug__:
    raise SystemExit("Enable assertions.")


def sign(x, y):
    return 1 - 2*((x & y).bit_count() % 2)


def near(d, r):
    # Projection onto labels 1,...,r-1 and cos(theta)|0> + sin(theta)|d-1>.
    n = 1 << 22
    c, s, u = n*n-1, 2*n, n*n+1
    assert c*c+s*s == u*u
    raw = exact = 0
    high = []
    for z in range(d):
        q = sum(sign(z, j) for j in range(r))
        exact += q**4
        a = q*u*u + (sign(z, d-1)-1)*s*s
        b = (sign(z, d-1)+1)*s*c
        # The only possible non-diagonal translation is d-1.
        raw += a**4 + b**4
        if 8*(r*u*u-abs(a)) <= u*u:
            assert a > 0
            high.append(z)
        assert 8*(r*u*u-abs(b)) > u*u
    m = 1 << (r-1).bit_length()
    assert high == list(range(0, d, m))
    delta = Q(exact*u**8-raw, d*u**8)
    dist = Q(s*s, u*u)
    assert 0 < delta <= Q(1, 10000)
    assert dist <= 32*delta
    if m < d:
        assert dist <= 4*delta/r
        assert max(r*u*u-(u*u*r+(sign(z,d-1)-1)*s*s) for z in high) == 2*s*s
    return delta


def stability():
    count = 0
    for d in (2, 4, 8, 16, 32, 64):
        for r in range(1, d):
            assert near(d, r)
            count += 1
    assert count == 120
    # Four-dimensional projections can be embedded into arbitrary numbers
    # of fixed bits. The recurrence check also includes worst long rank chains.
    for r in range(1, 4097):
        v = r
        rem = Q(10000)
        while v:
            assert rem >= 7000
            m = 1 << (v-1).bit_length()
            rem -= Q(608, v)
            v = m-v
        assert rem > 7000
    print('Stability checked in', count, 'nearby projections and 4096 descent chains')


def obstruction():
    # Compute all 64 compressed signed translations on 5 orthogonal columns.
    # The first two basis vectors have norm 1, the remaining columns norm sqrt(5).
    cols = [[int(i == j) for i in range(8)] for j in range(2)]
    cols += [[(i % 2+1)*int(i//2 == j) for i in range(8)] for j in range(1, 4)]
    norm = [sum(x*x for x in v) for v in cols]
    matrix = [[sum(5*a[i]*a[j]//n for a, n in zip(cols, norm))
               for j in range(8)] for i in range(8)]
    separate = 0
    for x, z in product(range(8), repeat=2):
        c = [[sum(sign(z, i)*v[i]*w[i^x] for i in range(8))
              for w in cols] for v in cols]
        gram = [[sum(Q(c[i][k]*c[j][k], norm[k]) for k in range(5))
                 for j in range(5)] for i in range(5)]
        # Recover singular values from A A^*. Each nonzero block is scalar
        # or rank one, which is checked by the polynomial relation below.
        blocks = [range(2), range(2,3), range(3,4), range(4,5)]
        tr = 0
        for group in blocks:
            assert not any(gram[i][j] for i in group for j in range(5) if j not in group)
            if group == range(2) and x < 2:
                assert all(gram[i][j] == (i == j) for i in group for j in group)
                tr += 10
                continue
            assert all(gram[i][i]*gram[j][j] == gram[i][j]**2
                       for i, j in product(group, repeat=2))
            eigen = sum(gram[i][i]/norm[i] for i in group)
            tr += next(i for i in range(6) if i*i == 25*eigen)
        mu = [max(0, min(5, tr-5*i)) for i in range(8)]
        separate += sum(mu[i]*mu[j]*mu[k]*mu[i^j^k] for i, j, k in product(range(8), repeat=3))
    assert Q(separate, 8*5**4) == Q(199559, 625) > 313

    # A second exact evaluation of the actual purity by nonnegative cube faces.
    f = sum(matrix, [])
    used = [i for i, x in enumerate(f) if x]
    raw = sum(sum(f[i]*f[i^h]*f[i^k]*f[i^h^k] for i in used)**2
              for h, k in product(range(64), repeat=2))
    assert Q(raw, 5**8) == Q(16971749, 78125)
    direct = sum(all(i^h < 5 for h in (0,a,b,c,a^b,b^c,c^a,a^b^c))
                 for i, a, b, c in product(range(8), repeat=4))
    assert direct == (312 if '--mutate' in sys.argv else 313), 'prefix count'
    print('All 64 compressions give 199559/625 against the prefix count 313')


def cube_law():
    # Count plane and five-point marginals directly on the affine bit code.
    V = range(8)
    words = [[s ^ ((i & t).bit_count() % 2) for i in V]
             for s, t in product(range(2), V)]
    values = {}
    for mask in range(256):
        keep = [i for i in V if (mask >> i) & 1]
        k = len(keep)
        if k not in (4,5):
            continue
        zero = sum(all(not w[i] for i in keep) for w in words)
        values[k, zero] = values.get((k, zero), 0)+1
    assert values == {(4,2):14, (4,1):56, (5,1):56}
    assert 128*10000*comb(8, 6) < 4*10**7
    print('Affine bit law gives 14 planes, 56 bases and 56 sets of size five')


if __name__ == '__main__':
    obstruction()
    stability()
    cube_law()
