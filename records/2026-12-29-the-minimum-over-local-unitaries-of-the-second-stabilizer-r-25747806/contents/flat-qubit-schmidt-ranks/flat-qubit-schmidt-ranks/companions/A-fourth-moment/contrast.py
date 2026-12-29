"""Check the contrast expansion independently by matrix elements and by cubes."""
from fractions import Fraction as Q
from itertools import product
from math import comb
import sys

if not __debug__:
    raise SystemExit("Enable assertions.")


def transform(f):
    a = list(f)
    n = len(a)
    k = 1
    while k < n:
        for b in range(0, n, 2*k):
            for i in range(b, b+k):
                a[i], a[i+k] = a[i]+a[i+k], a[i]-a[i+k]
        k *= 2
    return a


def purity(a):
    d = len(a)
    assert all(len(row) == d for row in a)
    f = [x for row in a for x in row]
    total = 0
    for h in range(len(f)):
        g = [x*f[i^h] for i, x in enumerate(f)]
        if any(g):
            total += sum(x**4 for x in transform(g))
    assert total % (d*d) == 0
    return total//(d*d)


def energy(a):
    d = len(a)
    value = sum(x**4 for h in range(d) for x in transform(a[i][i^h] for i in range(d)))
    assert value % d == 0
    return value//d


def cubes(weights):
    d = range(len(weights))
    return sum(sum(weights[i]*weights[i^h]*weights[i^j]*weights[i^j^h]
                   for i in d)**2 for h, j in product(d, repeat=2))


def verify(d, r, a, u, changed):
    assert all(sum(a[i][k]*a[k][j] for k in range(d)) == u*a[i][j]
               for i, j in product(range(d), repeat=2))
    assert sum(a[i][i] for i in range(d)) == r*u
    prefix = [int(i < r) for i in range(d)]
    base = sum(x**4 for x in transform(prefix))//d
    deficit = base*u**4 - energy(a)
    assert deficit > 0

    def sample(l, t):
        return purity([[l*u*(i == j)+t*a[i][j] for j in range(d)] for i in range(d)])

    def gap(l, t):
        return cubes([l+t*i for i in prefix])*u**8 - sample(l, t)

    # Evaluate finite differences at zero and convert to ordinary powers.
    differences = [gap(1, t) for t in range(9)]
    coefficients = [Q(0)]*9
    factor = [Q(1)]
    for k in range(9):
        for j, term in enumerate(factor):
            coefficients[j] += differences[0]*term
        differences = [y-x for x, y in zip(differences, differences[1:])]
        factor = [(x-k*y)/(k+1) for x, y in zip([Q(0)]+factor, factor+[Q(0)])]
    assert not any(coefficients[:4])
    assert coefficients[4] == (15 if changed else 14)*d*deficit*u**4, 'plane multiplicity'
    assert coefficients[5] == 56*r*deficit*u**4
    mass = u*r - sum(a[i][i] for i in range(r))
    assert all(abs(coefficients[j]) <= 2*j*j*comb(8, j)*r**3*mass*u**7
               for j in (6, 7, 8))
    l = 10000000
    for t in (-1, 1):
        assert 10**7*r**4*t*t*(l+abs(t))**2 <= d*l**4
        assert gap(l, t) >= 3*d*deficit*u**4*l**4
    return sample(0, 1)


def obstruction():
    # One full qubit and three copies of the line spanned by (1,2).
    a = [[0]*8 for _ in range(8)]
    for i in range(8):
        for j in range(8):
            if i//2 == j//2:
                a[i][j] = 5*(i == j) if i < 2 else (1+i % 2)*(1+j % 2)
    value = verify(8, 5, a, 5, '--mutate' in sys.argv)
    truth = Q(value, 5**8)
    assert truth < 313 == cubes([1]*5+[0]*3)

    def weighted_prefix(v):
        return [min(5, max(0, v-5*j)) for j in range(8)]

    separate = 0
    for p in [5, 4, 3, 0]:
        for factor in [3, 2, 2, 2]:
            xs = weighted_prefix(10+factor*p)
            separate += sum(x**4 for x in transform(xs))
    assert Q(separate, 2*8*5**4) == Q(199559, 625) > 313
    print('Rank five gives', truth, 'below 313, separate bounds give 199559/625')


def more():
    checks = 0
    for d in [4, 8, 16]:
        for r in range(1, d):
            # A small rational rotation between the first and last labels.
            a = [[25*(i == j and i < r) for j in range(d)] for i in range(d)]
            a[0][0], a[-1][-1], a[0][-1], a[-1][0] = 16, 9, 12, 12
            verify(d, r, a, 25, False)
            checks += 1
    assert checks == 25
    print('Contrast polynomials for all 25 nontrivial ranks in dimensions 4, 8 and 16')


if __name__ == '__main__':
    obstruction()
    if '--base' not in sys.argv:
        more()
