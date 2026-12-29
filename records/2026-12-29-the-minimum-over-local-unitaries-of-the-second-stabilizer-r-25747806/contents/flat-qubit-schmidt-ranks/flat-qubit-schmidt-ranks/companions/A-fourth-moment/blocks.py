"""Matrix checks with Gaussian integers stored as pairs. No floating point."""
from fractions import Fraction as Q
from itertools import product
from random import Random
import sys

if not __debug__:
    raise SystemExit("Enable assertions to check the matrix examples.")


def mul(u, v):
    a, b = u
    c, d = v
    return a*c-b*d, a*d+b*c


def add(u, v):
    return u[0]+v[0], u[1]+v[1]


def conj(u):
    return u[0], -u[1]


def inner(u, v):
    return tuple(map(sum, zip(*(mul(i, conj(j)) for i, j in zip(u, v)))))


def energy(s):
    if not s:
        return 0
    a = Q(1)
    if s <= 1:
        return s**4
    while 2*a <= s:
        a *= 2
    t = s-a
    return a**3+6*a*t*t+energy(t)


def traces(e):
    d = len(e)
    phase = ((1, 0), (0, 1), (-1, 0), (0, -1))
    for x, z in product(range(d), repeat=2):
        total = (0, 0)
        for i in range(d):
            exp = (x & z).bit_count()+2*(z & i).bit_count()
            total = add(total, mul(e[i][i^x], phase[exp % 4]))
        yield x, z, total


def moment(e, u):
    v = 0
    for _, _, (a, b) in traces(e):
        assert b == 0
        v += a**4
    return Q(v, len(e)*u**4)


def check(e, u):
    n = len(e)
    m = n//2
    a = [row[:m] for row in e[:m]]
    b = [row[m:] for row in e[m:]]
    c = [row[m:] for row in e[:m]]
    total = moment(e, u)
    r = Q(sum(e[i][i][0] for i in range(n)), u)
    s = Q(sum(b[i][i][0] for i in range(m)), u)
    assert r.denominator & (r.denominator-1) == 0
    assert total <= energy(r)
    assert total-moment([[(u*(i == j)-e[i][j][0], -e[i][j][1])
                         for j in range(n)] for i in range(n)], u) == (r**4-(n-r)**4)/n
    cost = Q(sum(x*x+y*y for row in c for x, y in row), u*u)
    diag = moment(a, u) + moment(b, u)
    mixed = Q(6*sum(p*p*q*q for (_, _, (p, _)), (_, _, (q, _)) in
                    zip(traces(a), traces(b))), m*u**4)
    cross = Q(8*sum(x**4+y**4 for _, _, (x, y) in traces(c)), m*u**4)
    assert total == diag+mixed+cross
    assert mixed <= 6*(r-s-cost)*s*s and cross <= 8*(r-s)*s*cost
    seen = [Q(x, u) for _, _, (x, _) in traces(e)]
    assert seen[0] == r and seen[m] == r-2*s
    anti = seen[m*n:]
    assert sum(x*x for x in anti) == 2*n*cost
    t = abs(r-2*s)/r
    assert all(x*x <= r*r*(1-t*t) for x in anti)
    assert total == sum(x**4 for x in seen)/n
    if total == energy(r) and r.denominator == 1:
        assert all(inner(e[i], e[j]) == mul((u, 0), e[i][j])
                   for i, j in product(range(n), repeat=2))
    return total == energy(r), cross > 0


def matrix(d, r, rng, steps, fractional):
    rows = [[(int(i == j), 0) for j in range(d)] for i in range(d)]
    for _ in range(steps):
        ids = rng.sample(range(d), d)
        for i, j in zip(ids[::2], ids[1::2]):
            a, b = rows[i], rows[j]
            q = rng.choice([(4, 0), (0, 4), (-4, 0), (0, -4)])
            rows[i] = [add(mul((3, 0), x), mul(q, y)) for x, y in zip(a, b)]
            rows[j] = [add(mul((-3, 0), y), mul(conj(q), x)) for x, y in zip(a, b)]
    factor = [8]*r + [0]*(d-r)
    if fractional:
        factor[r-1] = rng.randrange(1, 8)
    scale = 8*25**steps
    weighted = [[mul((f, 0), x) for f, x in zip(factor, row)] for row in rows]
    return [[inner(v, w) for w in rows] for v in weighted], scale


def main():
    rng = Random(7823)
    n = ties = positive = 0
    for d in (4, 8, 16):
        for r in range(1, d+1):
            for j in range(5):
                e, u = matrix(d, r, rng, j//2, j % 2)
                eq, active = check(e, u)
                assert j > 1 or eq
                ties += eq
                positive += active
                n += 1
    assert n == 140 and positive >= 50 and n > ties >= 56
    print('Checked', n, 'positive contractions including', ties, 'equalities')
    print('Strictly positive off-diagonal term in', positive, 'cases')


if __name__ == '__main__':
    main()
