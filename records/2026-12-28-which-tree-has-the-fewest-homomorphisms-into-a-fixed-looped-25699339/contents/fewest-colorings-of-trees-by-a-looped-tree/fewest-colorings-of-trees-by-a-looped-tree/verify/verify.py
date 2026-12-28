"""Integer and rational verifier for the tree-minimum certificate.

Run with Python 3.10+ and the standard library. No optimizer or search code.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations_with_replacement as pairs, product
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")

import micro_test as small

G = 10**18
BETA = 8692994 * (G // 10**7)
N = 33
W = small.W
ONE = small.UNIT
F = small.FORK
I = range(4)
M = ((1, 400, 0, 0), (1, 0, 3, 0), (0, 1, 0, 800), (0, 0, 1, 0))
ID = tuple(tuple(int(i == j) for j in I) for i in I)
HERE = Path(__file__).resolve().parent


class Box:
    """Closed rational interval. All operations round out by exact inclusion."""

    def __init__(self, a, b=None):
        self.lo = Q(a)
        self.hi = self.lo if b is None else Q(b)
        assert self.lo <= self.hi

    @staticmethod
    def get(x):
        return x if isinstance(x, Box) else Box(x)

    def __add__(self, y):
        y = Box.get(y)
        return Box(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return y + (-self)

    def __mul__(self, y):
        y = Box.get(y)
        ends = [p*q for p in (self.lo, self.hi) for q in (y.lo, y.hi)]
        return Box(min(ends), max(ends))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = Box.get(y)
        assert y.lo*y.hi > 0
        return self * Box(1/y.hi, 1/y.lo)

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        if n == 0:
            return Box(1)
        if n % 2:
            return Box(self.lo**n, self.hi**n)
        return Box(0 if self.lo <= 0 <= self.hi else min(self.lo**n, self.hi**n),
                   max(self.lo**n, self.hi**n))

    def upper_abs(self):
        return max(abs(self.lo), abs(self.hi))

    def grid(self):
        g = (G*self.lo) // 1
        assert g+1 >= G*self.hi
        return g


def poly(x):
    return x**4 - x**3 - 1203*x**2 + 803*x + 320000


def root(k):
    a, b = Q(k, 1000), Q(k+1, 1000)
    assert poly(a)*poly(b) < 0
    for _ in range(115):
        m = (a+b)/2
        if poly(a)*poly(m) < 0:
            b = m
        else:
            a = m
    assert poly(a)*poly(b) < 0
    return Box(a, b)


def project(t):
    # Right eigenvector of M and projection in the W-weighted scalar product.
    v = (t**3 - 803*t, t**2 - 800, t, Box(1))
    d = sum(W[i]*(v[i]**2) for i in I)
    return [[v[i]*v[j]*W[j]/d for j in I] for i in I]


def form(x, proj, y):
    return sum(W[i]*x[i]*proj[i][j]*y[j] for i in I for j in I)


def matmul(a, b):
    return [[sum(a[i][k]*b[k][j] for k in I) for j in I] for i in I]


def spectrum():
    ts = [root(k) for k in (28393, -28386, 20428, -19436)]
    ps = [project(t) for t in ts]
    lam = ts[0]
    rr = [t/lam for t in ts]
    r = rr[1]
    assert r.hi < 0 and r.upper_abs() < Q(999745, 10**6)
    assert all(t.upper_abs() < Q(72, 100) for t in rr[2:])
    a = form(ONE, ps[0], ONE)
    assert a.lo > 0
    path = [form(ONE, p, ONE)/a for p in ps]
    single = [form(ONE, p, F)/(a*t**3) for p, t in zip(ps, ts)]
    double = [form(F, p, F)/(a*t**6) for p, t in zip(ps, ts)]
    assert (path[1]-Q(BETA, G)).upper_abs() < Q(1, 10**8)
    assert sum(t.upper_abs() for t in path[2:]) < Q(2, 100)
    # For all orders n >= 15 the uniform 0.001 additive margin suffices.
    assert small.GAP_NUM * 100000 < 100041 * small.GAP_DEN
    assert Q(100041, 100000) * (Q(187, 100) + Q(2, 100)*Q(72, 100)**14) + Q(1, 10**8) < Q(1871, 1000)

    # Bound the signs of the two successive differences when n-1 >= 11000.
    assert 999745**11000 * 1000 < 61 * 10**66000
    assert 72**11000 * 10**6 < 100**11000
    for x, y in ((path, single), (single, double)):
        delta = [s-t for s, t in zip(x, y)]
        assert delta[0].lo > Q(619, 10**7)
        assert delta[1].upper_abs() < Q(1, 1000)
        assert sum(t.upper_abs() for t in delta[2:]) < Q(3, 100)
    assert Q(619, 10**7) > Q(61, 10**6) + Q(3, 10**8)

    z = tuple((Box(w)/a).grid() for w in W)
    assert min(z) > 0
    stems = []
    m = ID
    for j in range(1, N+1):
        m = matmul(m, M)
        s = lam**j
        low = [[(Box(c)/s).grid() for c in row] for row in m]
        stems.append((low, (r**j).grid()))

    # For each parity take the endpoint with largest absolute second mode.
    # The constant subtraction is independent of the endpoint.
    err = [[sum(ps[h][i][k].upper_abs()*rr[h].upper_abs()**(N+1)
                for h in (2, 3)) for k in I] for i in I]
    for j in (N+1, N+2):
        t = r**j
        low = [[(ps[0][i][k]+t*ps[1][i][k]-err[i][k]).grid() for k in I] for i in I]
        stems.append((low, t.grid()))
    assert len(stems) == 35
    assert all(abs(t) < G and min(map(min, a)) >= 0 for a, t in stems)
    assert all(min(map(min, a)) > 0 for a, _ in stems[-2:])
    assert stems[-1][1] < 0 < stems[-2][1]
    print("Path and spectral bounds for all 35 stem operators.")
    return z, stems


def component(x, y):
    return tuple(a*b for a, b in zip(x, y))


def act(stem, x):
    a, t = stem
    return tuple(sum(a[i][j]*x[j] for j in I) for i in I) + (t*x[4],)


def read_points(file):
    groups = {k: [] for k in "PCD"}
    for row in file.read_text().splitlines():
        kind, *nums = row.split()
        x = tuple(map(int, nums))
        assert len(x) == 5 and min(x[:4]) >= 0 and abs(x[4]) <= G
        groups[kind].append(x)
    p, c, d = groups.values()
    assert (len(p), len(c), len(d)) == (21, 78, 239)
    return p, c, d


def verify_row(target, err, points, line, allowed=None):
    """Check a nonnegative ray of weights by cross multiplication.

    The four coordinates and center of the label of target have denominator
    G^2. The label radius is at most err/G^2. Each generator has denominator G.
    """
    data = list(map(int, line.split()))
    if len(data) == 1:
        data.append(1)
    assert data and len(data) % 2 == 0
    sums = [0]*5
    total = 0
    for j, weight in zip(data[::2], data[1::2]):
        assert 0 <= j < len(points) and weight > 0
        assert allowed is None or j in allowed
        for k in range(5):
            sums[k] += points[j][k]*weight
        total += weight
    for sign in (-87, 87):
        l = 100*G*total + sign*sums[4]
        r = 100*G*G + sign*target[4] + 87*err
        assert l > 0 and r > 0
        for i in I:
            assert target[i]*l >= sums[i]*r, ("cover", i, sign, line, target)


def cover(p, c, d, stems, file):
    b = p+c
    count = 0
    with file.open() as inp:
        for i, a in enumerate(stems):
            allowed = {i} if i < 2 else range(2, len(p))
            verify_row(act(a, (G,)*5), G, p, inp.readline(), allowed)
            count += 1
        for a, x in product(stems, d):
            verify_row(act(a, x), G, c, inp.readline())
            count += 1
        for x, y in pairs(b, 2):
            verify_row(component(x, y), 0, d, inp.readline())
            count += 1
        for x, y in product(b, d):
            verify_row(component(x, y), 0, d, inp.readline())
            count += 1
        assert inp.read() == ""
    assert count == len(stems)*(1+len(d)) + len(b)*(len(b)+1)//2 + len(b)*len(d)
    print(count, "conic inclusions.")


def compare(rows, other, z, limit):
    """Test all combinations of a row and a column, keeping exact integers."""
    worst = None
    count = 0
    for a, b, c, d, t in rows:
        a, b, c, d, t = a*z[0], b*z[1], c*z[2], d*z[3], t*BETA
        for e, f, g, h, u in other:
            score = a*e + b*f + c*g + d*h - t*u
            if worst is None or score < worst:
                worst = score
            count += 1
    assert count > 0 and worst > limit, ("separation", worst, limit)
    return count, worst


def separation(p, c, d, z, stems, mutate=False):
    # z is the lower rounding of w/A. BETA/G is within 10^-8 of b.
    margin = 1003 if mutate else 1001
    bound = margin * G**4 // 1000
    three = 0
    low3 = None
    for i, j, k in pairs(range(len(p)), 3):
        if 0 in (i, j, k) and 1 in (i, j, k):
            continue
        size, val = compare([component(p[i], p[j])], [p[k]], z, bound)
        three += size
        low3 = val if low3 is None else min(low3, val)
    arms = [component(p[i], p[j]) for i, j in pairs(range(len(p)), 2) if (i, j) != (0, 1)]
    all_arms = arms + [component(p[0], p[1])]
    identity = ([[G*ID[i][j] for j in I] for i in I], G)
    # Only the middle length carries a label error (<= 1/G).
    four, low4 = compare((act(a, x) for a, x in product([identity]+stems, all_arms)),
                   arms, z, bound*G**2+BETA*G**4)
    u = c+d
    five, low5 = compare((component(x, y) for x, y in pairs(u, 2)), p+c, z, bound)
    assert three == len(p)*(len(p)+1)*(len(p)+2)//6 - len(p)
    assert four == (len(stems)+1)*len(arms)*len(all_arms)
    assert five == len(u)*(len(u)+1)//2*(len(p)+len(c))
    floor4 = (low4 - BETA*G**4)//G**2
    floors = [(x - G**4)*10**9//G**4 for x in (low3, floor4, low5)]
    assert min(floors) >= 10**6
    print("Lower bounds on gap in billionths:", *floors)
    print("Strict separation at three, four and at least five leaves:", three, four, five)


def verify(folder=HERE, mutate=False):
    z, stems = spectrum()
    small.base()
    small.crossings(False)
    small.small()
    p, c, d = read_points(folder/"points.txt")
    print("Generators P, C, D:", len(p), len(c), len(d))
    cover(p, c, d, stems, folder/"weights.txt")
    separation(p, c, d, z, stems, mutate)


if __name__ == "__main__":
    cli = ArgumentParser()
    cli.add_argument("--base", action="store_true")
    cli.add_argument("--mutate", action="store_true")
    cli.add_argument("--folder", type=Path, default=HERE)
    args = cli.parse_args()
    if args.base:
        small.base()
    else:
        verify(args.folder, args.mutate)
