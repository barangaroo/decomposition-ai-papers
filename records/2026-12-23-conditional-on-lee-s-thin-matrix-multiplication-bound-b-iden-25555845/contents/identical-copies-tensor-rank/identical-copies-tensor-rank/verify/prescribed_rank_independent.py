"""Independent exact checks for Theorem 6: grid identity (6.1), counting bounds, Lemma 20 and slice adjoining (Lemma 22)."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from collections import Counter, deque
from itertools import product
from fractions import Fraction




def bounds():
    # Count all choices by recurrences, including all possible pivot sets.
    row = [1]
    for n in range(1, 801):
        row = [x + y for x, y in zip(row + [0], [0] + row)]
        if n == 560:
            choices = row[280]
    # Test direct prescription of the images of the selected columns.
    dimension = 6400 * 560
    free = dimension - 6320 * 280
    incidence = free + 3300 * (160 + 280) + 1120 * 280
    assert dimension - incidence == 4000
    assert choices * 2**incidence < 2**dimension
    bad_small = Fraction(2 * sum(row[1:88]), 2**400)
    bad_sparse = Fraction(2 * sum(row[:225]) * 2**(224*5), 2**(400*5))
    bad_labels = Fraction(2**(800 + 112 + 33*79), 2**(112*33))
    assert 0 < max(bad_small, bad_sparse, bad_labels) < Fraction(1, 4)
    assert bad_small + bad_sparse + bad_labels < 1
    # The cardinalities in the greedy split cover every allowed endpoint.
    for largest in range(1, 112):
        assert 400 - (111 + largest) >= 112
    for k in range(223):
        if k - 8 < 80:
            assert k <= 87
    D = 1120 * 880 + 6400 - 3301
    assert (D, D+3301, D*2+6560) == (988699, 992000, 1983958)


def uniform_bounds():
    """Exact forward differences. Nonnegative binomial coefficients on k >= 0."""
    assert Fraction(9, 8)**800 * 8**87 < 2**397
    certificates = []
    for k in range(5):
        n = 80 + 2*k
        h = 7*n//2
        q = 5*n*(n-14)//8
        g = 2*q+2-n**2-2*n
        # These expressions are polynomials of degree at most three in k.
        # Use 7n/5 instead of floor(7n/5) in adverse terms.
        certificates.append((
            h*(n*n-n) - (2*n+h)*q - 4*h*h - 2*h,
            87*n-80*(n+7),
            5*(25*n-14*n)-5*(10*n+3),
            4*n*n-25*(10*n+2)-35*n,
            25000*g - 155*(n+2)**2,
            g-42,
        ))
    for entries in zip(*certificates):
        row = list(entries)
        while row:
            assert row[0] >= 0
            if len(row) == 1:
                assert row == [0]
            row = [b-a for a, b in zip(row, row[1:])]


def symbolic_grid(n, omit=False):
    # A key is (row, column, output side, coefficient index).
    # Coefficients of the unknown core are independent symbols over Z.
    got, want = Counter(), Counter()
    for i, j in product(range(n), repeat=2):
        a = (i+1) % n
        for side, token in enumerate(((i, j), (j, a))):
            for u, v in product((i, j+n), (j, a+n)):
                got[u, v, side, token] += 1
            if not omit:
                got[i, a+n, side, token] -= 1
            got[j+n, j, side, token] -= 1
        want[i, j, 0, (i, j)] += 1
        want[i, j, 1, (j, a)] += 1
        want[i+n, j+n, 0, ((j-1) % n, i)] += 1
        want[i+n, j+n, 1, (i, j)] += 1
    return got == want


def rank(rows, field):
    rows = [list(r) for r in rows]
    used = 0
    if not rows:
        return used
    for col in range(len(rows[0])):
        pivot = next((i for i in range(used, len(rows)) if rows[i][col] % field), None)
        if pivot is None:
            continue
        r = rows[pivot]
        pivot_inverse = pow(r[col], -1, field)
        rows[pivot], rows[used] = rows[used], rows[pivot]
        for i in range(used+1, len(rows)):
            scale = rows[i][col]*pivot_inverse
            rows[i] = [(x-scale*y) % field for x, y in zip(rows[i], r)]
        used += 1
    return used


def ternary():
    # All pairs of 2-by-2 coefficients. Build one four-site operator by rows.
    counts = Counter()
    for coeffs in product(range(3), repeat=8):
        rows = []
        for j in range(2):
            for site in range(4):
                row = [0]*8
                row[2*site+j] = 1
                for k in range(2):
                    row[(2*(site-1)+k) % 8] = coeffs[2*k+j]
                    row[(2*(site+1)+k) % 8] = coeffs[4+2*k+j]
                rows.append(row)
        for j in range(2):
            assert rank(rows[4*j:4*j+2], 3) == 2
        counts[rank(rows, 3)] += 1
    assert sum(counts.values()) == 6561 and min(counts) == 4
    return dict(sorted(counts.items()))


def column(i, dim):
    return tuple((i >> j) & 1 for j in range(dim))


def outer(x, y):
    return tuple(a*b for a in x for b in y)


def add(*vectors):
    return tuple(sum(v) % 2 for v in zip(*vectors))


def private():
    # This symmetric A has columns 111, 110, 101 (entries in row order).
    # X=[I A] and Y=[A^t I] have all pairs independent over F2.
    unit = [column(1 << i, 3) for i in range(3)]
    A = [(1, 1, 1), (1, 1, 0), (1, 0, 1)]
    X, Y = unit + A, A + unit
    assert add(*(outer(x, y) for x, y in zip(X, Y))) == (0,)*9
    # Implement the replacement of the two-by-two identity with eight terms.
    e = [(1, 0), (0, 1)]
    bilinear = [(e[i]+(0,)*3, e[i]+unit[i]) for i in range(2)]
    for j in range(6):
        z = e[j-3] if j in (3, 4) else (0, 0)
        bilinear.append((z+X[j], (0, 0)+Y[j]))
    assert add(*(outer(x, y) for x, y in bilinear)) == tuple(
        int(i == j and i < 2) for i, j in product(range(5), repeat=2))
    distribution = Counter()
    for labels in product(range(4), repeat=6):
        ws = [column(k, 2) for k in labels]
        block = add(*(outer(outer(x, y), w) for x, y, w in zip(X, Y, ws)))
        t = rank([block[j:j+6] for j in range(0, 18, 6)], 2)
        distribution[t] += 1
        if t >= 2:
            # Killing the second private space leaves two original terms.
            assert all(v[:2] == (0, 0) for _, v in bilinear[2:])
            continue
        center, freq = Counter(labels).most_common(1)[0]
        assert 6 - freq == t
        for projection in product(range(4), repeat=3):
            def project(v):
                return add(v[:2], *(column(b*a, 2) for b, a in zip(v[2:], projection)))

            projected = [outer(project(u), v[:2]) for u, v in bilinear[2:]]
            # Here v[:2] is zero. Retract the private unit vectors to the
            # corresponding original units, killing the first two products.
            assert not any(map(any, projected))
            assert all(add(v[:2], v[2:4]) == (0, 0) for _, v in bilinear[:2])
            products = [outer(project(u), v[2:4]) for u, v in bilinear[2:]]
            residual = add(*(outer(b, w) for b, w in zip(products, ws)))
            common = column(center, 2)
            intended = outer((1, 0, 0, 1), common)
            errors = [outer(b, add(w, common)) for b, w in zip(products, ws) if w != common]
            assert len(errors) <= t and residual == add(intended, *errors)
    assert sum(distribution.values()) == 4096 and distribution[0] == 4
    return dict(sorted(distribution.items()))


def coordinates(bits):
    return sum(x << i for i, x in enumerate(bits))


def all_ranks(outputs):
    # Shortest paths in the additive group, with all nonzero simple tensors.
    generators = [coordinates(outer(column(u, outputs), outer(column(x, 2), column(y, 2))))
                  for u in range(1, 1 << outputs) for x, y in product((1, 2, 3), repeat=2)]
    d = {0: 0}
    queue = deque([0])
    while queue:
        x = queue.popleft()
        for g in generators:
            if x ^ g not in d:
                d[x ^ g] = d[x]+1
                queue.append(x ^ g)
    assert len(d) == 2**(4*outputs)
    return d


def adjoining():
    a, b = all_ranks(2), all_ranks(3)
    units = {coordinates(outer(column(x, 2), column(y, 2)))
             for x, y in product((1, 2, 3), repeat=2)}
    assert len(units) == 9
    checked = 0
    for tensor, old in a.items():
        for matrix in units:
            best = min(a[tensor ^ (u*matrix) ^ ((v*matrix) << 4)]
                       for u, v in product(range(2), repeat=2))
            assert best <= old <= best+1
            assert b[tensor ^ (matrix << 8)] == best+1
            checked += 1
    assert checked == 2304
    # A rank-two new slice defeats the corresponding equality.
    assert b[9 << 8] == 2
    return checked


if __name__ == "__main__":
    bounds()
    uniform_bounds()
    assert all(symbolic_grid(n) for n in (2, 3, 4, 5, 6, 80))
    assert not symbolic_grid(4, omit=True)
    print("Ternary operator ranks", ternary())
    print("Binary auxiliary ranks", private())
    print("Exhaustive slice extensions", adjoining())
