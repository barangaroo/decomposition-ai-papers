"""Exact arithmetic for a single tensor used across all cuts. Run with python3."""
from fractions import Fraction
from itertools import combinations, product

from check import witness


def cuts(order):
    # Give the side containing party zero, taking each unordered cut once.
    for size in range(order - 1):
        for rest in combinations(range(1, order), size):
            yield (0,) + rest


def flatten_rank(entries, side):
    # Removing zero rows/columns allows small sparse witnesses at higher orders.
    rows = {}
    cols = {}
    coordinates = {}
    for ix, value in entries.items():
        if value:
            left = tuple(ix[j] for j in side)
            right = tuple(x for j, x in enumerate(ix) if j not in side)
            coordinates[rows.setdefault(left, len(rows)),
                        cols.setdefault(right, len(cols))] = value
    pivot = {}
    vectors = [{} for _ in rows]
    for (i, j), value in coordinates.items():
        vectors[i][j] = Fraction(value)
    for row in vectors:
        while row:
            j = min(row)
            if j not in pivot:
                pivot[j] = row
                break
            scale = row[j] / pivot[j][j]
            for h, value in pivot[j].items():
                row[h] = row.get(h, 0) - scale * value
                if not row[h]:
                    del row[h]
    return len(pivot)


def inspect(Z, n, order, b, q):
    D, M = 1 << b, 1 << (q + b)
    assert n >= 1 and order >= 2 and b > 0 and q > 0
    assert all(type(ix) is tuple and len(ix) == order
               and all(type(i) is int and 0 <= i < n for i in ix)
               and type(value) in (int, Fraction) and (D * value).denominator == 1
               for ix, value in Z.items())
    target = {(i,) * order: D for i in range(n)}
    error2 = 0
    for ix in Z.keys() | target.keys():
        e = (target.get(ix, 0) - int(D * Z.get(ix, 0)) + M // 2) % M - M // 2
        error2 += e * e
    return (tuple(flatten_rank(Z, side) for side in cuts(order)),
            Fraction(error2, D * D * n))


def cycle(n, t):
    """Sum cubes of n vectors spanning only n-1 dimensions."""
    assert n >= 3 and t > 0
    Z = {}
    for i in range(n):
        a = Fraction(1, 1 << t) if i < n - 1 else 1 << ((n - 1) * t)
        for bits in product(range(2), repeat=3):
            ix = tuple((i + bit) % n for bit in bits)
            Z[ix] = Z.get(ix, 0) + (-a) ** sum(bits)
    return Z


def isolated(n, order, b, q, side):
    A = witness(n, b, q)
    return {tuple(i if j in side else l for j in range(order)):
            Fraction(z, 1 << b)
            for i, row in enumerate(A) for l, z in enumerate(row) if z}


def test():
    singles = cycles = 0
    for n in range(2, 10):
        for k in range(1, n):
            # Saturation at rank k.
            b, q = 10 * (n - k), 10 * k
            for order in range(3, 6):
                sides = list(cuts(order))
                for side in sides:
                    Z = isolated(n, order, b, q, side)
                    ranks, error = inspect(Z, n, order, b, q)
                    assert ranks[sides.index(side)] == k
                    assert all(r >= n for s, r in zip(sides, ranks) if s != side)
                    assert error * 4 * n * n <= 1
                    singles += 1
    for n in range(3, 17):
        for t in range(1, 11):
            a2 = Fraction(1, 1 << (2 * t))
            Z = cycle(n, t)
            ranks, error = inspect(Z, n, 3, 3*t, (n-1)*t)
            assert ranks == (n-1,) * 3
            assert error == Fraction(n-1, n) * ((1 + a2) ** 3 - 1)
            cycles += 1
    Z = cycle(4, 6)
    ranks, error = inspect(Z, 4, 3, 18, 18)
    assert ranks == (3, 3, 3) and 32**2 * error <= 1
    print(singles, 'single-cut witnesses;', cycles, 'cycles')
    print('n=4, b=q=18:', ranks, 'relative squared error', error)


if __name__ == '__main__':
    test()
