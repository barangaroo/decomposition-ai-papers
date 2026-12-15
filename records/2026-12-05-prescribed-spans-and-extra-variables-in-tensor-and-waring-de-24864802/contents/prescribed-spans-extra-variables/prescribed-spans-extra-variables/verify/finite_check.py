"""Exact meet-in-the-middle checks using literal tensor coordinates over prime fields."""
from itertools import combinations_with_replacement, product
from math import prod


def rank(rows, prime):
    pivots = {}
    for row in rows:
        row = list(row)
        for i in range(len(row)):
            if not row[i]:
                continue
            if i not in pivots:
                inv = pow(row[i], -1, prime)
                pivots[i] = [(x * inv) % prime for x in row]
                break
            row = [(x - row[i] * y) % prime for x, y in zip(row, pivots[i])]
    return len(pivots)


def combinations(columns, prime):
    for coeffs in product(range(prime), repeat=len(columns)):
        yield coeffs, tuple(sum(c * x for c, x in zip(coeffs, row)) % prime
                            for row in zip(*columns))


def check(prime, dimension, degree, weights, expected):
    points = [v for v in product(range(prime), repeat=dimension)
              if next((x for x in v if x), 0) == 1]
    indices = list(combinations_with_replacement(range(dimension), degree))
    columns = [tuple(prod(v[i] for i in coord) % prime for coord in indices)
               for v in points]
    e1, e2 = [tuple(int(i == j) for i in range(dimension)) for j in (0, 1)]
    c1, c2 = [columns[points.index(tuple(v))] for v in (e1, e2)]
    target = tuple((weights[0] * x + weights[1] * y) % prime for x, y in zip(c1, c2))
    split = len(columns) // 2
    lookup = {}
    for coeffs, value in combinations(columns[:split], prime):
        lookup.setdefault(value, []).append(coeffs)
    matches = []
    for right, value in combinations(columns[split:], prime):
        difference = tuple((x - y) % prime for x, y in zip(target, value))
        for left in lookup.get(difference, []):
            indices = [i for i, x in enumerate(left + right) if x]
            if rank([columns[i] for i in indices], prime) == len(indices):
                matches.append((len(indices), rank([points[i] for i in indices], prime)))
    shortest = min(length for length, span in matches if span == dimension)
    assert shortest == expected, (shortest, expected)
    assert min(length for length, _ in matches) == sum(bool(x) for x in weights)
    print(f'F_{prime}, dimension {dimension}, degree {degree}, weights {weights}: '
          f'irredundant (length, factor span dimension) {sorted(matches)}')


if __name__ == '__main__':
    check(2, 2, 1, (1, 0), 2)
    check(2, 3, 2, (1, 0), 6)
    check(2, 3, 2, (1, 1), 5)
    check(2, 4, 3, (1, 1), 13)
    check(3, 3, 4, (1, 1), 11)
    check(3, 3, 4, (1, 2), 12)
