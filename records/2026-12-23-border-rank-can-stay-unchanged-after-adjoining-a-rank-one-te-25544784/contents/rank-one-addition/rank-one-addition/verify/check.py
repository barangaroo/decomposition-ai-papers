"""Integer checks for the cyclic construction. Python 3.8+, no dependencies."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from itertools import product
from math import gcd

R = 28
B = (1, 4, 11, 16, 20, 21, 23, 25, 26)
U = (2, 5, 8)
Z = (7, 10)
G = tuple(range(R))
H = tuple(i for i in G if i and i not in Z)
# Two right factors for each doubled label in B, in order (paper, Table 7).
PAIRS = ((4, 26), (11, 25), (1, 21), (11, 21), (1, 11),
         (16, 26), (20, 26), (1, 21), (1, 23))
# Integer powers in the chart v_1 = 1, v_26 = s.
POWERS = (0, -1, 6, 23, 3, 12, 2, -8, 1)


def determinant(a):
    """Fraction-free integer elimination with row swaps."""
    a = [list(row) for row in a]
    n = len(a)
    assert n and all(len(row) == n for row in a)
    previous, sign = 1, 1
    for k in range(n - 1):
        r = next((i for i in range(k, n) if a[i][k]), None)
        if r is None:
            return 0
        if r != k:
            a[k], a[r] = a[r], a[k]
            sign *= -1
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j], rem = divmod(a[i][j] * pivot - a[i][k] * a[k][j], previous)
                assert rem == 0
        previous = pivot
    return sign * a[-1][-1]


def frequency(b=B, u=U, z=Z, exponents=(0, 3, 1), targets=(0, 6, 2)):
    assert len(b) == 9 and len(u) == 3 and len(z) == 2
    assert len(exponents) == len(targets) == 3
    assert len(set(b + u + (0,))) == 13
    assert set(b + u) <= set(G) and set(z) == set(Z)
    assert {(i + j) % R for i, j in product(b, repeat=2)} == set(H)
    assert set(z) <= {(i + j) % R for i, j in product(u, repeat=2)}
    blocks = (b, u, (0,))
    slots = [(i, k) for k, labels in enumerate(blocks) for i in labels]
    levels = {g: t for labels, t in zip((H, z, (0,)), targets) for g in labels}
    nonzero = [0] * 3
    count = 0
    for g, (i, k), (j, l) in product(G, slots, slots):
        expected = (i + j) % R == g and k == l and g in (H, z, (0,))[k]
        arrives = (i + j - g) % R == 0
        valuation = exponents[k] + exponents[l] - levels[g]
        assert not arrives or valuation >= 0
        assert (arrives and valuation == 0) == expected
        if expected:
            nonzero[k] += 1
        count += 1
    assert nonzero == [81, 5, 1] and count == 4732
    return count, sum(nonzero)


def points(pairs=PAIRS, powers=POWERS):
    assert len(B) == len(set(B)) == len(pairs) == len(powers)
    rules = dict(zip(B, pairs))
    rows = []
    for i, (j, k) in rules.items():
        assert j in B and k in B and (2 * i - j - k) % R == 0
        if i != 16:
            rows.append([2 * (i == t) - (j == t) - (k == t) for t in B[1:]])
    for start in B:
        seen = {start}
        for _ in B:
            seen.update(y for x in tuple(seen) for y in rules[x])
        assert seen == set(B)
    index = abs(determinant(rows))
    assert index == R
    p = dict(zip(B, powers))
    assert p[1] == 0 and p[26] == 1
    for i, (j, k) in rules.items():
        if i not in (16, 25):
            assert 2 * p[i] == p[j] + p[k]
    assert 2 * p[25] - p[1] - p[21] == -R
    assert gcd(26 - 1, R) == 1
    assert all((25 * p[i] - i + 1) % R == 0 for i in B)
    return index


def multiplier(b=B, omitted=(0, 7, 10)):
    columns = [{(h - i) % R for h in omitted} for i in b]
    assert len(columns) == 9 and all(len(c) == 3 for c in columns)
    indices = set(columns[0])
    for _ in columns:
        for column in columns:
            if indices.intersection(column):
                indices.update(column)
    assert indices == set(G) - set(b) - {0}
    assert set().union(*columns) == indices
    return len(indices)


if __name__ == "__main__":
    assert frequency() == (4732, 87)
    print("All 4732 coordinates agree, with 87 nonzero entries.")
    assert points() == 28 and multiplier() == 18
    print("The relation determinant has absolute value 28 and 18 coefficients are linked.")
