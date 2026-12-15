"""Construct a single dyadic tensor across several cuts with different orientations."""
from fractions import Fraction
from itertools import product
from math import prod

from simultaneous import cuts, flatten_rank


def same_split(support, left, reference):
    part = support.intersection(reference)
    return bool(part) and part != support and support.intersection(left) in (
        part, support - part)


def filter_matrix(g, p):
    """Coefficients in increasing order. Test g | (1-X^p) over the integers."""
    assert g[0] == 1 and 1 < len(g) <= p and all(abs(c) <= 1 for c in g)
    work = [1] + [0] * (p-1) + [-1]
    for i in range(p - len(g) + 2):
        coeff = work[i]
        for j, value in enumerate(g):
            work[i+j] -= coeff * value
    assert not any(work) and g[-1]
    return [[g[(j-i) % p] if (j-i) % p < len(g) else 0
             for j in range(p)] for i in range(p)]


def blocks(p, a):
    # Rows of the initial block. Rotate the columns for each later block.
    initial = {
        9: {
            2: ["+---0+0+0", "0+0+---0+", "-0+0+0+--"],
            7: ["+0+000000", "0++-00000", "00+0-0000"],
            4: ["+0+0++000", "0+000-+00", "00+-000-0"],
            5: ["++0--0000", "0+000+000", "00+++0-00"],
        },
        10: {
            3: ["+--00+--00", "0+00+-00+0", "00+--00+--", "-00+00+00+", "0+00+-00+0"],
            7: ["+0++000000", "0+++-00000", "00++0+0000", "000+0+-000", "0000++0+00"],
        },
    }[p][a]
    return [[{"0": 0, "+": 1, "-": -1}[c] for c in row[-j:] + row[:-j]]
            for j in range(0, p, len(initial)) for row in initial]


def build(order, labels, reference, B, a, p, d):
    # The selected labels have exactly p joint values. Additional labels stay intact.
    assert d >= 1 and 0 < a < p
    assert len(B) == p and all(len(row) == p for row in B)
    assert prod(size for size, support in labels) == p
    assert all(same_split(s, reference, reference) for _, s in labels)
    words = list(product(*(range(size) for size, _ in labels)))
    assert all(B[i][i] == 1 for i in range(p))
    assert all(type(B[i][j]) is int and B[i][j] in (-1, 0, 1)
               and (not B[i][j] or (j-i) % p <= p-a)
               for i in range(p) for j in range(p))
    assert flatten_rank({(i, j): B[i][j] for i in range(p) for j in range(p)}, (0,)) == a
    H = [[Fraction(2) ** ((i-j)*d) * B[i][j] for j in range(p)] for i in range(p)]
    Z = {}
    for i, x in enumerate(words):
        for j, y in enumerate(words):
            ix = tuple(tuple((x if party in reference else y)[l]
                             for l, (_, support) in enumerate(labels) if party in support)
                       for party in range(order))
            if H[i][j]:
                assert ix not in Z
                Z[ix] = H[i][j]
    return Z


def intact(Z, size, support):
    return {tuple(word + ((i,) if j in support else ()) for j, word in enumerate(ix)): z
            for i in range(size) for ix, z in Z.items()}


def check_product(order, labels, reference, B, a, p, d, extra):
    parties = set(range(order))
    assert set() < reference < parties
    assert all(type(size) is int and size >= 2 and set() < support <= parties
               for size, support in labels + extra)
    Z = build(order, labels, reference, B, a, p, d)
    Y = {((),)*order: 1}
    for size, support in labels + extra:
        Y = intact(Y, size, support)
    for size, support in extra:
        Z = intact(Z, size, support)
    assert len(Y) == prod(size for size, _ in labels + extra)
    D, M = 1 << (d * (p-a)), 1 << (d * p)
    error2 = 0
    for ix in Y.keys() | Z.keys():
        z = D * Z.get(ix, 0)
        assert z.denominator == 1
        residue = (D * Y.get(ix, 0) - int(z) + M//2) % M - M//2
        error2 += residue**2
    assert error2 * (4**d - 1) <= D**2 * len(Y)
    assert 4 * len(Y)**2 <= 4**d - 1
    simultaneous = 0
    for side in cuts(order):
        if all(same_split(support, side, reference) for _, support in labels):
            assert p * flatten_rank(Z, side) == a * flatten_rank(Y, side)
            simultaneous += 1
    assert simultaneous > 0
    return simultaneous


if __name__ == '__main__':
    count = 0
    # Independent flips of two or three pairs test partial transposes.
    # The spare party participates in a further label overlapping the chosen ones.
    for sizes in [(2,), (3,), (5,), (2, 2), (2, 3), (2, 2, 2), (2, 5), (3, 3)]:
        p = prod(sizes)
        h = 2 * len(sizes) + 1
        labels = [(s, {2*j, 2*j+1}) for j, s in enumerate(sizes)]
        extra = [(2, {0, 1, h-1})]
        filters = [[1] * p, [1, -1]]
        if p == 8:
            filters += [[1, -1, 1, -1], [1, -1, 0, 0, 1, -1]]
        matrices = [(filter_matrix(g, p), p + 1 - len(g)) for g in filters]
        if p in (9, 10):
            for a in ((2, 4, 5, 7) if p == 9 else (3, 7)):
                matrices.append((blocks(p, a), a))
        for B, a in matrices:
            tested = check_product(h, labels, set(range(0, h-1, 2)), B, a, p, 10, extra)
            assert tested == 2**len(sizes)
            count += tested
    print(count, 'product cuts checked')
