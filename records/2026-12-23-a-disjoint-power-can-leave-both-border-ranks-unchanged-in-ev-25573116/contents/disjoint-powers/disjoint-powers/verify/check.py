"""Exact examples for the disjoint-power construction. Python 3.8+, standard library."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from itertools import combinations_with_replacement, product
from math import comb, isqrt, prod


def old_indices(capacity, width):
    return [a for a in product(*(range(s+1) for s in capacity)) if 0 < sum(a) <= width]


def evaluate(x, a):
    return prod(t**m for t, m in zip(x, a))


def reduce_index(capacity, word):
    return tuple(0 if q == 0 else 1+(q-1) % s
                 for q, s in zip(map(sum, zip(*word)), capacity))


def small(d, capacity, width, order=None):
    assert d >= 3 and width in (1, 2) and (d-1)*width >= 3
    assert all(1 <= s <= width for s in capacity) and sum(capacity) == d*width+1
    axes = [(0, 1) if s == 1 else (0, -1, 1) for s in capacity]
    labels = list(product(*axes))[1:]
    powers = [old_indices(capacity, j*width) for j in range(1, d+1)]
    old, masks = powers[0], powers[-2]
    r, v, h = len(labels), len(old), len(masks)
    assert r == v+h+1 and len(powers[-1]) == r-1
    assert all(len(powers[j-1])+len(powers[d-j-1]) == r-1 for j in range(1, d))
    rows = {a: tuple(evaluate(x, a) for x in labels) for a in powers[-1]}
    # Each nonzero coordinate contributes -1 for a binary axis or -1/2
    # for a ternary axis, with a global minus sign after deleting zero.
    scale = 2**capacity.count(2)
    weights = [-prod(-1 if t else s for t, s in zip(x, capacity)) for x in labels]
    assert sum(weights) == scale and all(weights)
    assert all(sum(c*u for c, u in zip(weights, row)) == 0 for row in rows.values())
    count = 0
    for j in range(1, d+1):
        seen = set()
        reference = {}
        differentials = []
        for word in product(old, repeat=j):
            a = reduce_index(capacity, word)
            assert a in rows
            entries = tuple(prod(t) for t in zip(*(rows[b] for b in word)))
            assert entries == rows[a]
            if j == d-1 and tuple(sorted(word)) == word:
                if a in reference:
                    differentials.append((word, reference[a]))
                else:
                    reference[a] = word
            seen.add(a)
            count += 1
        assert seen == set(powers[j-1])
        if j == d-1:
            assert len(reference) == h
            assert j in (2, 3)
            visited = set()
            for l in range(r) if order is None else order:
                visited.add(tuple(rows[i][l] for i in old))
                # At degree 2 or 3, antisymmetric differences with steps 1,2
                # cancel the possible cubic term and give 12 times the derivative.
                matrix = []
                for q, w in differentials:
                    def slope(i):
                        def f(t):
                            return (prod(rows[b][l]+t*(b == i) for b in q) -
                                    prod(rows[b][l]+t*(b == i) for b in w))
                        return 8*(f(1)-f(-1))-f(2)+f(-2)
                    matrix.append([slope(i) if i in q or i in w else 0 for i in old])
                assert rank(matrix, 1009) == v-1
            assert len(visited) == r
    # Duals scaled by 2 per ternary factor. For every positive mask a, the
    # coefficient of the origin in the interpolation formula is harmless.
    def dual(s, m, t):
        if m == 0:
            return s * int(t == 0)
        if s == 1:
            return 1 if t else -1
        if m == 1:
            return t
        return 1 if t else -2
    for a in masks:
        y = [prod(dual(s, m, t) for s, m, t in zip(capacity, a, x)) for x in labels]
        # The coefficient of z_a in the vector attached to x is y[x]/weights[x].
        for b in masks:
            assert sum(c*u for c, u in zip(y, rows[b])) == scale*int(a == b)
    # Constant coefficient including the scalar. Every ordered word of d-1
    # old letters contributes once per position of the mask.
    return v, h, r, count, d*v**(d-1)+1


def rank(rows, p):
    assert p > 1 and all(p % j for j in range(2, isqrt(p)+1))
    basis = {}
    for row in rows:
        v = [x % p for x in row]
        for i, a in enumerate(v):
            if a:
                if i not in basis:
                    u = pow(a, -1, p)
                    basis[i] = [(u*x) % p for x in v[i:]]
                    break
                v[i:] = [(x - a*y) % p for x, y in zip(v[i:], basis[i])]
    return len(basis)


def grid(m, n, p=1009):
    assert m+1 <= n <= 2*m-2
    d = m+n-1
    X, Y = 2*m, 3*n-1
    old = [(1, 0), (2, 0), (0, 1), (0, 2), (0, 3)]
    labels = [(x, y) for x in range(X) for y in range(Y) if x or y]
    weights = [(-1)**(x+y+1)*comb(X-1, x)*comb(Y-1, y) for x, y in labels]
    assert len(labels) == X*Y-1 and all(weights) and sum(weights) == 1
    loc = [tuple(evaluate(a, b) for b in old) for a in labels]
    assert len(set(loc)) == len(labels)
    seen = set()
    sizes = []
    for j in range(1, d+1):
        # Exponent pairs before reduction by the node equations.
        indices = {tuple(map(sum, zip(*w))) for w in combinations_with_replacement(old, j)}
        assert all(i < X-1 or k < Y-1 for i, k in indices)
        seen |= indices
        rows = [[x**i*y**k for x, y in labels] for i, k in sorted(indices)]
        assert all(sum(a*b for a, b in zip(weights, row)) == 0 for row in rows)
        sizes.append(rank(rows, p))
        if j == 2:
            assert rank(([x**i*y**k for x, y in labels] for i, k in sorted(seen)), p) == 16
    assert sizes[:1] == [5] and sizes[-2:] == [X*Y-7, X*Y-2]
    if m+2 <= n <= 2*m-3:
        assert sizes[-3] == X*Y-18
    return tuple(sizes)


if __name__ == "__main__":
    assert small(3, (2, 2, 2, 1), 2) == (13, 39, 53, 2379, 508)
    assert small(4, (1, 1, 1, 1, 1), 1) == (5, 25, 31, 780, 501)
    print("Old words 2379 and 780. Constant entries with value one 508 and 501.")
    assert grid(3, 4) == (5, 14, 28, 46, 59, 64)
    assert grid(5, 7) == (5, 14, 28, 47, 71, 100, 133, 163, 182, 193, 198)
    print("Integer grid moments vanish. All tabulated ranks agree modulo 1009.")
