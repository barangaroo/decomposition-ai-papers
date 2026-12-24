"""Coordinate identities for the 25-dimensional cubic.

The target is given by slices, independently of the grid construction used
to make the decompositions. All numbers are integers after rescaling.
"""
from collections import defaultdict
from itertools import product

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


# Order a11,a12,a13,a21,a22,a23,a31,a32,corner,b11,...,b32.
# These rows are four times the vectors in the construction.
ROWS = (
    (4, 2, 0, 0, 2, 2, 0, 0), (4, 2, 0, 0, 2, -2, 0, 0),
    (4, 1, 1, 0, 2, 0, 0, 0), (4, 2, 0, 0, -2, 2, 0, 0),
    (4, 2, 0, 0, -2, -2, 0, 0), (4, 1, 1, 0, -2, 0, 0, 0),
    (4, 1, -1, 0, 0, 2, 0, 0), (4, 1, -1, 0, 0, -2, 0, 0),
    (4, 0, 0, 0, 0, 0, 0, 0),
    (4, 2, 0, 0, 0, 0, 2, 2), (4, 2, 0, 0, 0, 0, 2, -2),
    (4, 1, 0, 1, 0, 0, 2, 0), (4, 2, 0, 0, 0, 0, -2, 2),
    (4, 2, 0, 0, 0, 0, -2, -2), (4, 1, 0, 1, 0, 0, -2, 0),
    (4, 1, 0, -1, 0, 0, 0, 2), (4, 1, 0, -1, 0, 0, 0, -2),
)


def target(index, rows=ROWS):
    """One entry of sixteen times the tensor."""
    a, b, c = sorted(index)
    if c < 8:
        return 16 * int(a == b == c and a in (1, 2, 3))
    if b >= 8:
        return 0
    return rows[c - 8][a] * rows[c - 8][b]


def basis(j):
    return tuple(int(i == j) for i in range(25))


def lin(*terms):
    return tuple(sum(c * x[i] for c, x in terms) for i in range(25))


def data():
    w, d, a, b, g, h, p, q = map(basis, range(8))
    alpha = (1, 1, -2)
    squares = {}
    for side, (u, r, s) in enumerate(((a, g, h), (b, p, q))):
        for i, j in product(range(3), repeat=2):
            t = lin((4, w), (int(i < 2) + int(j < 2), d),
                    (int(i < 2) - int(j < 2), u),
                    ((2, -2, 0)[i], r), ((2, -2, 0)[j], s))
            coeff = squares.setdefault(t, [0, 0])
            assert coeff[side] == 0
            coeff[side] = -2 * alpha[i] * alpha[j]
    assert len(squares) == 17
    assert list(squares.values()).count([-8, -8]) == 1
    return squares


def entries(terms):
    values = defaultdict(int)
    for weight, x, y, z in terms:
        support = [[(i, a) for i, a in enumerate(v) if a] for v in (x, y, z)]
        for (i, u), (j, v), (k, w) in product(*support):
            values[i, j, k] += weight * u * v * w
    return {k: v for k, v in values.items() if v}


def decompositions(axis=basis, shift=1, opening=512):
    """Return ordinary terms for 16 T and weighted cubes for 2048 T."""
    d, a, b = (basis(j) for j in (1, 2, 3))
    ordinary = [(16, lin((1, d), (1, a), (1, b)), d, d)]
    symmetric = [(opening, lin((1, a), (1, b))), (2048, d)]
    for j, (t, (u, v)) in enumerate(data().items(), start=8):
        e = axis(j)
        ordinary.extend(((1, lin((1, e), (u, a), (v, b)), t, t),
                         (1, t, e, t), (1, t, t, e)))
        z4 = lin((4, e), (shift * (u - v), a), (shift * (v - u), b))
        symmetric.extend(((1, lin((4, t), (1, z4))),
                          (-1, lin((4, t), (-1, z4))), (-2, z4)))
    return ordinary, symmetric


def verify(axis=basis, shift=1, opening=512, rows=ROWS):
    ob, sy = decompositions(axis, shift, opening)
    assert len(ob) == 52 and len(sy) == 53
    assert all(len(x) == 25 for _, *vectors in ob + sy for x in vectors)
    full = entries(ob)
    cubes = entries([(c, z, z, z) for c, z in sy])
    for ijk in product(range(25), repeat=3):
        value = target(ijk, rows)
        assert full.get(ijk, 0) == value, ("ordinary", ijk)
        assert cubes.get(ijk, 0) == 128 * value, ("symmetric", ijk)
    assert len(full) == len(cubes) == 774
    return len(full)


if __name__ == "__main__":
    count = verify()
    print(f"Both decompositions agree at all 25^3 entries, including {count} nonzero entries.")
