"""Computational result 8, first implementation: binary witnesses, rank over F_3.

For each order d = 3..12 the file binary_witnesses.txt gives r - 1 points of the
Segre cone of (R^2)^{(x) d} and a velocity, with r = floor(2^d/(d+1)).  The program
forms the d+1 spanning vectors of the affine tangent space at each point and the d
second-order vectors N_v(P) at the first (marked) point, and asserts that these
(r-1)(d+1) + d = r(d+1) - 1 integer vectors have full rank modulo 3.

A vector of {0, 1, -1} entries is stored as two disjoint integers whose bits mark
+1 and -1.  Bit j of a coordinate index selects the entry in the j-th binary factor.
Elimination pivots on the highest nonzero coordinate.  Standard library only.
"""
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")

# digit -> (point vector w, tangent vector dw) in one binary factor
BASIS = {
    "0": ((1, 0), (0, 1)),
    "1": ((1, 1), (0, 1)),
    "2": ((1, -1), (0, 1)),
    "3": ((0, 1), (1, 0)),
}
ZERO = (0, 0)


def add(left, right):
    """Sum of two F_3 vectors in the two-bitplane encoding."""
    a, b = left
    c, d = right
    cancel = (a & d) | (b & c)
    return ((a ^ c) & ~cancel) | (b & d), ((b ^ d) & ~cancel) | (a & c)


def scale(row, sign):
    return ZERO if sign == 0 else row if sign == 1 else row[::-1]


def append_mode(row, vector, stride):
    hi, lo = scale(row, vector[1])
    return add(scale(row, vector[0]), (hi << stride, lo << stride))


def product_row(point, replace=None, velocity=None):
    """Tensor product of the factor vectors, computed in F_3[s]/(s^2).

    replace=j substitutes the tangent vector in factor j.  With a velocity the
    coefficient of s is returned, i.e. the derivative along the velocity.
    """
    value, slope = (1, 0), ZERO
    for j, tag in enumerate(point):
        x, dx = BASIS[tag]
        if j == replace:
            x, dx = dx, (0, 0)
        if velocity is not None:
            slope = add(append_mode(slope, x, 1 << j),
                        scale(append_mode(value, dx, 1 << j), velocity[j]))
        value = append_mode(value, x, 1 << j)
    return value if velocity is None else slope


def rows(velocity, points):
    d = len(velocity)
    for point in points:
        yield product_row(point)
        for j in range(d):
            yield product_row(point, j)
    v = [1 if sign == "+" else -1 for sign in velocity]
    for j in range(d):
        yield product_row(points[0], j, v)


def rank(vectors):
    pivots = {}
    for a, b in vectors:
        assert not a & b
        while a | b:
            index = (a | b).bit_length() - 1
            if index not in pivots:
                pivots[index] = (b, a) if b >> index else (a, b)
                break
            row = pivots[index]
            a, b = add((a, b), row if b >> index else row[::-1])
    return len(pivots)


def check(line, expected_d):
    tag, velocity, *points = line.split()
    d = int(tag)
    assert d == expected_d
    r = (1 << d) // (d + 1)
    assert len(points) == r - 1
    assert all(len(p) == d and set(p) <= set(BASIS) for p in points)
    assert len(velocity) == d and set(velocity) <= set("+-")
    observed = rank(rows(velocity, points))
    assert observed == r * (d + 1) - 1, (d, r, observed)
    return d, r, observed


def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("binary_witnesses.txt")
    lines = path.read_text().splitlines()
    assert len(lines) == 10
    for d, line in enumerate(lines, 3):
        print("order %d rank %d boundary rank %d" % check(line, d), flush=True)
    print("binary boundary ranks r(d+1)-1 attained for d = 3..12 (rank over F_3)")


if __name__ == "__main__":
    main()
