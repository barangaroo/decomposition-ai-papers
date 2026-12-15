"""Check the short-vector and endpoint estimates using integer Gram data."""
from fractions import Fraction as Q
from math import isqrt
import sys


def dot(a, b, g):
    return sum(a[i] * g[i][j] * b[j] for i in range(2) for j in range(2))


def norm(a, g):
    return dot(a, a, g)


def allowed_dot(norm_a, norm_b, lattice_min):
    limit = isqrt(norm_a * norm_b)
    return [t for t in range(-limit, limit + 1)
            if norm_a + norm_b - 2*t == 0 or norm_a + norm_b - 2*t >= lattice_min]


def gram_witness(n, m, inner, y, minimum, max_gap, target_overlap):
    g = ((minimum, inner), (inner, m))
    v = (2, 1)
    yy = norm(y, g)
    assert norm(v, g) == n
    assert norm(tuple(v[i] - 2*y[i] for i in range(2)), g) <= max_gap
    if target_overlap:
        assert 4*dot(v, y, g) >= n
        if 4*dot(v, y, g) == n:
            assert (24-2)*minimum > 2*(24-1)*yy
    # When M >= 4*yy, Cauchy-Schwarz proves the constraint directly.
    for length in range(minimum, int(4*yy)+1, 2):
        for a in allowed_dot(length, minimum, minimum):
            for b in allowed_dot(length, m, minimum):
                if a == minimum == length and b != inner:
                    continue  # x = u
                if b == m == length and a != inner:
                    continue  # x = w
                assert 2*(y[0]*a + y[1]*b) <= length, (length, a, b, y)


def radial_tests(dimension, minimum, max_norm, diameter2):
    exceptional = set()
    for n in range(minimum, max_norm+1, 2):
        assert Q(n, 4) < diameter2
        assert (dimension-2)*minimum > 2*(dimension-1)*Q(n,16)
        for m in range(minimum, n//4+1, 2):
            for t in allowed_dot(n, m, minimum):
                if t <= 2*m:
                    continue
                # The norm of v-2x must also be a possible lattice norm.
                norm_diff = n + 4*m - 4*t
                if norm_diff >= minimum:
                    exceptional.add((n,m,t))
                elif norm_diff == 0:
                    assert n == 4*m and t == 2*m
    return exceptional


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    assert radial_tests(24,4,26,8) == {(24,4,9), (26,4,9)}
    assert radial_tests(8,2,12,4) == set()

    for n, w_norm, gap in [(24,4,Q(32,5)), (26,6,Q(162,25))]:
        gram_witness(n,w_norm,1,(Q(2,5),Q(2,5)),4,gap,True)
        assert gap < 8

    for n, minimum, t, diam2 in [(28,4,Q(2,9),8), (14,2,Q(1,4),4)]:
        assert 4*t*t*n < minimum+2
        assert (1-2*t)**2*n < diam2*Q(7,6)
        max_pairing = isqrt(n*minimum)
        assert 2*t*(max_pairing-1) <= minimum
        inner = max_pairing-2*minimum
        assert n+4*minimum-4*max_pairing == minimum
        gram_witness(n,minimum,inner,(Q(1,3),Q(1,3)),minimum,diam2*Q(7,6),False)

    try:
        gram_witness(26,6,1,(Q(41,100),Q(41,100)),4,8,True)
    except AssertionError:
        pass
    else:
        raise AssertionError("Corrupted witness accepted")
    assert 7**12 == 13_841_287_201 and 7**4 == 2401
    print("Both short-shell lists, exceptional witnesses and terminal shells checked.")
    print("The corrupted witness was rejected.")


if __name__ == "__main__":
    main()
