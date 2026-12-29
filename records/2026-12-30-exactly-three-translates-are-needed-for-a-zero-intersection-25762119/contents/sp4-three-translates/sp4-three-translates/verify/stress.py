"""Test the rank shortcut against coefficient matrices for rational symplectic moves."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from math import lcm
from random import Random
import sys

if not __debug__:
    sys.exit("Run without -O.")

from flint import fmpq_mat
import barcode
import charts


def matrices():
    identity = fmpq_mat([[int(i == j) for j in range(4)] for i in range(4)])
    g = fmpq_mat(barcode.G)
    yield identity
    yield g
    yield g*g
    # Shear through the f1,e1 plane. The third label is dependent but distinct.
    yield fmpq_mat([[1, 0, 1, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
    # A rank-two unipotent orbit in the Lagrangian plane of the f's at node 1.
    yield fmpq_mat([[1, -1, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 1, 1]])
    rng = Random(902016)
    J = g*g
    for length in range(1, 11):
        t = identity
        for _ in range(length):
            w = fmpq_mat([[rng.randrange(-1, 2)] for _ in range(4)])
            t = (identity + (w*w.transpose()*J)/rng.choice([1, 1, 2]))*t
        assert t.transpose()*J*t == J
        yield t


def labels(matrix, node):
    for power in range(4):
        h = matrix**power
        if node == 1:
            row = [h[i, 2] for i in range(4)]
        else:
            wedge = {(i, j): h[i, 2]*h[j, 3]-h[j, 2]*h[i, 3] for i, j in combinations(range(4), 2)}
            assert wedge[0, 2] == -wedge[1, 3]
            row = [wedge[i] for i in ((0, 1), (2, 3), (0, 3), (1, 2), (0, 2))]
        denom = lcm(*(int(a.denominator) for a in row))
        yield [int(denom*a) for a in row]


def direct_spaces(node, m, b, vectors):
    if node == 1:
        coords = charts.graph(4, False)
        d = b
    else:
        x, y, u, v, z = charts.graph(5, True)
        # Labels obey AB+CD+E^2=0. The corresponding dual coordinates are x,u,y,v,2z.
        coords = [x, u, y, v, 2*z]
        d = b//2
    mon = [charts.prod(t) for t in charts.combinations_with_replacement(coords, m+d)]
    return [charts.image(mon, sum(x*c for x, c in zip(row, coords, strict=True)), d) for row in vectors]


def check(mutate):
    count = 0
    for step in matrices():
        values = [[Fraction(str(step[i, j])) for j in range(4)] for i in range(4)]
        for node, m, b in ((1, 1, 1), (1, 2, 2), (2, 2, 2)):
            legs = list(labels(step, node))
            spaces = direct_spaces(node, m, b, legs)
            dims, bars = barcode.intervals(node, m, b, legs)
            analysis = barcode.orbit(node, m, b, values)
            if mutate:
                bars[1, 4] = bars.get((1, 4), 0)+1
            assert all(c > 0 for c in bars.values())
            for (i, j), value in dims.items():
                actual = len(spaces[i-1]) if i == j else charts.common(*spaces[i-1:j])
                assert actual == value, (node, m, b, i, j, value, actual, legs)
                assert actual == sum(c for (a, z), c in bars.items() if a <= i and z >= j)
                count += 1
            assert analysis["common_dimensions"] == [dims[1, i] for i in range(1, 4)]
            assert analysis["minimum_copies_for_step"] == ("never" if dims[1, 4] else 3)
    assert count == 450
    assert barcode.orbit(1, 6, 3)["common_dimensions"] == [210, 15, 0]
    assert barcode.orbit(2, 8, 4)["common_dimensions"] == [501, 9, 0]
    assert barcode.orbit(1, 10**6, 1000)["common_dimensions"] == [167168168669001501, 2000003, 0]
    for invalid in [lambda: barcode.orbit(1, 0, 0), lambda: barcode.orbit(2, 3, 1),
                    lambda: barcode.orbit(1, 1, 1, [[0]*4]*4),
                    lambda: barcode.intervals(2, 2, 2, [[1, 1, 0, 0, 0]]),
                    lambda: barcode.intervals(1, 2, 1, [[0]*4])]:
        try:
            invalid()
        except ValueError:
            continue
        raise AssertionError("invalid input accepted")
    print(count, "intervals checked against exact matrices. Sample sizes and rejected inputs agree.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--mutate", action="store_true")
    check(parser.parse_args().mutate)
