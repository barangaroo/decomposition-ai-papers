"""Exact intersection ranks for the two Sp4 families. Only labels are stored."""
from fractions import Fraction
from itertools import combinations
from math import comb
import argparse
import json
import sys

if not __debug__:
    sys.exit("Run without -O.")


def parameters(node, m, b):
    if node not in (1, 2) or not (isinstance(m, int) and isinstance(b, int)
                                  and m >= b >= 1 and (node == 1 or b % 2 == 0)):
        raise ValueError("Require node 1 or 2 and integers M >= B >= 1, with B even at node 2.")


def omega(x, y):
    return x[0]*y[2]+x[1]*y[3]-x[2]*y[0]-x[3]*y[1]


def projective(node, values):
    size = 4 if node == 1 else 5
    v = tuple(Fraction(x) for x in values)
    if len(v) != size or not any(v):
        raise ValueError(f"Expected a nonzero label with {size} coordinates.")
    if node == 2 and v[0]*v[1]+v[2]*v[3]+v[4]**2:
        raise ValueError("The five-coordinate label is off the primitive null quadric.")
    lead = next(x for x in v if x)
    return tuple(x/lead for x in v)


def independent(a, b, c):
    """Test rank three by a nonzero minor."""
    for i, j, k in combinations(range(len(a)), 3):
        if (a[i]*(b[j]*c[k]-b[k]*c[j]) + a[j]*(b[k]*c[i]-b[i]*c[k])
                + a[k]*(b[i]*c[j]-b[j]*c[i])):
            return True
    return False


def single(node, m, b):
    d = b if node == 1 else b//2

    def h(k):
        if node == 1:
            return comb(k+3, 3)
        return comb(k+4, 4)-comb(k+2, 4)

    return h(m+d)-h(d-1)


def pair(node, m, b, x, y):
    if node == 2 or omega(x, y):
        return m+1
    if b == 1:
        return m+1+(m+2)**2//4
    return 2*(m+1)+int(m % 2 == 0)


def intervals(node, m, b, labels):
    """Return intersection dimensions and bar counts keyed by inclusive, one-based endpoints."""
    parameters(node, m, b)
    lines = [projective(node, label) for label in labels]
    dims = {}
    for i, a in enumerate(lines, 1):
        second = None
        value = single(node, m, b)
        for j in range(i, len(lines)+1):
            c = lines[j-1]
            if value and c != a and c != second:
                if second is None:
                    second = c
                    value = pair(node, m, b, a, c)
                else:
                    value = 0 if independent(a, second, c) else m+1
            dims[i, j] = value
    bars = {}
    for (i, j), h in dims.items():
        count = h-dims.get((i-1, j), 0)-dims.get((i, j+1), 0)+dims.get((i-1, j+1), 0)
        if count:
            bars[i, j] = count
    return dims, bars


# Coordinates are e1,e2,f1,f2. The matrix acts on columns.
G = ((0, 0, 0, -1), (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0))


def orbit(node, m, b, step=G):
    """Test a rational symplectic matrix on one family without constructing its module."""
    parameters(node, m, b)
    matrix = [tuple(map(Fraction, row)) for row in step]
    if len(matrix) != 4 or any(len(row) != 4 for row in matrix):
        raise ValueError("Expected a four by four matrix, in row order.")
    cols = list(zip(*matrix))
    if any(omega(cols[i], cols[j]) != int(j == i+2) for i, j in combinations(range(4), 2)):
        raise ValueError("Step must be symplectic in the order e1,e2,f1,f2.")

    def apply(x):
        return tuple(sum(a*z for a, z in zip(row, x, strict=True)) for row in matrix)

    u, v = (0, 0, 1, 0), (0, 0, 0, 1)
    labels = []
    for _ in range(3):
        # A primitive bivector has p24=-p13. Use p12,p34,p14,p23,p13.
        label = u if node == 1 else [u[i]*v[j]-u[j]*v[i] for i, j in
                                     ((0, 1), (2, 3), (0, 3), (1, 2), (0, 2))]
        labels.append(label)
        u, v = apply(u), apply(v)
    dims, bars = intervals(node, m, b, labels)
    return {"common_dimensions": [dims[1, j] for j in range(1, 4)],
            "minimum_copies_for_step": 3 if dims[1, 3] == 0 else "never",
            "bars_on_three_bands": [[i, j, n] for (i, j), n in sorted(bars.items())]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("node", type=int, choices=[1, 2])
    parser.add_argument("M", type=int)
    parser.add_argument("B", type=int)
    parser.add_argument("--step", type=lambda s: json.loads(s, parse_float=Fraction), default=G,
                        help="JSON matrix in row order, with integers or quoted fractions.")
    args = parser.parse_args()
    try:
        print(json.dumps(orbit(args.node, args.M, args.B, args.step)))
    except (ValueError, TypeError, ZeroDivisionError) as error:
        parser.error(str(error))
