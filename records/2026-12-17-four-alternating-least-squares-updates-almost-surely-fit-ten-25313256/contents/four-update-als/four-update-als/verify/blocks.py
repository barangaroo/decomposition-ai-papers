"""Independent rational replay of the minimum-norm obstruction.

We use actual square tensor slices, all copies of each slot and dual vectors
from orthogonalization. No hidden basis, modular reduction or weighted
compression from the certificate calculation is used.
"""

from fractions import Fraction as Q
from math import gcd, lcm
from pathlib import Path
import subprocess
import sys

import direct
import threshold

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


def rank(columns):
    """Primitive integer vectors and exact elimination by leftmost pivot."""
    pivots = {}
    for column in columns:
        scale = lcm(*(v.denominator for v in column))
        w = [int(v * scale) for v in column]
        for k in range(len(w)):
            if not w[k]:
                continue
            d = gcd(*w)
            w = [v // d for v in w]
            if k not in pivots:
                pivots[k] = w
                break
            p = pivots[k]
            w = [p[k] * a - w[k] * b for a, b in zip(w, p)]
            assert w[k] == 0
    return len(pivots)


def physical(s, extra):
    eye = [[Q(i == j) for j in range(s)] for i in range(s)]
    g = [[Q((i + 1)**j) for j in range(s)] for i in range(s)]
    h = [[(i + 2) * x for x in row] for i, row in enumerate(g)]
    tags = [(0, 1)] * (4 * s) + [(1, 0)] * s + [(1, 1)] * s + [(0, 1)] * extra
    columns = eye * 6 + [eye[0]] * extra
    for num in range(3):
        other = columns
        design = [[c * x for c in tag for x in y] for tag, y in zip(tags, other)]
        dual = direct.duals(list(zip(*design)))
        responses = [list(a) + list(b) for a, b in zip(g, h)]
        if num == 1:
            responses = [list(a) + list(b) for a, b in zip(zip(*g), zip(*h))]
        columns = direct.apply(responses, list(zip(*dual)))
        for data, sol in zip(responses, zip(*columns)):
            for value, row in zip(data, zip(*design)):
                assert value == direct.inner(row, sol)
    products = [[x * y for x in u for y in v] for u, v in zip(columns, other)]
    # The hidden products are the outer products of the coordinate vectors
    # with the rows of the g slice. The two displayed slices extend to a
    # full-rank third factor for s >= 2.
    targets = [[x * y for x in u for y in v] for u, v in zip(eye, g)]
    return rank(products), rank(products + targets)


def stress():
    assert rank([[2, 1], [4, 2], [0, 0]]) == 1
    cases = threshold.CERTIFICATE
    rejected = 0
    for tampered in (cases[:-1], ((1, 1, 1, 2),) + cases[1:],
                     cases[:6] + ((5, 0, 14, 18),) + cases[7:]):
        try:
            threshold.verify(tampered)
        except AssertionError:
            rejected += 1
    try:
        threshold.inverse([[1, 2], [2, 4]])
    except AssertionError:
        rejected += 1
    assert rejected == 4
    for name in ("blocks.py", "threshold.py"):
        bad = subprocess.run([sys.executable, "-O", str(Path(__file__).with_name(name))],
                             capture_output=True, text=True, timeout=20)
        assert bad.returncode != 0 and "Verification requires assertions" in bad.stderr
    print(f"Rejected block corruptions and singular inputs: {rejected}")


def main():
    cases = threshold.CERTIFICATE
    for s, extra, expected, augmented in cases:
        assert physical(s, extra) == (expected, augmented)
    assert len(cases) == 9
    print(f"Independent rational block checks: {len(cases)}")
    stress()


if __name__ == "__main__":
    main()
