"""Deterministic small instances and conversion helpers (exact rationals).

The instances are illustrations of the algorithm on fixed integer data with a small signed tape.
They are not draws from the smoothed model and say nothing about the probability bound.
"""
from fractions import Fraction
from random import Random

from flint import fmpq_mat as Mat

import alg_eight as eight

if not __debug__:
    raise SystemExit("Assertions are disabled (python -O); refusing to run.")


def scale_cols(b, w):
    return Mat([[b[i, j] * w[j] for j in range(b.ncols())] for i in range(b.nrows())])


def sample(r, seed=0, short=None):
    """Tensor slices T[:, :, c] and a start from a seeded small tape; n = r + 1, k = 2r - 1."""
    n, k = r + 1, 2 * r - 1
    rng = Random(seed)
    tape = [[rng.choice((-2, -1, 1, 2)) for _ in range(3 * k * k)]
            for _ in range(2 + len(eight.schedule(r, short)))]
    start = eight.Start.from_tape(n, r, tape, short)
    a = Mat([[int(i == j) for j in range(r)] for i in range(n)])
    b = Mat([[rng.randint(-2, 2) for _ in range(r)] for _ in range(n)])
    c = Mat([[1] * r, list(range(2, r + 2))] + [[int(i == j) for j in range(r)] for i in range(2, n)])
    assert a.rank() == b.rank() == c.rank() == r
    slices = [a * scale_cols(b, w).transpose() for w in c.tolist()]
    return start, slices, (a, b, c)


def to_frac(M):
    return [[Fraction(int(x.p), int(x.q)) for x in row] for row in M.tolist()]
