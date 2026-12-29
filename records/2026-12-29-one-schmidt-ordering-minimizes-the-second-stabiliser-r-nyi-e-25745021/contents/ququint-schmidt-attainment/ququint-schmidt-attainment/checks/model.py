"""Polynomial data shared by the two halves of the first verifier.

S has one coefficient per partition in the elementary basis.
P has keys (r,s,t,u) and scalar elementary factors for D_rs dot D_tu.
"""
from itertools import combinations
from pathlib import Path
import gzip
import json

if not __debug__:
    raise SystemExit("Run the exact verifier without -O.")

ROOT = Path(__file__).resolve().parents[1] / 'certificates'


def load(name):
    with gzip.open(ROOT / (name + '.json.gz'), 'rt') as stream:
        return json.load(stream)


S = {
    (1, 1, 1, 1, 1, 1, 1, 1): 1, (2, 1, 1, 1, 1, 1, 1): -8,
    (2, 2, 1, 1, 1, 1): 20, (2, 2, 2, 1, 1): -16, (2, 2, 2, 2): 4,
    (3, 1, 1, 1, 1, 1): 8, (3, 2, 1, 1, 1): -32, (3, 2, 2, 1): 16,
    (3, 3, 1, 1): 24, (3, 3, 2): -16, (4, 1, 1, 1, 1): -8,
    (4, 2, 1, 1): 16, (4, 2, 2): 24, (4, 3, 1): -60, (4, 4): 160,
    (5, 1, 1, 1): 8, (5, 2, 1): 40, (5, 3): -300,
}
P = {
    (1, 1, 1, 1): {(2, 1, 1): 2, (2, 2): -4, (3, 1): 8, (4,): -2},
    (1, 1, 1, 2): {(1, 1, 1): -4, (3,): -16},
    (1, 1, 1, 3): {(1, 1): 10, (2,): -6},
    (1, 1, 1, 4): {(1,): -6},
    (1, 2, 1, 2): {(1, 1): 3, (2,): 12},
    (1, 2, 1, 3): {(1,): -18},
    (1, 1, 2, 4): {(): 4},
    (1, 2, 1, 4): {(): 12},
    (1, 3, 1, 3): {(): 3},
}
ORDER = (0, 1, 3, 4, 2)
EDGES = list(combinations(range(5), 2))
# v = N y solves all vertex sums. y is the last five edge vectors.
N = [
    [0, 0, 1, 1, 1], [1, 1, 0, 0, 1], [-1, 0, -1, 0, -1],
    [0, -1, 0, -1, -1], [-1, -1, -1, -1, -1],
    [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0],
    [0, 0, 0, 1, 0], [0, 0, 0, 0, 1],
]
