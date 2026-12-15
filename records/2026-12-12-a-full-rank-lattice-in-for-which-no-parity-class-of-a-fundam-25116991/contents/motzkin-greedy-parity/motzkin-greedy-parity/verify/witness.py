"""Replay two explicit independent sets without importing any solver."""

import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")
P = Path(__file__).with_name("witness.json")
# K sends Cartesian x,y,z to x+3y+4z,y,z. These rows are in K coordinates.
U = [(2, 5, 2), (4, 5, 1), (1, 1, 0)]


def edges():
    for i in range(216):
        x, y, z = i % 24, (i // 24) % 3, i // 72
        for dx, dy, dz in [(1, 0, 0), (3, 1, 0), (4, 0, 1)]:
            yield i, (x + dx) % 24 + 24 * ((y + dy) % 3) + 72 * ((z + dz) % 3)


def parity(i):
    x, y, z = i % 24, (i // 24) % 3, i // 72
    # Explicitly subtract the lattice element B U^-1 floor(U B^-1 v),
    # where B=diag(24,3,3) in K coordinates.
    h = [(a * x + 8 * b * y + 8 * c * z) // 24 for a, b, c in U]
    # Recompute the adjugate instead of assuming a sign convention.
    adj = [
        [
            U[(j + 1) % 3][(i + 1) % 3] * U[(j + 2) % 3][(i + 2) % 3]
            - U[(j + 2) % 3][(i + 1) % 3] * U[(j + 1) % 3][(i + 2) % 3]
            for j in range(3)
        ]
        for i in range(3)
    ]
    assert all(
        sum(U[i][r] * adj[r][j] for r in range(3)) == (i == j) for i in range(3) for j in range(3)
    )
    x, y, z = [
        u - m * sum(v * w for v, w in zip(row, h))
        for u, m, row in zip((x, y, z), (24, 3, 3), adj)
    ]
    return (x - 3 * y - 4 * z + y + z) % 2


def verify():
    data = json.loads(P.read_text())
    for label, target in [("all", 86), ("one_parity", 84)]:
        keep = set(data[label])
        assert len(keep) == target and keep <= set(range(216))
        assert all(a not in keep or b not in keep for a, b in edges())
        if label == "one_parity":
            assert {parity(i) for i in keep} == {0}
            other = {(i % 24 + 12) % 24 + 24 * (i // 24) for i in keep}
            assert {parity(i) for i in other} == {1} and keep.isdisjoint(other)
            assert all(a not in other or b not in other for a, b in edges())
        print(label, len(keep))


if __name__ == "__main__":
    verify()
