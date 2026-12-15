"""Exact Taylor two-graph and binary row-code checks for q=7."""

from itertools import combinations, product

import numpy as np


Q = 7
POINTS = [(a, b, c) for a, b, c in product(range(Q), repeat=3)]
INFTY = len(POINTS)
N = INFTY + 1
FIBERS = [sum(1 << i for i in range(start, start + Q)) for start in range(0, INFTY, Q)]
SINGLETON_LINE = [i for i, (_, b, _) in enumerate(POINTS) if b == 0]


def exceptional_orbits():
    reps = [(0, 1, 2), (0, 1, 3)]
    all_triples = set(combinations(range(Q), 3))
    orbits = []
    for rep in reps:
        orbit = {
            tuple(sorted((multiplier * x + shift) % Q for x in rep))
            for multiplier in range(1, Q)
            for shift in range(Q)
        }
        assert not any(orbit & previous for previous in orbits)
        orbits.append(orbit)
    assert set.union(*orbits) == all_triples
    return reps


def gram():
    matrix = np.ones((N, N), dtype=np.int64)
    np.fill_diagonal(matrix, Q)
    squares = {(u * u) % Q for u in range(1, Q)}
    half = pow(2, -1, Q)
    for i, (a, b, c) in enumerate(POINTS):
        for j, (x, y, z) in enumerate(POINTS[:i]):
            real = half * ((a - x) ** 2 + (b - y) ** 2)
            imag = z - c - a * y + b * x
            norm = (real * real + imag * imag) % Q
            assert norm
            matrix[i, j] = matrix[j, i] = -1 if norm in squares else 1
    assert np.array_equal(matrix @ matrix, 56 * matrix)
    assert int(matrix.trace()) == 43 * 56
    return matrix


def bit_rows(rows):
    return [sum(int(value % 2) << i for i, value in enumerate(row)) for row in rows]


def echelon(rows, positions):
    """Row reduce while retaining all coordinates, prioritizing given positions."""
    pivots = {}
    rows = list(rows)
    for i in positions:
        for j, row in enumerate(rows):
            if (row >> i) & 1:
                break
        else:
            continue
        pivot = rows.pop(j)
        rows = [row ^ pivot if (row >> i) & 1 else row for row in rows]
        pivots = {j: row ^ pivot if (row >> i) & 1 else row for j, row in pivots.items()}
        pivots[i] = pivot
    return pivots


def code(matrix):
    basis = echelon(bit_rows([matrix[-1], *((matrix[:-1] - matrix[-1]) // 2)]), range(N))
    assert len(basis) == 43
    for row in basis.values():
        target = (row >> INFTY) & 1
        assert all(bin(row & fiber).count('1') % 2 == target for fiber in FIBERS)
    return list(basis.values())


def simple_replay(basis):
    values_at_line = echelon(basis, [INFTY, *SINGLETON_LINE])
    assert len(basis) == 43 and len(values_at_line) == 37
    print(f"binary code dimension {len(basis)}, restriction rank {len(values_at_line)}")
    line_mask = sum(1 << i for i in [INFTY, *SINGLETON_LINE])
    lifts = {i: values_at_line.get(i, 0) for i in [INFTY, *SINGLETON_LINE]}
    kernel = []
    pivots = list(values_at_line.items())
    for row in basis:
        for i, lift in pivots:
            if (row >> i) & 1:
                row ^= lift
        assert not row & line_mask
        kernel.append(row)
    kernel_basis = echelon(kernel, range(N)).values()
    all_kernel = [0]
    for vector in kernel_basis:
        all_kernel.extend([u ^ vector for u in all_kernel])
    assert len(all_kernel) == 64

    compatible = 0
    minimum = N
    for pattern in product(range(Q), repeat=Q):
        line_word = 1 << INFTY
        lift = lifts[INFTY]
        for a, c in enumerate(pattern):
            i = (a * Q) * Q + c
            line_word |= 1 << i
            lift ^= lifts[i]
        if lift & line_mask != line_word:
            continue
        compatible += 1
        for vector in all_kernel:
            word = lift ^ vector
            weight = bin(word).count('1')
            if weight < minimum:
                minimum = weight
    assert compatible == 5040
    assert minimum == 120
    print(f"compatible patterns {compatible}, total lifts {compatible * len(all_kernel)}")
    print(f"minimum weight {minimum}")


def normalized_replay(basis, exceptional, collect_words=False):
    """Identify affine lifts with independent echelon elimination and NumPy popcount."""
    singleton = [a for a in range(Q) if a not in exceptional]
    restricted = [INFTY, *(a * Q * Q + c for a in singleton for c in range(Q))]
    coordinate_mask = sum(1 << i for i in restricted)
    pivots = echelon(basis, reversed(restricted))
    nullspace = []
    for row in basis:
        for i, vector in pivots.items():
            if row >> i & 1:
                row ^= vector
        assert row & coordinate_mask == 0
        nullspace.append(row)
    null_basis = echelon(nullspace, reversed(range(N))).values()
    assert len(null_basis) + len(pivots) == len(basis) == 43
    assert len(null_basis) == 18
    words = np.zeros((1, 6), dtype=np.uint64)
    for vector in null_basis:
        words = np.vstack((words, words ^ packed(vector)))

    minimum = N
    occurrences = 0
    compatible = 0
    minimum_words = []
    # Central translations c -> c + shift fix infinity and all fiber coordinates.
    # Normalize the singleton in the first constrained fiber to c=0.
    for values in product(range(Q), repeat=len(singleton) - 1):
        positions = [INFTY, *(a * Q * Q + c for a, c in zip(singleton, (0, *values)))]
        assignment = sum(1 << i for i in positions)
        lift = 0
        for i in positions:
            lift ^= pivots.get(i, 0)
        if lift & coordinate_mask != assignment:
            continue
        compatible += 1
        affine_words = words ^ packed(lift)
        weights = np.bitwise_count(affine_words).sum(axis=1)
        assert not np.any((weights > 96) & (weights < 104))
        current = int(weights.min())
        if current < minimum:
            minimum = current
            occurrences = 0
            minimum_words.clear()
        occurrences += int((weights == minimum).sum())
        if collect_words:
            minimum_words.extend(int.from_bytes(word.tobytes(), 'little')
                                 for word in affine_words[weights == minimum])
    assert compatible == 343 and minimum == 96
    assert occurrences * Q == {(0, 1, 2): 1694, (0, 1, 3): 1806}[exceptional]
    print(f"exceptional orbit {exceptional}, normalized lifts {compatible * len(words)}, "
          f"minimum {minimum}, full minimum count {occurrences * Q}")
    return minimum_words


def packed(vector):
    return np.frombuffer(vector.to_bytes(48, 'little'), dtype='<u8')


def main():
    basis = code(gram())
    simple_replay(basis)
    for representative in exceptional_orbits():
        normalized_replay(basis, representative)


if __name__ == "__main__":
    main()
