"""Independently check the third generalized Hamming weight of the Taylor code."""

from itertools import product

import numpy as np

from taylor import INFTY, Q, code, exceptional_orbits, gram, normalized_replay, packed


def point(a, b, c):
    return (a % Q * Q + b % Q) * Q + c % Q


def stabilizer_tables():
    """Seven-bit lookup tables for the action on each vertical fiber."""
    moves = (
        lambda a, b, c: point(a, b, c + 1),
        lambda a, b, c: point(a + 1, b, c + b),
        lambda a, b, c: point(a, b + 1, c - a),
        lambda a, b, c: point(3*a, 3*b, 2*c),
    )
    tables = []
    for move in moves:
        fibers = []
        for a, b in product(range(Q), repeat=2):
            bits = [1 << move(a, b, c) for c in range(Q)]
            fibers.append([sum(bits[c] for c in range(Q) if mask >> c & 1)
                           for mask in range(1 << Q)])
        tables.append(fibers)
    return tables


def orbit_census(seeds):
    tables = stabilizer_tables()
    seen = set()
    representatives = []
    for seed in seeds:
        if seed in seen:
            continue
        representatives.append(seed)
        seen.add(seed)
        queue = [seed]
        for word in queue:
            fibers = [(word >> (i*Q)) & 127 for i in range(Q * Q)]
            for table in tables:
                image = (1 << INFTY) + sum(row[mask] for row, mask in zip(table, fibers))
                if image not in seen:
                    seen.add(image)
                    queue.append(image)
    assert len(seen) == 16464
    assert len(representatives) == 8
    return sorted(seen), representatives


def test_triples(words, representatives):
    threshold = 80
    minimum = threshold + 1
    for anchor in representatives:
        residual = [word & ~anchor for word in words if word != anchor]
        assert len(set(residual)) == len(residual)
        blocks = np.stack([packed(word) for word in residual])
        weights = np.bitwise_count(blocks).sum(axis=1).astype(int)
        assert weights.min() >= 48
        allowed = weights <= threshold
        blocks = blocks[allowed]
        weights = weights[allowed]
        for i, row in enumerate(blocks[:-1]):
            common = np.bitwise_count(blocks[i + 1:] & row).sum(axis=1)
            size = weights[i + 1:] + weights[i] - common
            minimum = min(minimum, int(size.min()))
        assert minimum == threshold
    print(f"{len(words)} words, {len(representatives)} orbits, minimum triple union {96 + minimum}")


def main():
    basis = code(gram())
    seeds = []
    for exceptional in exceptional_orbits():
        seeds.extend(normalized_replay(basis, exceptional, collect_words=True))
    words, representatives = orbit_census(seeds)
    test_triples(words, representatives)


if __name__ == "__main__":
    main()
