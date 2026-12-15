"""Find and check a real section supported by a minimum binary codeword."""

import argparse
from collections import Counter
from fractions import Fraction
from math import gcd, lcm

import numpy as np

from taylor import N, code, exceptional_orbits, gram, normalized_replay


def independent_rows(rows, prime):
    """Give a maximal independent subset of rows in the input order."""
    residual = np.array(rows, dtype=np.int64) % prime
    row_order = np.arange(len(residual))
    independent = []
    for column in range(residual.shape[1]):
        rank = len(independent)
        candidates = np.flatnonzero(residual[rank:, column])
        if not len(candidates):
            continue
        pivot = int(candidates[0]) + rank
        residual[[rank, pivot]] = residual[[pivot, rank]]
        row_order[[rank, pivot]] = row_order[[pivot, rank]]
        independent.append(int(row_order[rank]))
        pivot_row = residual[rank, column:] * pow(int(residual[rank, column]), -1, prime)
        residual[rank + 1:, column:] -= residual[rank + 1:, column, None] * pivot_row
        residual[rank + 1:, column:] %= prime
        if len(independent) == len(residual):
            break
    return independent


def null_vector(rows):
    reduced = [[Fraction(int(value)) for value in row] for row in rows]
    n = len(reduced[0])
    columns = []
    for j in range(n):
        pivot = len(columns)
        for i in range(pivot, len(reduced)):
            value = reduced[i][j]
            if value:
                break
        else:
            continue
        reduced[i], reduced[pivot] = reduced[pivot], reduced[i]
        reduced[pivot] = [v / value for v in reduced[pivot]]
        for i in range(pivot + 1, len(reduced)):
            factor = reduced[i][j]
            if factor:
                reduced[i] = [v - factor * w for v, w in zip(reduced[i], reduced[pivot])]
        columns.append(j)
    if len(columns) == n:
        return None
    vector = [Fraction(0)] * n
    vector[next(j for j in range(n) if j not in columns)] = Fraction(1)
    for j, row in reversed(list(zip(columns, reduced))):
        vector[j] = -sum(v * w for v, w in zip(row, vector))
    scale = lcm(*(v.denominator for v in vector))
    return [int(v * scale) for v in vector]


def check(matrix, witness, compare_stored=True):
    vector = [int(v) for v in witness]
    assert len(vector) == N
    assert gcd(*vector) == 1
    assert sum(v != 0 for v in vector) == 96
    assert all(sum(int(x) * y for x, y in zip(row, vector)) == 56 * v
               for row, v in zip(matrix, vector))
    zeros = [i for i, v in enumerate(vector) if v == 0]
    if compare_stored:
        with open("taylor-rank42-witness.txt", encoding="ascii") as handle:
            assert zeros == sorted(int(i) for i in handle.read().split())
    assert len(independent_rows(matrix[np.ix_(zeros, zeros)], 101)) == 42
    stored = " equal to taylor-rank42-witness.txt" if compare_stored else ""
    print(f"248 zero positions{stored}, exact eigenvector identity, section rank 42;"
          " entry counts (illustrative):", Counter(vector))


def search(matrix):
    index_rows = independent_rows(matrix, 101)
    assert len(index_rows) == 43
    row_basis = matrix[index_rows]
    basis = code(matrix)
    for representative in exceptional_orbits():
        candidates = normalized_replay(basis, representative, collect_words=True)
        for candidate in candidates:
            outside = [i for i in range(N) if not (candidate >> i & 1)]
            constraints = row_basis[:, outside].T
            if len(independent_rows(constraints.T, 101)) == 43:
                continue
            coefficients = null_vector(constraints)
            if coefficients is None:
                continue
            vector = [sum(c * int(m) for c, m in zip(coefficients, col))
                      for col in row_basis.T]
            divisor = gcd(*vector)
            assert divisor
            return [v // divisor for v in vector]
    raise RuntimeError("No lift in the normalized orbit samples")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--find", action="store_true", help="search for the certificate again")
    args = parser.parse_args()
    matrix = gram()
    if args.find:
        witness = search(matrix)
        check(matrix, witness, compare_stored=False)
        print(" ".join(map(str, witness)))
    else:
        with open("taylor-witness.txt", encoding="ascii") as handle:
            check(matrix, handle.read().split())


if __name__ == "__main__":
    main()
