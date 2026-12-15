"""Exact ranks of the four stored Taylor sections (independent of the modular C++ check).

Each witness file lists zero-based line indices. The script rebuilds the Gram matrix with
taylor.gram(), extracts the principal submatrix and computes its rank over the integers by
fraction-free Gaussian elimination (Bareiss) with an exact-division assertion at every step.
"""

from pathlib import Path

from taylor import N, gram
from taylor_rank_four_witness import exact_rank

WITNESSES = {
    "taylor-rank42-witness.txt": (248, 42),
    "taylor-rank41-witness.txt": (200, 41),
    "taylor-rank40-witness.txt": (168, 40),
    "taylor-rank39-witness.txt": (152, 39),
}


def main():
    matrix = gram()
    for name, (size, rank) in WITNESSES.items():
        indexes = [int(i) for i in Path(__file__).with_name(name).read_text().split()]
        assert len(indexes) == size and len(set(indexes)) == size
        assert all(0 <= i < N for i in indexes)
        computed = exact_rank(matrix[indexes, :][:, indexes])
        assert computed == rank, (name, computed)
        print(f"{name}: {size} Taylor lines, exact rank {computed}")


if __name__ == "__main__":
    main()
