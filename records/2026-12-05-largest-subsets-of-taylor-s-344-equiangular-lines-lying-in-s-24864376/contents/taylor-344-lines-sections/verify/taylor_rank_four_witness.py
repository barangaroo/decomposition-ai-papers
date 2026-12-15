"""Check an explicit 152-line section of exact real rank 39."""

from pathlib import Path

from taylor import gram


def exact_rank(matrix):
    """Fraction-free Gaussian elimination with exact division checks."""
    rows = [[int(value) for value in row] for row in matrix]
    rank = 0
    denominator = 1
    for j in range(len(rows[0])):
        pivot_row = next((i for i in range(rank, len(rows)) if rows[i][j]), None)
        if pivot_row is None:
            continue
        rows[rank], rows[pivot_row] = rows[pivot_row], rows[rank]
        pivot = rows[rank][j]
        for i in range(rank + 1, len(rows)):
            for k in range(j + 1, len(rows[i])):
                value = pivot * rows[i][k] - rows[i][j] * rows[rank][k]
                quotient, remainder = divmod(value, denominator)
                assert remainder == 0
                rows[i][k] = quotient
            rows[i][j] = 0
        rank += 1
        denominator = pivot
    return rank


def main():
    matrix = gram()
    path = Path(__file__).with_name('taylor-rank39-witness.txt')
    indexes = [int(i) for i in path.read_text().split()]
    assert len(indexes) == 152 and len(set(indexes)) == 152
    assert all(0 <= i < matrix.shape[0] for i in indexes)
    section = matrix[indexes, :][:, indexes]
    rank = exact_rank(section)
    assert rank == 39
    print(f'{len(indexes)} Taylor lines, exact rank {rank}')


if __name__ == '__main__':
    main()
