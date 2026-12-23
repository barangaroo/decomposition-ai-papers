"""Finite pivot and rank certificates for the minimum-norm comparison.

The proof uses a split into contiguous blocks of positions. This script uses
the compressed formulas modulo a prime. The second computation in blocks.py
uses the actual slice equations over the rationals with all repeated columns.
"""

from math import isqrt

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

PRIME = 101
# block size, extra copies on its leading h slot, rank floor, augmented rank floor
CERTIFICATE = (
    (1, 1, 1, 1),
    (2, 3, 4, 4),
    (3, 5, 9, 9),
    (4, 7, 12, 14),
    (5, 9, 15, 18),
    (4, 0, 12, 14),
    (5, 0, 15, 18),
    (6, 0, 18, 22),
    (7, 0, 21, 26),
)


def transpose(a):
    return list(zip(*a))


def multiply(a, b):
    assert len(a[0]) == len(b)
    cols = transpose(b)
    return [[sum(x * y for x, y in zip(u, v)) % PRIME for v in cols] for u in a]


def reduce_rows(a, end=None):
    a = [[x % PRIME for x in row] for row in a]
    i = 0
    for j in range(len(a[0]) if end is None else end):
        pivot = next((k for k in range(i, len(a)) if a[k][j]), None)
        if pivot is None:
            continue
        a[i], a[pivot] = a[pivot], a[i]
        scale = pow(a[i][j], -1, PRIME)
        a[i] = [v * scale % PRIME for v in a[i]]
        for k in range(len(a)):
            if k != i and a[k][j]:
                factor = a[k][j]
                a[k] = [(v - factor * w) % PRIME for v, w in zip(a[k], a[i])]
        i += 1
    return a, i


def inverse(a):
    n = len(a)
    ident = [[int(i == j) for j in range(n)] for i in range(n)]
    rows, rank = reduce_rows([list(row) + e for row, e in zip(a, ident)], n)
    assert rank == n, "singular specialization"
    inv = [row[n:] for row in rows]
    assert multiply(a, inv) == ident
    return inv


def witness(s, extra):
    base = [[pow(i + 1, j, PRIME) for j in range(s)] for i in range(s)]
    v = transpose(inverse(base))
    start = [row * 3 for row in v]
    target = [[(1 if i < s else j + 2) * int(i % s == j) for j in range(s)]
              for i in range(2 * s)]
    weight = [4 + extra] + [4] * (s - 1) + [1] * (2 * s)

    def change(y):
        # Order h, g, g+h. A repeated slot is represented by one column.
        m = [[0] * s + list(row[s:]) for row in y]
        m += [list(row[:s]) + [0] * s + list(row[2 * s:]) for row in y]
        mw = [[a * w for a, w in zip(row, weight)] for row in m]
        normal = multiply(mw, transpose(m))
        out = multiply(transpose(multiply(inverse(normal), target)), m)
        assert multiply(mw, transpose(out)) == target
        return out

    x = change(start)
    y = change(x)
    x = change(y)
    products = [[a * b % PRIME for a, b in zip(x[i], y[j])]
                for i in range(s) for j in range(s)]
    rank = reduce_rows(products)[1]
    # Adjoining all diagonal units gains s pivots beyond the off-diagonal rank.
    off = [row for i, row in enumerate(products) if i // s != i % s]
    aug = s + (reduce_rows(off)[1] if off else 0)
    return rank, aug


def verify(rows):
    assert {(s, c) for s, c, _, _ in rows} == (
        {(s, 2 * s - 1) for s in range(1, 6)} | {(s, 0) for s in range(4, 8)})
    assert len(rows) == 9
    for s, c, rank, aug in rows:
        assert witness(s, c) == (rank, aug)
        assert rank == min(3 * s, s * s)
        assert aug == (s * s if s <= 3 else 4 * s - 2)


def main():
    assert PRIME > 1 and all(PRIME % d for d in range(2, isqrt(PRIME) + 1))
    verify(CERTIFICATE)
    print("size extra design augmented (rank lower bounds modulo 101)")
    for row in CERTIFICATE:
        print(*row)
    print(f"Certified minimum-norm blocks: {len(CERTIFICATE)}")


if __name__ == "__main__":
    main()
