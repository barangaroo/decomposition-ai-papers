"""Construct integer numerators of dyadic rank witnesses and test them exactly."""
from math import gcd
from fractions import Fraction

# All campaign replay entry points import this module. Their certificate checks
# rely on assert, which Python otherwise silently strips under -O and -OO.
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


def witness(n, b, q):
    """Return 2**b Z. Columns indexed by completed cyclic factors are dependent."""
    assert n > 0 and b > 0 and q > 0
    m, D = b + q, 1 << b
    A, pivots = [], []
    a, u = m, {}
    for i in range(n):
        row = [0] * n
        row[i] = D
        for j, c in u.items():
            row[j] = -c * (1 << max(0, b - a))
        A.append(row)
        if a > b:
            a, u = a - b, {i: 1}
        else:
            pivots.append(i)
            if a == b:
                a, u = m, {}
            else:
                u = {j: -c for j, c in u.items()}
                u[i] = 1 << a
                a += q

    # The group coordinates of each emitted vector on completed factors.
    # For j in pivots, it has a unit at j and possibly a carry to the next.
    # Process from the first completed factor to the last.
    for j in pivots:
        start = (j * b // m) * m
        first = start // b
        for row in A:
            value = sum(row[i] * (1 << (start + m - (i + 1) * b))
                        for i in range((start + b - 1) // b, j))
            if first * b < start:
                value += row[first] << q
            row[j] = -value
    return A


def rank(A):
    rows = [list(map(Fraction, row)) for row in A]
    k = 0
    for j in range(len(A)):
        pivot = next((i for i in range(k, len(A)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[k], rows[pivot] = rows[pivot], rows[k]
        for i in range(k + 1, len(A)):
            if rows[i][j]:
                t = rows[i][j] / rows[k][j]
                rows[i] = [x - t * y for x, y in zip(rows[i], rows[k])]
        k += 1
    return k


def check(A, n, b, q):
    assert n > 0 and b > 0 and q > 0
    # Recover the small error independently as a centered residue.
    D, M = 1 << b, 1 << (b + q)
    assert len(A) == n and all(len(row) == n for row in A)
    error2 = 0
    for i, row in enumerate(A):
        for j, z in enumerate(row):
            assert type(z) is int
            e = (D * (i == j) - z + M // 2) % M - M // 2
            assert not e or i > j
            error2 += e * e
    assert error2 * ((1 << (2 * gcd(b, q))) - 1) <= n * D * D
    assert rank(A) == (n * q + b + q - 1) // (b + q)
    return Fraction(error2, n * D * D)


if __name__ == '__main__':
    cases = 0
    for size in range(1, 14):
        for bits in range(1, 13):
            for power in range(1, 13):
                check(witness(size, bits, power), size, bits, power)
                cases += 1
    print(cases, 'witnesses checked')
    for size, bits, power in [(5, 12, 18), (12, 42, 30), (17, 18, 84)]:
        A = witness(size, bits, power)
        error = check(A, size, bits, power)
        assert 4 * size**2 * error <= 1
        print((size, bits, power), 'rank', rank(A), 'relative error squared', error)
