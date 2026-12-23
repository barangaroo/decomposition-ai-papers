"""Finite exact checks for Theorem 6 (prescribed rank): constants, cycles and binary restrictions of Lemma 19."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import argparse
from itertools import product
from math import comb



def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            j = row.bit_length()
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    return len(pivots)


def cycles(n, step=1):
    perm = [n * b + (a + step) % n for a in range(n) for b in range(n)]
    assert sorted(perm) == list(range(n * n))
    todo = set(perm)
    lengths = []
    while todo:
        i = min(todo)
        j = i
        length = 0
        while j in todo:
            todo.remove(j)
            j = perm[j]
            length += 1
        assert j == i
        lengths.append(length)
    return lengths


def column_masks(length, left, right):
    """Columns of x_i + H x_(i-1) + G x_(i+1), two bits at each site."""
    for i, j in product(range(length), range(2)):
        yield ((1 << (2 * i + j))
               ^ (left[j] << (2 * ((i + 1) % length)))
               ^ (right[j] << (2 * ((i - 1) % length))))


def restricted_rank(length, left, right, annihilator):
    outputs = list(column_masks(length, left, right))
    rows = []
    for mask in annihilator:
        for j in range(2):
            selector = sum(1 << (2 * i + j) for i in range(length) if mask >> i & 1)
            rows.append(sum(((c & selector).bit_count() % 2) << i
                            for i, c in enumerate(outputs)))
    return binary_rank(rows)


def finite_check(mutate):
    # This reciprocal pair makes the normal rank exactly one, even on long cycles.
    a, b = (0, 1), (2, 0)  # The columns of E12 and E21 as bit masks.
    observed = restricted_rank(8, a, b, [1 << i for i in range(8)])
    assert observed == 8
    claimed_columns = 2 if mutate else 1
    assert observed >= (8 - 2) * claimed_columns, "reciprocal shifts defeat full column rank"

    count = 0
    for length in (4, 6, 8):
        # Test every one-dimensional quotient kernel, including the zero vector.
        for mask in range(1 << length):
            if mask:
                first = mask & -mask
                rows = [(1 << j) ^ (first if mask >> j & 1 else 0)
                        for j in range(length) if 1 << j != first]
            else:
                rows = [1 << j for j in range(length)]
            assert binary_rank(rows) == length - int(bool(mask))
            assert all((mask & row).bit_count() % 2 == 0 for row in rows)
            for h, g in product(product(range(4), repeat=2), repeat=2):
                assert restricted_rank(length, h, g, rows) >= len(rows) - 2
                count += 1
    assert count == 86016
    return count


def constants():
    n, p, q, a, s = 80, 560, 3300, 400, 112
    m, d = n*n, p//2
    lengths = cycles(n)
    assert lengths == [2*n] * (n//2)
    codim = d * (m - q - 2*len(lengths))
    parameter_count = 2*n*q + 2*d*p
    assert codim - parameter_count - p == 3440
    assert comb(p, d) < 2**(codim - parameter_count)

    # Without the shift, adding one's transpose lands in a small product span.
    assert d * (m - q - 2*len(cycles(n, 0))) <= parameter_count
    assert n*(n+1)//2 < q

    # P=[I A], Q=[-A^t I]. Worst field size for each union estimate is two.
    assert 3*(s-1) < a and 2*(n-1) <= 2*s
    assert 2*87 <= a
    assert 88 - 2*4 == n
    assert 2 * sum(comb(2*a, j) for j in range(1, 88)) * 4 < 2**a
    assert 2 * (2**(2*a)) * 4 < 2**(5*(a-2*s))
    assert 4 * 2**(2*a+s) < 2**((s-n+1)**2)
    rank = 2*p*(2*a+n) + m
    saving = 2*(q+1) - (m+2*n)
    assert (rank, saving, 2*rank-saving) == (992000, 42, 1983958)
    return codim, parameter_count, rank, saving


def scaled():
    # Endpoints of each of the first 2,001 intervals of prescribed ranks.
    assert (9**800 * 8**87) < (2**397 * 8**800)
    for n in range(80, 4081, 2):
        p, h = 7*n, 7*n//2
        m, s = n*n, 7*n//5
        q, rem = divmod(5*n*(n-14), 8)
        assert rem == 0
        excess = h*(m-n) - (q*(2*n+h)+2*p*h)
        assert 16*excess == m*(n-70) and excess > p
        assert 80*(n+7) <= 87*n
        assert 3*(s-1) < 5*n and 2*n <= 2*s
        assert 5*(5*n-2*s) > 10*n+3
        assert (s-n+1)**2 > 10*n+s+2
        gap = 2*(q+1)-m-2*n
        assert gap == n*(n-78)//4+2
        assert 2*p*(10*n+n)+m == 155*m
        for r in (155*m, 155*(n+2)**2-1):
            assert 25000*gap >= r and gap >= 42


def base():
    # One scalar tensor twice. Two diagonal products suffice and are necessary.
    assert binary_rank([0b0001, 0b1000]) == 2
    assert cycles(2) == [4]
    # With zero neighbours, the quotient tests have exactly twice the
    # dimension of the annihilator. This uses the same operator as the test.
    zero = (0, 0)
    assert restricted_rank(4, zero, zero, [1, 2, 4, 8]) == 8
    assert restricted_rank(4, zero, zero, [3, 4, 8]) == 6
    # Siyuan Li's two different binary blocks: equations (1), (9), (13) and (14) of that preprint.
    n, p, d = 22, 110, 265
    assert n*n*p - p*p - (d-1)*(2*n+p) == 484
    extra = n*n*(n+d+d*n)
    assert (extra+d, 2*extra+n*n+2*n) == (2960893, 5921784)
    print("Scalar pair and binary source arithmetic agree.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--base", action="store_true")
    mode.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    base()
    if not args.base:
        print("codimension, parameters, rank, saving", constants())
        scaled()
        print("Interval endpoints checked for n = 80, 82, ..., 4080.")
        print("binary cyclic restrictions checked", finite_check(args.mutate))
        print("Theorem 6 constants: rank 992000, saving 42, joint bound 1983958.")
