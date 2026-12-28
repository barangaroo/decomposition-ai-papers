"""Independent verification by nested cancellations and rational rows."""
import argparse
from fractions import Fraction as Q
from functools import lru_cache

if not __debug__:
    raise SystemExit("This check requires assertions.")


def a(x, y, k):
    return x, y * Q(5)**k


def b(x, y, k):
    # Right multiplication by U, followed by A^k and U inverse.
    s, t = a(x+y, x+2*y, k)
    return 2*s-t, t-s


def code(row, exponent):
    k = 1 if exponent > 0 else -1
    for _ in range(2):
        row = b(*a(*row, exponent), k)
    return a(*row, exponent)


def denominators():
    # No word reduction here. Generate exactly the already reduced words.
    def visit(row, previous, negative, depth):
        assert max(z.denominator for z in row) == 5**negative
        count = 1
        if depth:
            for c in (1, -1, 2, -2):
                if c != -previous:
                    k = 1 if c > 0 else -1
                    new = (a if abs(c) == 1 else b)(*row, k)
                    count += visit(new, c, negative+(c < 0), depth-1)
        return count

    n = visit((Q(1), Q(1)), 0, 0, 9)
    assert n == 39365
    print(f"Exact denominator for all {n} reduced letter words through length 9.")


def paths(mutate):
    # (start, finish, degree) in chronological order
    arrows = ((0, 1, 4), (0, 1, 8), (1, 0, -3), (2, 2, 2))
    signs = tuple(range(-4, 0)) + tuple(range(1, 5))
    positions = range(3)
    slots = (2, 4, 6)

    # Start with directed paths. Repeatedly insert a cancelling adjacent
    # pair at any position, including inside a previously inserted pair.
    by_size = [set() for _ in range(5)]
    for i in positions:
        by_size[0].add((i, (), i, 1))
    for length in range(4):
        for i, w, j, d in by_size[length]:
            for e, (u, v, s) in enumerate(arrows, start=1):
                if u == j:
                    by_size[length+1].add((i, w+(e,), v, d*s))
    for length in range(3):
        for i, w, j, d in by_size[length]:
            for pos in range(length+1):
                for e in signs:
                    w2 = w[:pos]+(e, -e)+w[pos:]
                    by_size[length+2].add((i, w2, j, d))
    expected = set().union(*by_size)

    @lru_cache(maxsize=None)
    def advance(row, e):
        u, v, s = arrows[abs(e)-1]
        number = 2*abs(e)-1
        if e < 0:
            u, v = v, u
            number = -number
        return code(code(code(row, -slots[v]), number), slots[u])

    got = set()

    def visit(row, w, target, label):
        for i in positions:
            root = slots[i if not mutate else target]
            x, y = code(row, -root)
            if x.denominator == y.denominator == 1:
                got.add((i, w, target, label))
        total = 3
        if len(w) < 4:
            for e in signs:
                degree = arrows[abs(e)-1][2]
                multiplier = Q(degree) if e > 0 else Q(1, degree)
                total += visit(advance(row, e), (e,)+w, target, label*multiplier)
        return total

    total = sum(visit(code((Q(1), Q(1)), slots[j]), (), j, 1) for j in positions)
    assert got == expected, min(got ^ expected, key=lambda x: len(x[1]))
    assert total == 42129 and len(got) == 582
    assert (0, (2, -1), 0, 2) not in got
    assert (2, (4,), 2, 2) in got
    # Directed paths 0 -> 1 of length at most 3: 4, 8 and 4*(-3)*4, 4*(-3)*8 = 8*(-3)*4, 8*(-3)*8.
    assert sorted({lab for (i, w, j, lab) in got if (i, j) == (0, 1)}) == [-192, -96, -48, 4, 8]
    print(f"Cancelling-pair insertion and rational rows agree on all {total} choices, with {len(got)} accepted.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    denominators()
    paths(args.mutate)
