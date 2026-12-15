"""Exact checks of the finite constants for the box-complex width bound."""
from fractions import Fraction as F
from itertools import combinations, product


def support_bound(a, b):
    return 1 - F(1, 2*a) - F(1, 2*b)


def check():
    for d in range(1, 101):
        choices = [(a, b) for a in range(1, d+2)
                   for b in range(a, d+3-a)]
        p, q = (d+2)//2, (d+3)//2
        maximum = max(support_bound(a, b) for a, b in choices)
        assert [(a, b) for a, b in choices if support_bound(a, b) == maximum] == [(p, q)]
    sizes4 = [(a, b) for a in range(1, 6) for b in range(a, 7-a)]
    assert support_bound(3, 3) == F(2, 3)
    assert max(support_bound(a, b) for a, b in sizes4 if (a, b) != (3, 3)) == F(5, 8)
    # Each block is half the orthogonal projector onto a coordinate sum-zero plane.
    gram = [[(F(i == j, 2)-F(1, 6)) if i//3 == j//3 else F(0)
             for j in range(6)] for i in range(6)]
    for i, j in product(range(6), repeat=2):
        assert sum(gram[i][k]*gram[k][j] for k in range(6)) == gram[i][j]/2
    assert sum(2*gram[i][i] for i in range(6)) == 4
    for i, j in combinations(range(6), 2):
        dij = gram[i][i]+gram[j][j]-2*gram[i][j]
        assert dij == (1 if i//3 == j//3 else F(2, 3))
    eta = F(1, 10000)
    assert (F(1, 3)-F(3, 10))**2 > 2*eta
    assert 1-eta/F(3, 10)**2 > F(2, 3)-eta
    print("Sharp balanced supports in dimensions 1 to 100; rank-four Gram matrix and all 15 distances checked.")
    print("Unbalanced support bound 5/8; balanced squared width inverse 2/3; stability threshold checked.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check()
