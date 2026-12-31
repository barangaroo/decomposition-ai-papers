"""Check the scalar and angle identities used in rotation/PROOF.md."""

from fractions import Fraction as F
import sys

if not __debug__:
    raise RuntimeError("Assertions required")


def support(mutate=False):
    # Angles in degrees as a constant plus multiples of beta and lambda.
    # Verify all dot-product angles before bounding their cosines.
    b, l = (0, 1, 0), (0, 0, 1)

    def add(*z):
        return (sum(t[0] for t in z) % 360, sum(t[1] for t in z), sum(t[2] for t in z))

    def neg(t):
        return tuple(-x for x in t)

    def sub(x, y):
        return add(x, neg(y))

    p, q, s = (0, 0, 0), (120, 0, 0), (240, 0, 0)
    rot = add(q, neg(b), neg(l))
    u = add((30, 0, 0), b)
    v = add(rot, u, (180, 0, 0))
    assert v == (330, 0, -1)
    assert sub(q, u) == (90, -1, 0)
    assert sub(v, s) == (90, 0, -1)
    assert sub(add(q, rot), v) == (270, -1, 0)
    assert sub(sub(s, rot), u) == (90, 0, 1)
    # z1 = R^{-1} L q + R^{-1} v, z2 = L^{-1} s + u.
    a, c = sub(add(q, rot), q), sub(s, rot)
    assert sub(a, v) == (150, -1, 0)
    assert sub(add(q, c), u) == (210, 0, -1 if mutate else 1)
    assert sub(sub(v, q), v) == s
    assert sub(add(q, u), u) == q
    assert sub(add(q, a), u) == (210, -2, -1)
    assert sub(c, v) == (150, 1, 2)
    assert sub(u, v) == (60, 1, 1)
    # For a centered rotation of finite order m, test the exceptional small orders.
    assert [
        (k, m)
        for m in range(1, 5)
        for k in range(1, m)
        if m < 4 * k < 2 * m and m % 2 == 0 and m % 3
    ] == []


def displacement():
    # sin(t) >= t*(1-t^2/6), t in [0,1/10],
    # implies the stated estimate on the inverse chord length.
    assert 2 * F(1, 10) * (1 - F(1, 600)) > F(1, 6)
    assert 1 / (1 - F(1, 600)) < F(101, 100)
    assert (20 * F(101, 100) * F(857, 10000)) ** 2 < 3


def base():
    # Six equal angular sectors of a disk. A step of one sector
    # attains the visit bound in a full period.
    m = 6
    for i in range(m):
        assert sum((i + n) % m == 0 for n in range(m)) == 1
    # Parallel strips of a rectangle attain the translation bound.
    for k in range(2, 11):
        assert F(1, k) * k == 1


if sys.argv[1:] == ["--base"]:
    base()
    print("sector and strip controls")
else:
    assert sys.argv[1:] in ([], ["--mutate"])
    support("--mutate" in sys.argv)
    displacement()
    print("peak dot products and small-chord inequalities")
