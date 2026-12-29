"""A separate finite proof from all affine maps to the three-dimensional binary space."""
from itertools import combinations, product
from fractions import Fraction as F
import sys

if not __debug__:
    raise SystemExit("Run without -O.")


def zeros():
    sets = set()
    for c, x, y, z in product(range(8), repeat=4):
        row = (c, c^x, c^y, c^x^y, c^z, c^z^x, c^z^y, c^z^x^y)
        sets.add(sum((value == 0) << j for j, value in enumerate(row)))
    return sorted(sets)


def incidence(mutate):
    flats = zeros()
    assert len(flats) == 52 and flats[0] == 0 and flats[-1] == 255
    cover = {h: 0 for h in flats}
    # Condition on a zero of a single binary affine equation on a plane.
    for f in range(1, 8):
        for c in [0, 1]:
            outside = sum(1 << i for i in range(8) if (i & f).bit_count() % 2 == c)
            assert outside in flats and outside.bit_count() == 4
            for j in range(8):
                if not (outside >> j) & 1:
                    continue
                for h in flats:
                    if h & outside == h and h & (1 << j):
                        cover[h] += 1

    neighbor = distant = 0
    cost = F(0)
    for a, b in combinations(flats, 2):
        p = (a ^ b).bit_count()
        q = (255 ^ (a | b)).bit_count()
        if p == 1:
            charge = 3 if not a else 1
            assert b.bit_count() == a.bit_count()+1 <= 2
            cover[b] -= charge
            neighbor += F(4, charge)
        else:
            distant += 2
            cost += 2*F(1, 8)**(p-2)*F(7, 25)**q
    assert cover[0] == cover[255] == 0
    assert all(cover[h] == 4 for h in flats[1:-1])
    assert neighbor == F(704, 3) and distant == 2524
    assert 4_000_000_000_000*cost == 10_741_705_123_417
    b = F(5, 64)
    # Use the full binomial loss in the large block.
    retained = (1-F(63, 64)**4)*64-cost-56*b**2-(8+neighbor)*b**3
    floor = F(4, 5) if mutate else F(3, 4)
    assert retained > floor, "large-block margin"
    print("4096 affine maps pay every charge with four quarter units left per mixed flat")


def inverse():
    u = F(17, 16)
    p = 1-F(63, 64)**2/u
    t = (1-2*p)**2
    assert t > F(1, 2) and (1-t)*t > 1-u**-4
    assert u**-4 > 1-F(1, 3)*F(2, 3)
    assert F(13, 16)**2 < F(2, 3) and F(5, 8)**2 > F(1, 3)
    # Check all-cut transfer constants for deleting or attenuating k <= a/16 entries.
    b = lambda p: 1-4*p*(1-p)*(1-2*p)**2
    assert F(15, 16)**4 > b(F(1, 10))
    assert F(19, 20)**4 > b(F(7, 100))
    assert F(949, 1000)**2 > F(9, 10)  # Bound the radicals separately below.
    assert F(948, 1000)**2 < F(9, 10)
    assert F(975, 1000)**2 > F(19, 20)
    assert 4*F(16, 15)*(F(27, 1000))**2 < F(7, 100)**2
    assert 4*(1-7*(F(1, 16)+F(7, 200))) > 15*F(7, 100)
    print("Inverse and near-full-register transfer constants checked")


if __name__ == '__main__':
    incidence('--mutate' in sys.argv)
    inverse()
