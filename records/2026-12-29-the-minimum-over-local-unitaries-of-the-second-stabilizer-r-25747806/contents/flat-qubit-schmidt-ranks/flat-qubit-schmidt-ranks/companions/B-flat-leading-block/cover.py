"""Count affine zero sets, price the neighboring pairs and bound all other pairs."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import sys

if not __debug__:
    raise SystemExit("Enable assertions. Do not run with -O.")


def affine_sets(n):
    # The empty set and every subset closed under ternary addition.
    v = range(1 << n)
    for code in range(1 << len(v)):
        h = frozenset(i for i in v if code >> i & 1)
        if all(i ^ j ^ k in h for i, j, k in product(h, repeat=3)):
            yield h


def base():
    faces = list(affine_sets(2))
    assert Counter(map(len, faces)) == {0: 1, 1: 4, 2: 6, 4: 1}
    v = frozenset(range(4))
    lines = [h for h in faces if len(h) == 2]
    for h in faces:
        if len(h) in (1, 2):
            assert sum(len(h) for f in lines if f <= v-h) == (3 if len(h) == 1 else 2)
    print("Square checked with 12 affine zero sets and 6 lines")


COUNTS = {(2, 4): 168, (2, 5): 336, (2, 6): 112,
          (3, 4): 112, (3, 5): 336, (4, 0): 28, (4, 2): 168,
          (4, 3): 448, (4, 4): 448, (5, 3): 112, (6, 0): 56,
          (6, 2): 168, (7, 0): 16, (8, 0): 16}


def cube(mutate=False):
    v = frozenset(range(8))
    flats = list(affine_sets(3))
    assert Counter(map(len, flats)) == {0: 1, 1: 8, 2: 28, 4: 14, 8: 1}
    planes = [f for f in flats if len(f) == 4]
    total = Counter()
    singles = Counter()
    cost = 0
    charge = Q(1, 3) if mutate else Q(1, 4)
    for h in flats:
        smaller = [k for k in flats if len(k) < len(h) and len(h ^ k) == 1]
        if 0 < len(h) < 8:
            share = Q(sum(len(h) for f in planes if not f & h), 4)
            e = Q(3, 4) if len(h) == 1 else charge
            assert share >= 1+e*len(smaller), "insufficient cover for neighboring pairs"
            singles[len(h)] += len(smaller)
            cost += len(smaller)/e
        for k in flats:
            p, q = len(h ^ k), len(v - h - k)
            if p >= 2:
                total[p, q] += 1
    assert total == COUNTS and sum(total.values()) == 52**2-52-2*64
    assert singles == {1: 8, 2: 56, 4: 0}
    assert cost == Q(704, 3) < 235
    print("52 flats, 64 unordered neighbors, 2524 ordered pairs at distance at least two")
    return total, cost


def bounds(counts, cost):
    y, l = Q(5, 64), Q(1, 64)
    assert Q(7, 25)**2 >= y and Q(1, 8)**2 == l
    cross = sum(n * Q(1, 8)**(p-2) * Q(7, 25)**q for (p, q), n in counts.items())
    assert cross == Q(10741705123417, 4000000000000) < Q(269, 100)
    loss = 4-6*l
    assert cross+56*y*y+(cost+8)*y**3 < Q(269, 100)+56*y*y+243*y**3 < Q(315, 100)
    assert loss - Q(315, 100) > Q(3, 4)
    c = Q(63, 64)**2
    u = Q(17, 16)
    assert c**4 + 14*c*c*(u-c)**2 + (u-c)**4 < 1
    assert c/u > Q(9, 10) and 1/u**4 > Q(3, 4)
    assert u*u/2 < c
    print("Pair coefficient", cross, "and net loss strictly above 3/4 per unit")


if __name__ == '__main__':
    base()
    if '--base' not in sys.argv:
        bounds(*cube('--mutate' in sys.argv))
