#!/usr/bin/env python3
"""Check the new local-to-global step at the stated dimensions and a solved control."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations, product

from check import HERE, canonical, inputs, stars

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


def independent(points):
    for x, y in combinations(points, 2):
        if all((a-b) % 9 in (0, 1, 8) for a, b in zip(x, y)):
            return False
    return True


def boxes(word, axes):
    return product(*[((word[i]-1) % 9, word[i]) for i in axes])


def incidences(points):
    """Count the same labeled squares by traversing lines and by traversing planes."""
    n = len(points[0])
    assert independent(points)
    axes = list(range(n))
    edges = list(combinations(axes, 2))
    # Count by full binary boxes, including boxes that miss every word.
    direct = Counter()
    lines = defaultdict(int)
    for x in points:
        for i in axes:
            other = [a for a in axes if a != i]
            for box in boxes(x, other):
                lines[i, box] |= 1 << x[i]
    for b in product(range(9), repeat=n):
        m = []
        for i in axes:
            p = lines[i, b[:i]+b[i+1:]]
            m.append(canonical(((p >> b[i]) | (p << (9-b[i]))) & 511))
        assert len({bool(x & 3) for x in m}) == 1
        for i, j in edges:
            direct[tuple(sorted((m[i], m[j])))] += 1
    # Recompute all line masks from planar projections, one square at a time.
    planar = Counter()
    total_planes = total_points = 0
    for i, j in edges:
        side = [a for a in axes if a not in (i, j)]
        slices = defaultdict(list)
        for x in points:
            for box in boxes(x, side):
                slices[box].append((x[i], x[j]))
        planar[0, 0] += (9**(n-2)-len(slices))*81
        total_planes += 9**(n-2)
        total_points += sum(map(len, slices.values()))
        for T in slices.values():
            assert len(set(T)) == len(T) and independent(T)
            for u, v in product(range(9), repeat=2):
                a = sum(1 << ((x-u) % 9) for x, y in T if (y-v) % 9 < 2)
                b = sum(1 << ((y-v) % 9) for x, y in T if (x-u) % 9 < 2)
                planar[tuple(sorted((canonical(a), canonical(b))))] += 1
    # Compare positive counts only: before Python 3.10 Counter equality also compares zero entries.
    assert min(planar.values()) >= 0 and min(direct.values()) >= 0
    assert +planar == +direct
    assert total_points == len(edges) * len(points) * 2**(n-2)
    assert total_planes * 81 == sum(planar.values())
    assert sum(direct.values()) == len(edges)*9**n
    assert sum(z for (a, b), z in direct.items() if a & 3) == len(edges)*len(points)*2**n


def main():
    args = argparse.ArgumentParser()
    options = args.add_mutually_exclusive_group()
    options.add_argument("--base", action="store_true")
    options.add_argument("--mutate", action="store_true")
    cfg = args.parse_args()
    if cfg.base:
        X = [(x, y) for x, y in product(range(9), repeat=2) if (x+4*y) % 9 in (0, 2)]
        # At most four words in each of nine adjacent-row pairs, each word counted twice.
        assert len(X) == 9*4//2 == 18
        incidences(X)
        print("Solved base case passed for 18 words in the square")
        return
    for d, _ in inputs(HERE):
        if cfg.mutate:
            # Force a positive score at every repetition of one occupied-line label.
            d["occupied"][0] = 1
        counts = stars(d)
        if d["power"] == 6:
            m = d["threshold"]
            assert m == 6774
            cost = 15 * 9**6 * d["square_credit"]
            payment = 15 * 16 * d["point_debit"]
            assert (m-1)*payment < cost <= m*payment
        print(d["power"], counts)
    # Includes a sparse wrap-around configuration with nonsymmetric labels,
    # so the two traversals also meet empty boxes, empty lines and unequal axes.
    layer = [(x, y, (-x-2*y)*7 % 9) for x, y in product(range(9), repeat=2)]
    assert len(layer) == 81
    incidences(layer)
    incidences([(a, b, c, (a+2*b) % 9, (b-c) % 9) for a, b, c in layer[::3]])
    print("Axis-pair counting and both full star inequalities passed")


if __name__ == "__main__":
    main()
