"""Second coverage proof by area, using the two propositions' price tables directly."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O")

# Endpoints in thousandths. Zero indicates absence of a variance bound on M.
rates = (
    (250, 280, 1750, 0), (280, 300, 1550, 0), (300, 330, 1230, 0),
    (330, 375, 1140, 0), (375, 400, 960, 1000), (400, 440, 940, 820),
    (440, 470, 840, 620), (470, 490, 785, 540), (490, 510, 785, 520),
    (510, 530, 785, 520), (530, 560, 860, 600), (560, 600, 940, 780),
    (600, 625, 960, 1000), (625, 680, 1140, 0), (680, 750, 1180, 0),
)
activities = ("1/3", "1/2", "7/10", "22/25", "6/5", "9/5", "23/10", "3")
laplace = (825, 800, 780, 765, 760, 780, 800)
# Define a common subgraph of the true Jensen lower bound, in millionths of q.
strips = (
    (250000, 334000, 150), (334000, 412000, 180),
    (412000, 470000, 200), (470000, 500000, 220),
)


def check_prices(a, b, t, d, h):
    for lo, hi in ((a, b), (10**6 - b, 10**6 - a)):
        assert 250000 <= lo < hi <= 750000
        for x, y, u, v in rates:
            if x * 1000 < hi and y * 1000 > lo:
                assert t >= u and (d == 0 or 0 < v <= d)
        for x, y, need in zip(activities, activities[1:], laplace):
            if Fraction(x) * (10**6 - hi) < hi and Fraction(y) * (10**6 - lo) > lo:
                assert h >= need
    for x, y, floor in strips:
        if x < b and y > a:
            assert 3**floor * h**1000 < 1000**1000


def area(rectangles, order):
    for (a, b, l, r), (x, y, u, v) in combinations(rectangles, 2):
        assert b <= x or y <= a or r <= u or v <= l
    target = sum((y - x) * (1000 - c) for x, y, c in strips) * order
    occupied = 0
    for x, y, c in strips:
        for a, b, l, r in rectangles:
            occupied += max(0, min(y, b) - max(x, a)) * max(
                0, min(r, 1000 * order) - max(l, c * order)
            )
    assert occupied == target, (order, occupied, target)
    return occupied


def main():
    boxes = [[] for _ in range(800)]
    terms = set()
    for i, line in enumerate(Path(__file__).with_name("boxes.txt").read_text().splitlines()):
        idx, t, d, h, a, b, start, end, l, r, p, q, w, g, z, y = map(int, line.split())
        assert idx == i and 40 <= start <= end < 800 and l < r
        assert p + q >= 0 and p - q >= 0 and g >= 0 and z >= 0 and (d > 0 or not g)
        assert -4 * 10**9 <= w <= 4 * 10**9
        terms.add((a, b, t, d, h))
        for n in range(start, end + 1):
            boxes[n].append((a, b, l, r))
    for term in terms:
        check_prices(*term)
    total = sum(area(boxes[n], n) for n in range(40, 800))
    print("Exact covered area in grid units", total, "for all 760 orders")


if __name__ == "__main__":
    main()
