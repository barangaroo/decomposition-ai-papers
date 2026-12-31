"""Check coverage exactly on slices by integral tree order and rational q."""

from fractions import Fraction as F
from pathlib import Path
import json
import sys

if not __debug__:
    raise SystemExit("Run without -O")

HERE = Path(__file__).resolve().parent
THOUSAND = 1000
# Left and right, theta, D (zero means unused), h, c. Units 1/1000.
bands = [
    (250, 280, 1750, 0, 825, 150),
    (280, 300, 1550, 0, 825, 150),
    (300, 330, 1230, 0, 825, 150),
    (330, 334, 1140, 0, 825, 150),
    (334, 375, 1140, 0, 800, 180),
    (375, 400, 960, 1000, 800, 180),
    (400, 412, 940, 820, 800, 180),
    (412, 440, 940, 820, 780, 200),
    (440, 470, 860, 620, 780, 200),
    (470, 490, 785, 540, 765, 220),
    (490, 500, 785, 520, 765, 220),
]


def covers(low, high, intervals):
    pos = low
    for a, b in sorted(intervals):
        assert a <= b
        if a > pos:
            break
        if b > pos:
            pos = b
        if pos >= high:
            return True
    return pos >= high


def sources():
    cert = json.loads((HERE.parent / "variance" / "potentials.json").read_text())
    laps = json.loads((HERE.parent / "laplace.json").read_text())
    assert bands[0][0] == 250 and bands[-1][1] == 500
    assert all(r[1] == s[0] for r, s in zip(bands, bands[1:]))
    for a, b, t, d, h, c in bands:
        assert F(h, 1000) ** 1000 * 3**c < 1
        for lo, hi in [(a, b), (1000 - b, 1000 - a)]:
            for mode, limit in [(1, t), (0, d)]:
                if limit:
                    assert covers(
                        lo,
                        hi,
                        [(x, y) for k, x, y, z, *_ in cert if k == mode and z <= limit],
                    )
            good = []
            for block in laps:
                x, y, f = [F(*p) for p in block["range"]]
                if f <= F(h, 1000):
                    good.append((x, y))
            assert covers(F(lo, 1000 - lo), F(hi, 1000 - hi), good)


def main():
    sources()
    records = []
    for i, line in enumerate((HERE / "boxes.txt").read_text().splitlines()):
        idx, t, d, h, a, b, s, u, l, r, P, Q, xi, g, z, beta = map(int, line.split())
        assert i == idx and P >= abs(Q) and abs(xi) <= 4 * 10**9
        assert 0 <= g and z >= 0 and (g == 0 or d > 0)
        assert 40 <= s <= u <= 799 and 0 <= l < r and a < b
        records.append((t, d, h, a, b, s, u, l, r))
    if "--mutate" in sys.argv:
        # Remove the certificates for the initial q strip at n=40.
        records = [row for row in records if row[3] != 250000 or row[5] != 40]
    used = set()
    count = 0
    for lo, hi, t, d, h, c in bands:
        cells = [
            (i, a, b, s, u, l, r)
            for i, (tt, dd, hh, a, b, s, u, l, r) in enumerate(records)
            if lo * 1000 <= a < b <= hi * 1000 and (t, d, h) == (tt, dd, hh)
        ]
        used.update(row[0] for row in cells)
        for n in range(40, 41 if "--base" in sys.argv else 800):
            at_n = [(a, b, l, r) for _, a, b, s, u, l, r in cells if s <= n <= u]
            edges = sorted(
                {lo * 1000, hi * 1000} | {x for a, b, l, r in at_n for x in (a, b)}
            )
            for f, g in zip(edges, edges[1:]):
                intervals = [(l, r) for a, b, l, r in at_n if a <= f and g <= b]
                assert covers(c * n, 1000 * n, intervals), (n, f, g, "uncovered")
                count += 1
    assert len(used) == len(records)
    print(len(records), "boxes;", count, "(n, q interval) slices covered")


if __name__ == "__main__":
    main()
