"""First proof of coverage for orders 25..39. Clip the mean by the Jensen bound."""

from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run without -O")
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "finite"))
from cover import covers, bands, sources


def main():
    sources()
    enhanced = bands[:8] + [
        (440, 455, 860, 620, 780, 200),
        (455, 470, 800, 560, 780, 200),
    ] + bands[-2:]
    cells = []
    for i, line in enumerate((HERE / "boxes.txt").read_text().splitlines()):
        idx, t, d, h, a, b, s, u, l, r, P, Q, xi, g, z, beta = map(int, line.split())
        assert idx == i and 25 <= s <= u <= 39 and 0 <= l < r
        assert P >= abs(Q) and z >= 0 and g >= 0 and (d > 0 or not g)
        assert abs(xi) <= 4 * 10**9
        cap, cost = t, d
        if a >= 455000:
            cap += 480000 // r
            cost += 900 // u
        cells.append((a, b, s, u, l, r, cap, cost, h))
    if "--mutate" in sys.argv:
        cells = [row for row in cells if row[0] < 490000]
    used = set()
    count = 0
    for x, y, theta, D, h, c in enhanced:
        subset = []
        for i, (a, b, s, u, l, r, t, d, f) in enumerate(cells):
            if x * 1000 <= a < b <= y * 1000:
                assert (t, d, f) == (theta, D, h)
                subset.append((a, b, s, u, l, r))
                used.add(i)
        for n in range(25, 26 if "--base" in sys.argv else 40):
            rows = [(a, b, l, r) for a, b, s, u, l, r in subset if s <= n <= u]
            endpoints = sorted({i for a, b, l, r in rows for i in (l, r)} | {n*c, n*1000})
            for m, w in zip(endpoints, endpoints[1:]):
                if w <= n*c or m >= n*1000:
                    continue
                assert covers(x*1000, y*1000,
                              [(a, b) for a, b, l, r in rows if l <= m < w <= r]), (n, x, m)
                count += 1
    assert len(used) == len(cells)
    print(len(cells), "boxes", count, "mean slices")


if __name__ == "__main__":
    main()
