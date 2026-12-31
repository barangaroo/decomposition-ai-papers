"""Second coverage proof. Check the losses directly against the terminal reserves."""

from fractions import Fraction as F
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run without -O")
root = Path(__file__).resolve().parent
sys.path.insert(0, str(root.parent / "finite"))
from area import area, check_prices

bounds = [
    (455, 470, 800, 560), (470, 490, 785, 540), (490, 510, 785, 520),
    (510, 530, 785, 520), (530, 545, 800, 560),
]


def main():
    cells = {n: [] for n in range(25, 40)}
    src = set()
    for i, row in enumerate((root / "boxes.txt").read_text().splitlines()):
        idx, t, d, h, a, b, s, u, l, r, P, Q, xi, g, z, beta = map(int, row.split())
        assert idx == i and l < r and s <= u
        assert P + Q >= 0 and P - Q >= 0 and z >= 0 and g >= 0 and (d > 0 or not g)
        assert -4000000000 <= xi <= 4000000000
        if a < 455000:
            assert b <= 455000
            src.add((a, b, t, d, h))
        else:
            # Existing bounds in Proposition 3 are at most 2,1 for both orientations.
            # Use the stronger table only for these variances, keeping the old h.
            src.add((a, b, 2000, 1000, h))
            for low, high in [(a, b), (1000000-b, 1000000-a)]:
                assert 455000 <= low < high <= 545000
                for x, y, theta, D in bounds:
                    if low < 1000*y and high > 1000*x:
                        assert F(theta-t, 1000)*F(1, 4)*F(r, 1000) <= F(3, 25)
                        assert F(D-d, 1000)*u <= F(9, 10)
        for n in range(s, u + 1):
            cells[n].append((a, b, l, r))
    for row in src:
        check_prices(*row)
    print("Exact projected area", sum(area(rs, n) for n, rs in cells.items()))


if __name__ == "__main__":
    main()
