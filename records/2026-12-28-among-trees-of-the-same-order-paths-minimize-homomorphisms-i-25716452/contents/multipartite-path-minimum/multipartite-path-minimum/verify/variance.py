"""Check the discriminant identity behind the variance bound (7.1) and the bound itself on sample palettes."""

from fractions import Fraction
from itertools import product
import sys

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")

import sympy as sp

m, s, c, x, y = sp.symbols("m s c x y")
g = 3 * (s + 1) * (m * (m - c) ** 2 + 3 * (c - s / 3) ** 2) - 3 * (m + s) * (c - 1)
goal = sp.expand(-4 * sp.discriminant(g, c) - 7164)
# The polynomial displayed in Section 7 of the paper, in x = s - 3 and y = 2m - s - 1.
DISPLAYED = (
    6 * x**5 + 90 * x**4 + 432 * x**3 + 1239 * x**2 + 4068 * x
    + y * (42 * x**4 + 642 * x**3 + 3840 * x**2 + 10818 * x + 12204)
    + y**2 * (90 * x**3 + 1062 * x**2 + 4248 * x + 5751)
    + y**3 * (54 * x**2 + 414 * x + 792)
)


def sample_bound():
    # Inequality (7.1): (1 + d0) sigma^2 > c - 1 for ordinary weights >= 1 with at least four
    # entries and B + 1 < 3 max. Exact rational arithmetic on a grid of palettes.
    tested = 0
    for k in (4, 5, 6, 8):
        for base in product((1, 2, 3, Fraction(7, 2)), repeat=3):
            for mult in (1, 3, 10, 1000):
                u = sorted([Fraction(1)] * (k - 3) + list(base))
                top = mult * sum(u)
                u.append(top)
                B = sum(u)
                if not B + 1 < 3 * max(u):
                    continue
                cbar = sum(a * a for a in u) / B
                sigma2 = sum(a * (a - cbar) ** 2 for a in u) / B
                d0 = B - cbar
                assert (1 + d0) * sigma2 > cbar - 1, (u,)
                tested += 1
    return tested


def main(args):
    assert g.subs({s: 3, m: 2, c: 1}) == 24
    assert goal.subs({s: 3, m: 2}) == 0
    if args == ["--base"]:
        print("Endpoint m=2, s=3, c=1 passed.")
        return
    assert not args or args == ["--mutate"]
    sub = sp.expand(goal.subs({s: 3 + x, m: (4 + x + y) / 2}))
    assert sp.expand(sub - DISPLAYED) == 0, "displayed polynomial differs"
    slack = sp.Poly(sub - int("--mutate" in args), x, y, domain="ZZ")
    assert min(slack.coeffs()) > 0, "negative coefficient"
    assert len(slack.terms()) == 17 and slack.total_degree() == 5
    # The leading coefficient of g in c is positive.
    a = sp.Poly(g, c).all_coeffs()[0]
    assert sp.expand(a - 3 * (s + 1) * (m + 3)) == 0
    print("Sample palettes satisfying (7.1):", sample_bound())
    print("Discriminant identity: -4 disc(g) - 7164 has 17 positive coefficients in x, y.")


if __name__ == "__main__":
    main(sys.argv[1:])
