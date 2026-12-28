"""Section 4: the staircase of four unit squares turns in the corridor of width W = 4(sqrt2 - 1).

The proof in Section 4 covers every angle 0 <= theta <= pi/2 of the turn. This program checks it exactly at sampled angles: the
quarter-turn angles whose half-angle tangent is i/N (i = 0..N) and the angle pi/4 (half-angle
tangent sqrt2 - 1). At each angle the assembly is pushed against the two outer walls (Lemma 1, Section 3.1), and the
largest value over the assembly of min(X - x, y - Y0) is computed exactly in Q(sqrt2); it must be
at most W, with equality at pi/4. The incoming and outgoing poses must lie in the two strips.
Usage: python3 motion.py [N]   (default N = 2000)
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import sys
from fractions import Fraction
from qsqrt2 import F, SQ2, W, D, rot, fmax, fmin


def q(p, r):
    return F(Fraction(p, r))

CENTRES = [(q(-3, 2), D), (q(-1, 2), F(0)), (q(1, 2), F(0)), (q(3, 2), D)]


def squares(c, s, centres=CENTRES):
    """Vertices (counterclockwise) of the unit squares after rotation by the angle (c, s)."""
    out = []
    for x0, y0 in centres:
        vs = []
        for dx, dy in ((q(1, 2), q(-1, 2)), (q(1, 2), q(1, 2)), (q(-1, 2), q(1, 2)), (q(-1, 2), q(-1, 2))):
            x, y = x0 + dx, y0 + dy
            vs.append((c * x - s * y, s * x + c * y))
        out.append(vs)
    return out


def worst_deficit(polys):
    """max over the assembly of min(X - x, y - Y0), exactly. Max of a concave piecewise-linear
    function over a convex polygon: attained at a vertex or where an edge meets X - x = y - Y0."""
    X = fmax(x for p in polys for x, _ in p)
    Y0 = fmin(y for p in polys for _, y in p)
    best = None
    for p in polys:
        cands = list(p)
        for (x1, y1), (x2, y2) in zip(p, p[1:] + p[:1]):
            g1 = (X - x1) - (y1 - Y0)
            g2 = (X - x2) - (y2 - Y0)
            if g1.sign() * g2.sign() < 0:
                lam = g1 / (g1 - g2)
                cands.append((x1 + lam * (x2 - x1), y1 + lam * (y2 - y1)))
        for x, y in cands:
            m = fmin([X - x, y - Y0])
            if best is None or m > best:
                best = m
    return best, X, Y0


def run(n, width=W, centres=CENTRES):
    assert len(centres) == 4, "the assembly must have four squares"
    assert n >= 1, "need at least one sample interval"
    # Interiors pairwise disjoint: axis-parallel unit squares with disjoint open x-intervals.
    xs = sorted(x for x, _ in centres)
    assert all(b - a >= 1 for a, b in zip(xs, xs[1:]))
    # Incoming pose: height of the assembly at angle 0 equals the strip width.
    p0 = squares(F(1), F(0), centres)
    assert fmax(y for p in p0 for _, y in p) - fmin(y for p in p0 for _, y in p) <= width
    # Outgoing pose (angle pi/2): width of the assembly equals the strip width.
    p1 = squares(F(0), F(1), centres)
    assert fmax(x for p in p1 for x, _ in p) - fmin(x for p in p1 for x, _ in p) <= width
    worst = F(0)
    for i in range(n + 1):
        c, s = rot(q(i, n))
        m, _, _ = worst_deficit(squares(c, s, centres))
        assert m <= width, ("corner violated", i, float(m))
        worst = m if m > worst else worst
    c, s = rot(SQ2 - 1)
    m, _, _ = worst_deficit(squares(c, s, centres))
    assert m <= width
    return worst, m


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    assert n >= 1, "need at least one sample interval"
    assert CENTRES == [(q(-3, 2), D), (q(-1, 2), F(0)), (q(1, 2), F(0)), (q(3, 2), D)]   # Proposition 7
    worst, diag = run(n)
    assert diag == W, diag                        # the corner is touched at pi/4
    # explicit contact witness: the point (0, 1/2) has both deficits equal to W at pi/4
    c, s = rot(SQ2 - 1)
    _, X, Y0 = worst_deficit(squares(c, s))
    x, y = c * 0 - s * q(1, 2), s * 0 + c * q(1, 2)
    assert X - x == W and y - Y0 == W
    assert worst <= W
    area = F(4) / (W * W)
    assert area == q(3, 4) + SQ2 / 2              # 4/W^2 = (3 + 2 sqrt2)/4
    print(f"largest smaller deficit over {n + 1} sampled angles: {float(worst):.12f}; at pi/4 exactly W = 4(sqrt2-1) ~ {float(W):.12f}")
    print(f"MOTION OK: staircase fits the corridor of width 4(sqrt2-1) at {n + 2} exact angles including pi/4 (equality there, witness (0,1/2)); area 4/W^2 = (3+2sqrt2)/4")


if __name__ == "__main__":
    main()
