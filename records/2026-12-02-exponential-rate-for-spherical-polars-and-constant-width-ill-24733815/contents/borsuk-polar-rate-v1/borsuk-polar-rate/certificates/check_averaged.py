"""Independent rational certificate for the averaged affine-lift polar estimate."""

from fractions import Fraction
from itertools import product


def verify():
    radius_cut = Fraction(531, 1000)
    threshold = Fraction(4027, 10000)  # squared support threshold
    projection = Fraction(3596, 10000)  # squared conic projection threshold
    left_lift = Fraction(527, 1000)
    right_lift = Fraction(2376, 10000)
    chord = 1 + Fraction(1, 10**8)
    correlation = 1 - chord**2 / 2
    max_norm = 1 / correlation - 1  # squared norm in gnomonic coordinates
    endpoints = (radius_cut, max_norm)

    def lift(a):
        return left_lift + (right_lift - left_lift) * (a - radius_cut) / (1 - radius_cut)

    # Opposite directional winners above sqrt(threshold) must both have
    # squared norm greater than radius_cut. The bound is increasing in A.
    intercept = (1 - threshold)**2 / (1 + threshold) - threshold
    assert threshold < radius_cut and intercept < 1
    assert (radius_cut + intercept) / (1 + radius_cut) < correlation**2

    # Acuteness lower bound is separately concave, hence attains its
    # minimum at one of these four corners of the full squared-norm box.
    for a, b in product(endpoints, repeat=2):
        deficit = 1 - lift(a) * lift(b)
        assert 0 < deficit
        assert deficit**2 < correlation**2 * (1 + a) * (1 + b)

    # Maximize the conditional estimate over the last coordinate of the
    # random unit vector. The resulting bound reduces to this convex
    # function of the squared norm. Strictness gives a uniform gap.
    for a in endpoints:
        assert 0 < lift(a) < 1
        assert projection * a + (projection + threshold) * lift(a)**2 < threshold

    # The strip |last coordinate|<=1/2 retains the conic event's
    # exponential rate, with a strict gap outside the strip.
    beta_weight = 4 * projection * (1 - projection)
    assert 0 < projection < Fraction(1, 2)
    assert (1 - Fraction(1, 2)**2)**2 < beta_weight

    base_fourth = (1 + threshold)**2 / beta_weight
    assert base_fourth == Fraction(196756729, 92115136)
    assert base_fourth < Fraction(120892581, 100000000)**4 < Fraction(3, 2)**2
    return base_fourth


if __name__ == "__main__":
    print("Averaged affine lift verified exactly. Fourth power:", verify())
