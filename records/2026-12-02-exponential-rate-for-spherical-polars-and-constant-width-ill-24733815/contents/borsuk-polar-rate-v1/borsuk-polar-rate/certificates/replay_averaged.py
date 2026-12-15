"""Exact replay of the averaged strip and affine lift polar bound."""
from fractions import Fraction as Q


CHORD = 1 + Q(1, 10**7)
MIN_DOT = 1 - CHORD**2/2
CUTOFF = Q(531, 1000)
TAU = Q(4027, 10000)
Q_SMALL = Q(3596, 10000)
BETA_UP = Q(1208925809,10**9)


def lift_height(radius_squared):
    left, right = Q(527, 1000), Q(2376, 10000)
    return left + (radius_squared-CUTOFF)*(right-left)/(1-CUTOFF)


def verify_geometry():
    max_radius_sq = 1/MIN_DOT-1
    endpoints = [(a, lift_height(a)) for a in (CUTOFF, max_radius_sq)]
    # The numerator with opposite longitudinal projections d,e >= sqrt(tau)
    # can use (1-de)_+, including when 1-de is negative. Optimize the
    # complementary transverse component by Cauchy-Schwarz. The resulting
    # upper bound on the dot, squared, is increasing in squared radius A.
    axial = (1-TAU)**2/(1+TAU)
    assert 1+TAU > axial
    assert (axial+CUTOFF-TAU)/(1+CUTOFF) < MIN_DOT**2
    assert 0 < TAU < CUTOFF < max_radius_sq
    # The pairwise acuteness kernel is separately concave in the two
    # squared radii. Thus all of its values are bounded below at corners.
    for a, s in endpoints:
        assert 0 < s < 1
        for b, u in endpoints:
            deficit = 1-s*u
            assert deficit > 0
            assert MIN_DOT**2*(1+a)*(1+b) > deficit**2
    # After maximizing over the last coordinate by completing its square,
    # the squared cone contribution is <= q(A+s²)/(1-s²).
    # The rearranged left side is convex in A, since s is affine in A.
    for a, s in endpoints:
        assert Q_SMALL*a + (Q_SMALL+TAU)*s**2 < TAU
    beta4 = (1+TAU)**2/(4*Q_SMALL*(1-Q_SMALL))
    assert Q(1208925808, 10**9)**4 < beta4 < BETA_UP**4
    assert beta4 < Q(3,2)**2
    print("averaged polar inverse rate fourth power:", beta4)
    print("rate in (1.208925808, 1.208925809)")


# The function verify_effective_bounds of the campaign version (explicit
# finite-n Borsuk printouts) was removed for this record: the paper proves only
# an asymptotic statement with unspecified constants c and n0.


if __name__ == "__main__":
    verify_geometry()
