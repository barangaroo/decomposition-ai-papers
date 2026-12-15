"""Rational checks for the four-dimensional quarter-turn estimates."""

from fractions import Fraction as F
from itertools import combinations


def main():
    # An outer polygon for the nearest-contact cell provides a second check
    # on its use in the first mixed-radius estimate.
    upper_R, lower_R, upper_Y = F(7, 12), F(4, 7), F(11, 30)
    assert lower_R**2 < F(1, 3) < upper_R**2
    assert (1 + 2*upper_Y)**2 > 3
    left = lower_R*upper_Y
    right = upper_R-left
    vertices = [(0, 0), (upper_R, 0)]
    vertices.extend((x, y) for x in (left, right) for y in (-upper_Y, upper_Y))
    outer = max((x-u)**2+(y-v)**2 for (x,y), (u,v) in combinations(vertices, 2))
    assert outer < F(57, 100)

    # The exact planar squared diameter in the proof is 4-2 sqrt(3).
    assert F(12, 7)**2 < 3 and F(173, 100)**2 < 3 and F(7, 5)**2 < 2
    first_h, first_delta = F(251, 250), F(3, 20)
    target = F(124877, 125000)
    assert F(4, 7) + (first_delta+first_h/2)**2 < target
    assert outer + (first_delta+first_h/2)**2 < target
    assert first_h**2 - F(2, 5)*first_delta**2 == target < 1
    assert 1 + 2*F(1, 500) == first_h

    second_h, second_delta = F(503, 500), F(7, 40)
    mixed_upper = 4 - 2*F(173, 100) + (second_delta+second_h/2)**2
    angular_upper = second_h**2 - F(2, 5)*second_delta**2
    assert mixed_upper == F(999684, 1000000) < 1
    assert angular_upper == F(999786, 1000000) < F(9997861, 10000000) < 1

    # For D=29/50, (3+D^2)^2<12 is equivalent to D^2<2 sqrt(3)-3.
    transverse_diameter = F(29, 50)
    assert (3+transverse_diameter**2)**2 < 12
    print(f"Quarter-turn squared diameter <= {target} at h={first_h}; "
          f"second pair bounds < {mixed_upper} and {angular_upper} at h={second_h}.")
    print("The Hausdorff and two-circle thresholds pass.")


if __name__ == "__main__":
    main()
