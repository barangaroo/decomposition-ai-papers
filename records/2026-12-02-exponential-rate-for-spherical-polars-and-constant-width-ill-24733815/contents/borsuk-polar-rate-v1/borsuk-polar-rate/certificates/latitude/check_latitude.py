"""Exact latitude intervals for the averaged polar bound. Uses only Python integers."""
from fractions import Fraction
from math import isqrt

F = Fraction
M = F("0.49999999")
KNOT = F("0.913")
END_HEIGHT = F("0.205")
MID_HEIGHT = (1 - KNOT) / END_HEIGHT
Q = F("0.356")
X = F("1.38819")
BASE = F("1.204")
ROOT_SCALE = 10**11


def root_upper(value):
    """An upper rational enclosure for a nonnegative square root."""
    return F(isqrt(value.numerator * ROOT_SCALE**2 // value.denominator) + 1,
             ROOT_SCALE)


def height(p):
    if p <= KNOT:
        return (1 - p) / END_HEIGHT
    return MID_HEIGHT + (END_HEIGHT - MID_HEIGHT) * (p - KNOT) / (1 - KNOT)


def mixed_excluded(a, b, tau):
    """Prove that opposing normalized supports cannot both exceed sqrt(tau)."""
    if tau >= a or tau >= b:
        return True
    v2 = (a - tau) / (1 + a)
    w2 = (b - tau) / (1 + b)
    gamma = (1 - tau) / (1 + tau)
    free_max2 = gamma**2 + (1 - gamma**2) * v2
    if v2 <= w2 * free_max2:
        return free_max2 < M**2
    # Corner maximum is gamma*sqrt((1-v2)*(1-w2)) + sqrt(v2*w2).
    first2 = gamma**2 * (1 - v2) * (1 - w2)
    second2 = v2 * w2
    gap = M**2 - first2 - second2
    return gap > 0 and gap**2 > 4 * first2 * second2


def mixed_cutoff(p):
    a = p*p/M - 1
    b = 1/M - 1
    low, high = F(0), F(1)
    assert mixed_excluded(a, b, high)
    for _ in range(22):
        midpoint = (low + high)/2
        if mixed_excluded(a, b, midpoint):
            high = midpoint
        else:
            low = midpoint
    return high


def verify_interval(left, right):
    tau = mixed_cutoff(right)
    if 1 + tau <= X:
        return
    # For t >= sqrt(1-X/(1+tau)), (1-t*t)*(1+tau) already suffices.
    cutoff = root_upper(1 - X/(1 + tau))
    h = height(left)
    radius2 = max(p*p/M - 1 + height(p)**2 for p in (left, right))
    g = root_upper(Q * radius2)
    # Maximize 1-t*t+(g+h*t)**2 on [0,cutoff].
    peak = cutoff
    if h < 1:
        peak = min(peak, g*h/(1-h*h))
    upper = 1 - peak*peak + (g+h*peak)**2
    if upper >= X:
        raise AssertionError((float(left), float(right), float(upper)))


def main():
    grid_scale = 2000
    first = F("0.707")
    assert first**2 < M
    knots = (first, KNOT, F(1))
    for p in knots:
        for r in knots:
            assert p*r + height(p)*height(r) >= 1
    assert X**2 < BASE**4 * 4*Q*(1-Q)
    assert F(3, 4)**2 < 4*Q*(1-Q)
    first_index = int(first*grid_scale)
    assert first_index == first*grid_scale and (KNOT*grid_scale).denominator == 1
    for index in range(first_index, grid_scale):
        verify_interval(F(index, grid_scale), F(index+1, grid_scale))
    print(f"Verified {grid_scale - first_index} latitude intervals and base {float(BASE)}")


if __name__ == "__main__":
    main()
