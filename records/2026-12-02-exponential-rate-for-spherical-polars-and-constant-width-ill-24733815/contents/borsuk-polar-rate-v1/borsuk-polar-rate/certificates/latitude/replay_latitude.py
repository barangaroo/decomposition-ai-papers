"""Independent two-dimensional rational certificate for the latitude argument."""
from fractions import Fraction as Q


M = Q(49999999, 10**8)
PEAK = Q(913, 1000)
TIP = Q(41, 200)
PROJECTION = Q(89, 250)
TARGET = Q(138819, 100000)
MAX_RADIUS_SQ = 1/M - 1


def lift(v):
    if v <= PEAK:
        return (1-v)/TIP
    return ((1-v)*(1-PEAK)/TIP + (v-PEAK)*TIP)/(1-PEAK)


def square_radius(v):
    return v*v/M - 1


def pair_excluded(radius_lo, radius_hi, tau):
    """Optimize the signed pair bound over both squared radii independently.

    Both θ-supports > sqrt(tau) force original unit dot <=
    f(A,B) = [1-tau+sqrt((A-tau)(B-tau))]/sqrt((1+A)(1+B)).
    On A<=B this increases in A: the derivative's sign is that of
    (1+tau)*sqrt((B-tau)/(A-tau))-(1-tau). The remaining maximum
    in B is attained at its critical point or the top endpoint.
    """
    if tau >= radius_lo:
        return True
    assert 0 < tau < 1 and tau < radius_hi
    # If both radii are <= radius_lo we may raise the smaller one up to
    # equality and then raise both: f(A,A)=1-2*tau/(1+A) increases.
    A = radius_lo
    critical = tau + (A-tau)*((1+tau)/(1-tau))**2
    if critical <= radius_hi:
        # Unconstrained maximum in B, equivalently Cauchy-Schwarz.
        top = (1-tau)**2/(1+tau) + (A-tau)
        return top < M*M*(1+A)
    B = radius_hi
    # Compare (1-tau)+sqrt((A-tau)(B-tau)) with M sqrt((1+A)(1+B)).
    fixed = (1-tau)**2
    varying = (A-tau)*(B-tau)
    margin = M*M*(1+A)*(1+B)-fixed-varying
    return margin > 0 and margin**2 > 4*fixed*varying


def certify_box(z0, z1, high_radius, g_squared, max_lift):
    # For increasing |z|, the support limit allowed by TARGET grows.
    tau = TARGET/(1-z0*z0)-1
    if pair_excluded(high_radius, MAX_RADIUS_SQ, tau):
        return True
    # Direct outward box estimate of 1-z²+(g+s*z)², with one sqrt
    # comparison by squaring positive quantities.
    cross = max_lift*z1
    margin = TARGET-1 + z0*z0-g_squared-cross*cross
    return margin > 0 and margin**2 > 4*g_squared*cross*cross


def certify_latitude(lo, hi):
    max_lift = lift(lo)
    assert max_lift >= lift(hi) >= 0
    high_radius = square_radius(hi)
    # Radius squared + lift squared is convex on this affine-height piece.
    g_squared = PROJECTION*max(square_radius(p)+lift(p)**2 for p in (lo,hi))
    pending = [(Q(0), Q(1,2))]
    boxes = 0
    while pending:
        left, right = pending.pop()
        if certify_box(left, right, high_radius, g_squared, max_lift):
            boxes += 1
            continue
        if right-left < Q(1,10**8):
            raise ValueError(f"undecided box at {lo}, {hi}, {left}, {right}")
        mid = (left+right)/2
        pending.extend([(left,mid), (mid,right)])
    return boxes


def verify():
    assert 1-(1+Q(1,10**9))**2/2 > M
    # Latitude ranges cover [sqrt(M),1]. The kernel p*r+s(p)*s(r)
    # is bilinear on each rectangular product of affine-height pieces.
    lower = Q(707,1000)
    assert lower**2 < M
    for a in (lower,PEAK,Q(1)):
        for b in (lower,PEAK,Q(1)):
            assert a*b+lift(a)*lift(b) >= 1
    boxes = 0
    for left, right, count in [(lower,PEAK,824), (PEAK,Q(1),348)]:
        step = (right-left)/count
        for i in range(count):
            boxes += certify_latitude(left+i*step, left+(i+1)*step)
    block_fourth = 4*PROJECTION*(1-PROJECTION)
    assert Q(3,4)**2 < block_fourth
    rate_fourth = TARGET**2/block_fourth
    assert Q(1203997240,10**9)**4 < rate_fourth < Q(1203997241,10**9)**4
    assert rate_fourth < Q(301,250)**4
    print(f"{boxes} exact latitude/coordinate boxes cover all cases")
    print("rate fourth power:", rate_fourth)
    print("1.203997240 < rate < 1.203997241 < 1.204")

    # The explicit finite-n Borsuk printouts of the campaign version were
    # removed for this record: the paper proves only an asymptotic statement
    # with unspecified constants c and n0, and those printouts were not verified.


if __name__ == '__main__':
    verify()
