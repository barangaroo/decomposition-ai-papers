"""2cos(2 pi k/9) in the basis 1, t, t^2 with t^3 = 3t - 1, and an isolating interval for t."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
# 2*cos(2*pi*k/9) as triples of coefficients in 1, t, t^2.
# Here t^3=3*t-1 and t is the largest real root.
BASIS = ((2, 0, 0), (0, 1, 0), (-2, 0, 1), (-1, 0, 0), (2, -1, -1))


def root_interval():
    # On [3/2, 8/5], x^3-3x+1 increases and has opposite endpoint signs.
    scale = 1 << 80
    lo, hi = 3 * scale // 2, 8 * scale // 5
    def poly(n):
        return n**3 - 3*n*scale**2 + scale**3
    assert poly(lo) < 0 < poly(hi)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if poly(mid) <= 0:
            lo = mid
        else:
            hi = mid
    return lo, hi, scale
