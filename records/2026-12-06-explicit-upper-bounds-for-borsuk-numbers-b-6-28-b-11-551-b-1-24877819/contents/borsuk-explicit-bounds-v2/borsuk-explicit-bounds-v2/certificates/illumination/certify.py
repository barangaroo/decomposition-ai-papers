"""Exact illumination budgets for b(n), 14 <= n <= 24 (version 2 of the record).

Every lattice covering density used here is either listed (without an
inequality sign) in Table 2 of Dutour Sikiric, Schuermann, Vallentin
(arXiv:math/0601084v4), rounded up; or (n = 22, 23) proved in the paper and checked
exactly by density_checks(); or (n = 16 only) the density of the lattice
L_{16,7}(1/2), whose covering radius is certified in ../lattice16/ (checked by
verify/verify.py).

Two modes, standard library only, exact rational arithmetic with outward rounding:
  default        positive-series cap bounds (pi in (333/106, 355/113)),
                 Riemann upper sum for the lens integral, forward recurrence;
  --independent  trigonometric cap integration (Machin pi), slicing
                 integration of the lens, backward capacity recurrence.
Each mode computes its own lens bound and its own budget and asserts that the
budget is at most the value stated in the paper. Any failed assertion exits
non-zero.

Optional: --a16  also evaluates n = 16 with the published density of A_16^*
(prints a remark line; the stated value 7825 does not use it).
"""
import sys
from fractions import Fraction as Q
from math import comb, isqrt

if not __debug__:
    raise SystemExit("run without -O: the checks use assert statements")

# n, patch diameter e = 1e5*eps, truncation 1e5*z, density ceiling Theta,
# frame ('s' regular simplex with n+1 vectors, 'o' cross-polytope), stated bound.
# Theta source: DSV Table 2 rounded up (n = 14, 15, 18 at the 4th decimal; n = 17, 19, 20, 21, 24
# as in version 1 of the record); n = 16: L_{16,7}(1/2) (../lattice16/); n = 22, 23: ceilings
# proved in the paper and checked by density_checks() (CEIL22, CEIL23 below).
ROWS = [
    (14, 2889, 28514, "8.8253", "s", 4067),     # L_14^c   8.825210
    (15, 2601, 28649, "11.005", "s", 5671),     # L_15^c  11.004951
    (16, 2430, 28852, "12.780025", "s", 7825),  # L_16,7(1/2) 12.78002424..., ../lattice16/
    (17, 2260, 29026, "12.36", "o", 10650),   # A_17^9  12.357468
    (18, 2099, 29180, "21.841", "o", 14513),    # A_18^*  21.840949
    (19, 1935, 29307, "21.23", "o", 19528),   # A_19^10 21.229200
    (20, 1830, 29465, "20.37", "o", 26146),   # A_20^7  20.366828
    (21, 1726, 29605, "27.78", "o", 35020),   # A_21^11 27.773140
    (22, 1610, 29718, "44.395", "o", 46789),   # A_22^*: projection of Z^23, density_checks()
    (23, 1540, 29855, "22.074", "o", 61475),   # projection of the Leech lattice, density_checks()
    (24, 1489, 29994, "7.91", "o", 80285),    # Lambda_24   7.903536
]
CEIL22, CEIL23 = "44.395", "22.074"  # must equal the ROWS entries (asserted in run)
A16_STAR = "15.311"  # DSV Table 2: 15.310927

SCALE = 10**18
NORM = 10**25


def root_lo(x):
    return Q(isqrt(x.numerator*SCALE**2//x.denominator), SCALE)


def root_hi(x):
    return root_lo(x)+Q(1, SCALE)


# ---------------- mode A: positive binomial series for the cap
def cap_series(n, x):
    """Outward interval for the normalized cap in S^{n-1} with squared sine x."""
    if x <= 0:
        return Q(0), Q(0)
    assert x < 1
    lo = hi = x**((n-1)//2)
    if n % 2 == 0:
        sc = 10**24
        r = isqrt(x.numerator*sc**2//x.denominator)
        lo *= Q(r, sc)/Q(355, 113)
        hi *= Q(r+1, sc)/Q(333, 106)
    else:
        lo /= 2
        hi /= 2
    for j in range(3 if n % 2 else 2, n, 2):
        lo *= Q(j, j-1)
        hi *= Q(j, j-1)
    term = Q(1, n-1)
    partial = Q(0)
    for j in range(90):
        partial += term
        term *= x*Q((2*j+1)*(n-1+2*j), (2*j+2)*(n+1+2*j))
    return lo*partial, hi*(partial+term/(1-x))


# ---------------- mode B: trigonometric integration by parts, Machin pi
def _root(x):
    a = isqrt(NORM*NORM*x.numerator//x.denominator)
    return Q(a, NORM), Q(a+1, NORM)


def _atan(t):
    if t < 0:
        lo, hi = _atan(-t)
        return -hi, -lo
    assert 0 <= t < 1
    s = Q(0)
    term = t
    for j in range(36):
        s += term/(2*j+1)
        term *= -t*t
    return Q((s*NORM).__floor__(), NORM), Q(((s+term/73)*NORM).__ceil__(), NORM)


def pi_bounds():
    a, b = _atan(Q(1, 5))
    c, d = _atan(Q(1, 239))
    return 16*a-4*d, 16*b-4*c


def cap_trig(n, x, pi):
    if x <= 0:
        return Q(0), Q(0)
    assert x < 1
    s, S = _root(x)
    c, C = _root(1-x)
    alo = pi[0]/4+_atan((s-C)/(s+C))[0]
    ahi = pi[1]/4+_atan((S-c)/(S+c))[1]
    low = [alo, 1-C]
    high = [ahi, 1-c]
    whole = [[pi[0], Q(2)], [pi[1], Q(2)]]
    for k in range(2, n-1):
        j = k % 2
        low[j] = ((k-1)*low[j]-S**(k-1)*C)/k
        high[j] = ((k-1)*high[j]-s**(k-1)*c)/k
        for row in whole:
            row[j] *= Q(k-1, k)
    return low[n % 2]/whole[1][n % 2], high[n % 2]/whole[0][n % 2]


# ---------------- lens integrals (upper bounds)
def lens_upper(n, z, g, pieces=256):
    """Riemann upper sum on the tangent of the polar angle; the integrand is
    positive and decreasing, and the limits of integration round outwards."""
    start = root_lo((1-g)/(1+g))
    end = root_hi((1-z)/z)
    if end <= start:
        return Q(0)
    width = (end-start)/pieces
    total = 0
    for j in range(pieces):
        u = start+j*width
        f = 1+u*u
        pw = max(0, 1-z*f)
        tail = pw**((n-2)//2)
        if n % 2:
            tail *= root_hi(pw)
        total += (tail/f*SCALE).__ceil__()
    return width*total/SCALE/Q(333, 106)


def lens_check(n, z, g, pieces=512):
    """Independent upper bound by slicing the first cap along its axis; in each
    slice the second cap is bounded by its largest value (attained at the left
    end), combined by summation by parts with sign-aware cap bounds."""
    from functools import lru_cache
    unit = 10**14

    @lru_cache(None)
    def bounds(d, x):
        if x <= 0:
            return 0, 0
        pw = x**((d-1)//2)
        low = high = pw
        if d % 2:
            low /= 2
            high /= 2
        else:
            low *= root_lo(x)/Q(355, 113)
            high *= root_hi(x)/Q(333, 106)
        for i in range(3 if d % 2 else 2, d, 2):
            low *= Q(i, i-1)
            high *= Q(i, i-1)
        val_lo = unit//(d-1)
        val_hi = (unit+d-2)//(d-1)
        sum_lo = sum_hi = 0
        for i in range(90):
            sum_lo += val_lo
            sum_hi += val_hi
            ratio = x*Q((2*i+1)*(d-1+2*i), (2*i+2)*(d+1+2*i))
            val_lo = (val_lo*ratio).__floor__()
            val_hi = (val_hi*ratio).__ceil__()
        return low*sum_lo/unit, high*(sum_hi+val_hi/(1-x))/unit
    h = root_lo(z)
    probs = []
    for j in range(pieces):
        a = h+(1-h)*Q(j, pieces)
        x = 1-(h-g*a)**2/((1-g*g)*(1-a*a))
        up = bounds(n-1, x)[1]
        probs.append(Q((up*unit).__ceil__(), unit))
    total = bounds(n, 1-h*h)[1]*probs[0]
    for j in range(1, pieces):
        a = h+(1-h)*Q(j, pieces)
        diff = probs[j]-probs[j-1]
        count = bounds(n, 1-a*a)
        total += diff*count[int(diff > 0)]
    return total


def budget(n, e, zt, theta, kind, independent, pi):
    eps = Q(e, 100000)
    z = Q(zt, 100000)
    t2 = (1+eps)**2
    a2 = 1-Q(n-1, 2*n)*t2
    assert a2 > Q(1, 2)  # needed for the two-for-one cleanup step
    cap = (lambda x: cap_trig(n, x, pi)) if independent else (lambda x: cap_series(n, x))
    p = cap(4*a2/(4*a2+t2))[0]          # full-cap polar lower bound
    assert z <= 1-a2                      # truncation hypotheses
    assert cap(1-z)[0]+cap(a2)[0] >= 2*p
    assert cap(Q(3, 4))[0] > 2*p          # equilateral triple (60-degree caps)
    k = n+1 if kind == "s" else 2*n
    g = -Q(1, n) if kind == "s" else Q(0)
    pairs = comb(k, 2) if kind == "s" else 2*n*(n-1)
    ell = lens_check(n, z, g) if independent else lens_upper(n, z, g)
    hit = k*p-pairs*ell
    assert 0 < hit < 1
    prec = 10**12
    miss = {j: prec-(prec*j*p).__floor__() for j in (1, 2, 3)}
    miss[k] = prec-(prec*hit).__floor__()
    patches = int(Q(theta)*((1/eps+1)**n-(1/eps-1)**n))
    if independent:
        caps = [0]
        while caps[-1] < patches:
            cleanup = caps[-1]+(2 if caps[-1] >= n else 1)
            rem = max(((caps[-j]+1)*prec-1)//m for j, m in miss.items() if j <= len(caps))
            caps.append(max(cleanup, rem))
        return len(caps)-1, patches, p, ell
    rem = [patches]
    while rem[-1] > 0:
        r = rem[-1]
        cleanup = r-(2 if r >= n+2 else 1)
        nxt = min(rem[-j]*m//prec for j, m in miss.items() if j <= len(rem))
        rem.append(min(cleanup, nxt))
    return len(rem)-1, patches, p, ell


def density_checks(pi_hi):
    """Exact checks of the two density ceilings proved in the paper (Section 4.6).
    n = 22: the projection of Z^23 to the hyperplane sum(x) = 0 (the lattice A_22^*) has
    covolume 1/sqrt(23) and squared covering radius at most 22*24/(12*23) = 44/23, so
    Theta^2 <= kappa_22^2 (44/23)^22 * 23 with kappa_22 = pi^11/11!.
    n = 23: the projection of the Leech lattice along a minimal vector has covolume 1/2 and
    covering radius at most sqrt(2), so Theta^2 <= (2 kappa_23 2^(23/2))^2 with
    kappa_23 = pi^11 2^12 / 23!!.  Both use pi < pi_hi."""
    from math import factorial
    k22 = pi_hi**11/factorial(11)
    t22 = k22**2*Q(44, 23)**22*23
    assert t22 < Q(CEIL22)**2, float(t22)
    dfact = 1
    for i in range(1, 24, 2):
        dfact *= i
    t23 = 4*(pi_hi**11*2**12/Q(dfact))**2*2**23
    assert t23 < Q(CEIL23)**2, float(t23)
    return t22, t23


def run(independent=False, a16=False):
    theta = {r[0]: r[3] for r in ROWS}
    assert theta[22] == CEIL22 and theta[23] == CEIL23, "ROWS ceilings differ from density_checks"
    pi = pi_bounds()
    t22, t23 = density_checks(pi[1] if independent else Q(355, 113))
    print(f"density ceilings: Theta_22^2 <= {float(t22):.6f} < 44.395^2, Theta_23^2 <= {float(t23):.6f} < 22.074^2")
    mode = "independent" if independent else "first"
    print(f"mode={mode}")
    print("n frame Theta budget stated")
    for n, e, zt, theta, kind, stated in ROWS:
        b, patches, p, ell = budget(n, e, zt, theta, kind, independent, pi)
        assert b <= stated, (n, b, stated)
        print(n, kind, theta, b, stated, flush=True)
    if a16:
        b = budget(16, 2430, 28852, A16_STAR, "s", independent, pi)[0]
        print(f"remark: n=16 with the published A_16^* density {A16_STAR}: budget {b}")


if __name__ == "__main__":
    run("--independent" in sys.argv, "--a16" in sys.argv)
