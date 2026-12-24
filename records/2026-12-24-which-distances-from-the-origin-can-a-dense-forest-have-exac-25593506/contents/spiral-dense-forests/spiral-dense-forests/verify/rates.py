#!/usr/bin/env python3
"""Companion checks for Section 4 (rates) of "Which distances from the origin can a
dense forest have?", Version 2.

The rate theorems are proved on paper. This script checks, in exact rational
arithmetic, the finite statements and identities the proofs use:

  [1] exponent identities: at g = b_k the quantity r^(k/2) g^(d-k/2) equals log r
      (powers of r and of log r), R^(d-1) b_*^(d+1) = (log R)^2, and the critical
      exponents of Table 2, for d = 2..DMAX;
  [2] Corollary (power costs): the sign of the exponent e = k/2 - gamma(d-k/2) - gamma u
      is <= 0 exactly when u >= k/(2 gamma) - d + k/2, on a rational grid;
  [3] empty-shell box (Section 4.2): the box lies in the open shell s < |x| < s + t/2,
      for random rational parameters, using a rational upper bound for c = 1/(4 sqrt d);
  [4] box geometry lemma: (a) radii on the interior test P(Q) lie in [R/8, 4 sqrt(d) R],
      (b) Delta <= 4 d U and U >= L^2/R, (c) w <= 2 Delta and L^2 <= 24 sqrt(d) R Delta,
      and the derivative bounds used in the mass lemma, on random boxes with rational
      centres, sides and rational orthogonal frames (Cayley transform), d = 2..4;
  [5] elementary constants: (1+e)log(1+e) - e >= e^2/3 and e + (1-e)log(1-e) >= e^2/2
      at rational points of (0,1) (via rational bounds on the logarithm), the bound
      1 + log(1/(4 eps)) >= log(2/eps)/3 for eps <= 1/4, and the side-length
      inequalities 2 T_k <= 4 (A k 2^k)^(1/(d-1)) <= H_k of the coarse construction.

It does not check the proofs. Every summary line is printed only after the
asserts of its block pass.
"""
import random
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

DMAX = 12
EMPTY_TRIALS = 2000
BOX_TRIALS = 1500
SEED = 20261224


# ---------------------------------------------------------------- helpers

def isqrt_frac_upper(x, den=10**6):
    """A rational q with q >= sqrt(x), for rational x >= 0 (q has denominator den)."""
    n = x * den * den
    k = int(n.numerator // n.denominator)
    r = int(k ** 0.5)
    while r * r > k:
        r -= 1
    while (r + 1) * (r + 1) <= k:
        r += 1
    q = F(r + 1, den)
    assert q * q >= x
    return q


def isqrt_frac_lower(x, den=10**6):
    """A rational q with 0 <= q <= sqrt(x)."""
    n = x * den * den
    k = int(n.numerator // n.denominator)
    r = int(k ** 0.5)
    while r * r > k:
        r -= 1
    while (r + 1) * (r + 1) <= k:
        r += 1
    q = F(r, den)
    assert q * q <= x
    return q


def sqrt_diff_at_least(big, small, x):
    """Exact test of sqrt(big) - sqrt(small) >= x for rationals big >= small >= 0, x >= 0."""
    # sqrt(big) >= x + sqrt(small)  <=>  big - small - x^2 >= 2 x sqrt(small)
    lhs = big - small - x * x
    if lhs < 0:
        return False
    return lhs * lhs >= 4 * x * x * small


def sqrt_diff_at_most(big, small, x):
    """Exact test of sqrt(big) - sqrt(small) <= x for rationals big >= small >= 0, x >= 0."""
    # sqrt(big) <= x + sqrt(small) <=> big <= x^2 + small + 2 x sqrt(small)
    lhs = big - small - x * x
    if lhs <= 0:
        return True
    return lhs * lhs <= 4 * x * x * small


def matmul(a, b):
    n, m, p = len(a), len(b), len(b[0])
    return [[sum(a[i][k] * b[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def inverse(a):
    n = len(a)
    m = [row[:] + [F(int(i == j)) for j in range(n)] for i, row in enumerate(a)]
    for c in range(n):
        piv = next(r for r in range(c, n) if m[r][c] != 0)
        m[c], m[piv] = m[piv], m[c]
        pv = m[c][c]
        m[c] = [v / pv for v in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [vr - f * vc for vr, vc in zip(m[r], m[c])]
    return [row[n:] for row in m]


def cayley(d, rng):
    """A rational orthogonal matrix (I - S)(I + S)^(-1) for random rational skew S."""
    s = [[F(0)] * d for _ in range(d)]
    for i in range(d):
        for j in range(i + 1, d):
            v = F(rng.randint(-9, 9), rng.randint(1, 7))
            s[i][j], s[j][i] = v, -v
    eye = [[F(int(i == j)) for j in range(d)] for i in range(d)]
    a = [[eye[i][j] - s[i][j] for j in range(d)] for i in range(d)]
    b = [[eye[i][j] + s[i][j] for j in range(d)] for i in range(d)]
    q = matmul(a, inverse(b))
    qt = [list(r) for r in zip(*q)]
    assert matmul(qt, q) == eye
    return q  # columns are the frame vectors u_i


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def norm2(x):
    return dot(x, x)


# ---------------------------------------------------------------- [1] exponents

def exponent_rows(dmax=DMAX, b_exp=None):
    """Return the Table 2 rows; assert the identities. b_exp(d,k) gives (power of r, power of log r) of b_k."""
    if b_exp is None:
        def b_exp(d, k):
            return F(-k, 2 * d - k), F(2, 2 * d - k)
    rows = []
    checks = 0
    for d in range(2, dmax + 1):
        for k in range(1, d):
            pr, pl = b_exp(d, k)
            # r^(k/2) * b^(d - k/2): power of r and power of log r
            assert F(k, 2) + (d - F(k, 2)) * pr == 0
            assert (d - F(k, 2)) * pl == 1
            checks += 2
        # b_* = b_{d-1}:  R^(d-1) b_*^(d+1) = (log R)^2
        pr, pl = b_exp(d, d - 1)
        assert (d - 1) + (d + 1) * pr == 0 and (d + 1) * pl == 2
        assert pr == F(-(d - 1), d + 1) and pl == F(2, d + 1)
        checks += 2
        rows.append((d, b_exp(d, 1), b_exp(d, d - 1)))
    return rows, checks


def fmt(q):
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


# ---------------------------------------------------------------- [2] power costs

def power_cost_check(threshold=None):
    if threshold is None:
        def threshold(d, k, g):
            return F(k) / (2 * g) - d + F(k, 2)
    n = 0
    for d in range(2, 7):
        for k in range(1, d):
            for gn in range(1, 4 * (d - 1) + 1):
                g = F(gn, 4)
                for un in range(0, 41):
                    u = F(un, 8)
                    e = F(k, 2) - g * (d - F(k, 2)) - g * u
                    assert (e <= 0) == (u >= threshold(d, k, g)), (d, k, g, u)
                    n += 1
    return n


# ---------------------------------------------------------------- [3] empty box

def c_upper(d):
    """Rational c' >= 1/(4 sqrt d)."""
    return 1 / (4 * isqrt_frac_lower(F(d)))


def empty_box_ok(d, k, R, t, s, c):
    """Exact: the box [s+t/8, s+t/8+ct] x [-c sqrt(Rt)/2, ..]^k x [-ct/2, ..]^(d-k-1)
    lies in the open shell s < |x| < s + t/2. Squared radii are compared exactly."""
    lo = s + t / 8
    hi = lo + c * t
    trans = k * c * c * R * t / 4 + (d - k - 1) * c * c * t * t / 4  # max squared transverse norm
    rmax2 = hi * hi + trans
    return lo > s and rmax2 < (s + t / 2) ** 2


def empty_box_trials(n=EMPTY_TRIALS, cfun=c_upper, seed=SEED):
    rng = random.Random(seed)
    ok = 0
    for _ in range(n):
        d = rng.randint(2, 8)
        k = rng.randint(1, d - 1)
        R = F(2) ** rng.randint(0, 30)
        t = min(F(1), R) * F(rng.randint(1, 10**6), 10**6)
        # s is a bin midpoint in [R, 2R) with s + t < 2R
        s = R + t / 2 + (R - 2 * t) * F(rng.randint(0, 10**6), 10**6) if R > 2 * t else R + t / 2
        if not s + t < 2 * R:
            continue
        c = cfun(d)
        if not empty_box_ok(d, k, R, t, s, c):
            return ok, (d, k, R, t, s)
        ok += 1
    return ok, None


# ---------------------------------------------------------------- [4] box geometry

def power_of_two_floor(x2):
    """Power of two R with R <= x < 2R, given x^2 rational with x >= 1."""
    R = F(1)
    while (2 * R) ** 2 <= x2:
        R *= 2
    return R


def box_data(d, rng):
    q = cayley(d, rng)
    u = [[q[i][j] for i in range(d)] for j in range(d)]  # frame vectors
    scale = F(2) ** rng.randint(0, 14)
    z = [scale * F(rng.randint(-1000, 1000), 1000) for _ in range(d)]
    lmode = rng.random()
    l = []
    for i in range(d):
        if lmode < 0.3:
            l.append(scale * F(rng.randint(1, 1000), 500))
        elif lmode < 0.6:
            l.append(F(rng.randint(1, 1000), 10**5))
        else:
            l.append(F(rng.randint(1, 1000), 10 ** rng.randint(1, 5)) * scale ** rng.randint(0, 1))
    return u, z, l


def frame_extremes(zeta, l):
    """Exact min and max of sum_i xi_i^2 over xi_i in [zeta_i - l_i/2, zeta_i + l_i/2]."""
    mx = sum((abs(a) + b / 2) ** 2 for a, b in zip(zeta, l))
    mn = sum(max(F(0), abs(a) - b / 2) ** 2 for a, b in zip(zeta, l))
    return mn, mx


def geometry_check(u, z, l, c_delta=None, c_w=F(2)):
    """Assert-free evaluation of Lemma 4.x (a)-(c); returns a dict of booleans."""
    d = len(z)
    if c_delta is None:
        c_delta = 4 * d
    zeta = [dot(z, ui) for ui in u]
    L, w = max(l), min(l)
    x2 = max(norm2(z), L * L)
    if x2 < 1:
        return None
    R = power_of_two_floor(x2)
    mn, mx = frame_extremes(zeta, l)
    U = max((abs(a) + b) * b / R for a, b in zip(zeta, l))
    res = {}
    # (b) Delta <= 4dU, via a sufficient exact test, and U >= L^2/R; r_max >= R/2
    res["rmax"] = mx * 4 >= R * R
    res["delta"] = sqrt_diff_at_most(mx, mn, c_delta * U)
    res["U"] = U >= L * L / R
    # (c) w <= 2 Delta ; L^2 <= 24 sqrt(d) R Delta (use rational s_d <= sqrt d: stronger)
    res["w"] = sqrt_diff_at_least(mx, mn, w / c_w)
    sd = isqrt_frac_lower(F(d))
    res["L"] = sqrt_diff_at_least(mx, mn, L * L / (24 * sd * R))
    # (a) radii on P(Q): coordinates |zeta_i| + x_i with x_i in [l_i/8, l_i/4]
    pmin = sum(max(abs(a) + b / 8, F(0)) ** 2 for a, b in zip(zeta, l))
    pmax = sum((abs(a) + b / 4) ** 2 for a, b in zip(zeta, l))
    res["Pmin"] = pmin * 64 >= R * R
    res["Pmax"] = pmax <= 16 * d * R * R
    # mass lemma: rho' = (|zeta_i| + x_i)/|x| in [beta/(32 sqrt d), 8 beta] at sample points of P(Q)
    i = max(range(d), key=lambda j: (abs(zeta[j]) + l[j]) * l[j])
    beta = (abs(zeta[i]) + l[i]) / R
    okd = True
    for corner in product((F(1, 8), F(3, 16), F(1, 4)), repeat=d):
        coords = [abs(a) + cf * b for a, cf, b in zip(zeta, corner, l)]
        r2 = sum(cc * cc for cc in coords)
        num2 = coords[i] ** 2
        okd &= num2 * 32 * 32 * d >= beta * beta * r2 and num2 <= 64 * beta * beta * r2
    res["deriv"] = okd
    return res


def geometry_trials(n=BOX_TRIALS, seed=SEED + 1, **kw):
    rng = random.Random(seed)
    done = 0
    fails = {}
    for _ in range(n):
        d = rng.randint(2, 4)
        u, z, l = box_data(d, rng)
        res = geometry_check(u, z, l, **kw)
        if res is None:
            continue
        done += 1
        for key, v in res.items():
            if not v:
                fails[key] = fails.get(key, 0) + 1
    return done, fails


# ---------------------------------------------------------------- [5] constants

def log1p_lower(e, terms=40):
    """Rational lower bound for log(1+e), 0 < e <= 1 (alternating series, even number of terms)."""
    assert terms % 2 == 0
    return sum(F((-1) ** (n + 1), n) * e ** n for n in range(1, terms + 1))


def log1m_lower(e, terms=60):
    """Rational lower bound for log(1-e) = -sum e^n/n, 0 < e < 1, with tail bound."""
    s = sum(e ** n / n for n in range(1, terms + 1))
    tail = e ** (terms + 1) / ((terms + 1) * (1 - e))
    return -(s + tail)


LOG2_UPPER = F(6932, 10000)  # log 2 = 0.69314...
LOG2_LOWER = F(6931, 10000)


def constants_check(c_up=F(1, 3), c_low=F(1, 2)):
    pts = [F(j, 64) for j in range(1, 64)]
    n = 0
    for e in pts:
        assert (1 + e) * log1p_lower(e) - e >= c_up * e * e, ("upper", e)
        assert e + (1 - e) * log1m_lower(e) >= c_low * e * e, ("lower", e)
        n += 2
    # log 2 bounds are consistent: series lower bound for log 2 and 2*log2 via log(4/3)+log(3/2)
    assert log1p_lower(F(1), 4000) <= LOG2_UPPER and LOG2_LOWER <= log1p_lower(F(1), 4000) + F(1, 4001)
    # 1 + log(1/(4 eps)) - log(2/eps)/3 = 1 - 2 log2 - log2/3 + (2/3) log(1/eps) >= 1 - log 2 > 0 for eps <= 1/4
    assert 1 - 2 * LOG2_UPPER - LOG2_UPPER / 3 + F(2, 3) * 2 * LOG2_LOWER > 0
    assert 1 - LOG2_UPPER > 0
    n += 2
    # side lengths of the coarse construction: 2 T_k <= 4 (A k 2^k)^(1/(d-1)) <= H_k
    for d in range(2, 7):
        for A in (1, 7, 100, 10**4):
            for k in range(1, 41):
                x = A * k * 2 ** k
                # integer m = ceil(x^(1/(d-1)))
                m = int(round(x ** (1.0 / (d - 1))))
                while m ** (d - 1) < x:
                    m += 1
                while m > 1 and (m - 1) ** (d - 1) >= x:
                    m -= 1
                Tk = m
                H = 100 * A * k * 2 ** ((d - 1) * k)
                # 2 T_k <= 4 x^(1/(d-1))  <=>  (T_k/2)^(d-1) <= x ; and 4 x^(1/(d-1)) <= H <=> 4^(d-1) x <= H^(d-1)
                assert F(Tk, 2) ** (d - 1) <= x
                assert 4 ** (d - 1) * x <= H ** (d - 1)
                n += 2
    return n


# ---------------------------------------------------------------- main

def main():
    rows, n1 = exponent_rows()
    print(f"[1] exponent identities hold for d=2..{DMAX} ({n1} exact checks); Table 2 rows:")
    for d, (r1, l1), (r2, l2) in rows[:5]:
        print(f"    d={d}: rods r^{fmt(r1)} (log r)^{fmt(l1)}; all boxes r^{fmt(r2)} (log r)^{fmt(l2)}")
    n2 = power_cost_check()
    print(f"[2] power-cost criterion: exponent sign agrees with the threshold at {n2} rational points")
    ok, bad = empty_box_trials()
    assert bad is None, bad
    print(f"[3] empty-shell box lies in the vacant shell: {ok} random rational parameter sets (exact)")
    done, fails = geometry_trials()
    assert not fails, fails
    print(f"[4] box geometry lemma (a)-(c) and derivative bounds: {done} random rational boxes, d=2..4 (exact)")
    n5 = constants_check()
    print(f"[5] elementary constants: {n5} exact checks")
    print("ALL RATE CHECKS SUCCEEDED")


if __name__ == "__main__":
    main()
