"""Exact checks for the algebraic family bound alpha(C_p^(d+1)) <= (p^d - p)/2, p = 2^d + 1.

Part A evaluates, in exact rational arithmetic, the comparison numbers quoted in the paper:
the new bound, the bound stated by Baumert et al. (1971), the recursion bound, the product
lower bound and the integer part of the Lovasz bound theta(C_p)^m (rigorous interval for pi
and cos). Part B is a finite check of the incompatibility step of the proof for d = 3 and
d = 4: no three axis templates satisfy the three pairwise projection identities.
It does not check the classification theorem of Bohman, Holzman and Natarajan that the proof
uses; Part B enumerates the linear templates that this theorem describes.
Standard library only. Exits non-zero on any failed assertion.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from fractions import Fraction as F
from itertools import permutations, product
import sys, time


def arctan_inv(n, terms):
    """Interval for arctan(1/n) from the alternating Taylor series."""
    s = F(0)
    for k in range(terms):
        s += F((-1) ** k, (2 * k + 1) * n ** (2 * k + 1))
    nxt = F(1, (2 * terms + 1) * n ** (2 * terms + 1))
    return (s, s + nxt) if terms % 2 == 0 else (s - nxt, s)


def pi_interval(terms=40):
    a = arctan_inv(5, terms)
    b = arctan_inv(239, terms)
    return 16 * a[0] - 4 * b[1], 16 * a[1] - 4 * b[0]   # Machin's formula


PI = pi_interval()
assert PI[0] < PI[1] and PI[1] - PI[0] < F(1, 10 ** 50)


def cos_interval(lo, hi, terms=30):
    """Interval containing cos(x) for all x in [lo, hi], 0 <= lo <= hi <= 1."""
    assert 0 <= lo <= hi <= 1
    def partial(x, n):
        return sum(F((-1) ** k) * x ** (2 * k) / fact(2 * k) for k in range(n))
    # Alternating series with decreasing terms for x <= 1: even number of terms is a lower
    # bound, odd number an upper bound. cos is decreasing on [0, 1].
    return partial(hi, 2 * terms), partial(lo, 2 * terms + 1)


def fact(n):
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


def theta_floor(p, m):
    """floor(theta(C_p)^m) with theta = p cos(pi/p) / (1 + cos(pi/p)); asserts it is determined."""
    lo_c, hi_c = cos_interval(PI[0] / p, PI[1] / p)
    t_lo = p * lo_c / (1 + lo_c)          # theta is increasing in cos
    t_hi = p * hi_c / (1 + hi_c)
    a, b = t_lo ** m, t_hi ** m
    assert a.numerator // a.denominator == b.numerator // b.denominator, (p, m)
    return a.numerator // a.denominator


def part_a():
    rows = []
    for d in range(3, 9):
        p = 2 ** d + 1
        new = (p ** d - p) // 2
        assert (p ** d - p) % 2 == 0
        recursion = (p * p ** (d - 1)) // 2              # floor(p/2 * alpha(C_p^d)), alpha = p^(d-1)
        n = d + 1                                          # Baumert et al.: [p^(n-1)(p-1)/2^n] - 1
        assert (p - 2 ** (n - 1) - 1) % 2 ** n == 0       # p = 2^(n-1) + 1 mod 2^n
        baumert = (p ** (n - 1) * (p - 1)) // 2 ** n - 1
        assert baumert == (p ** d - 3) // 2 and recursion == (p ** d - 1) // 2
        lower = p ** (d - 1) * 2 ** (d - 1)                # alpha(C_p^d) * alpha(C_p)
        lov = theta_floor(p, d + 1)
        assert new == baumert - (2 ** (d - 1) - 1)
        assert new < lov and new < baumert and lower <= new
        if d >= 4:
            assert lov > recursion                          # Lovasz is weaker than the recursion
        rows.append((d, p, lower, new, baumert, lov))
    assert theta_floor(9, 4) == 361 and theta_floor(9, 5) == 1575 and theta_floor(9, 6) == 6870
    assert theta_floor(9, 3) == 82
    for r in rows:
        print("d=%d p=%d lower=%d new=%d Baumert=%d floor(theta^(d+1))=%d" % r)
    print("C_9: floor(theta^4), floor(theta^5), floor(theta^6) =", 361, 1575, 6870)
    return rows


def templates(d):
    """All maximum independent sets {c.x = r} of C_p^d, p = 2^d + 1, with unsigned
    coefficient set {1, 2, ..., 2^(d-1)}, as frozensets of points of Z_p^d."""
    p = 2 ** d + 1
    seen = {}
    pows = [2 ** i for i in range(d)]
    for perm in permutations(pows):
        for signs in product((1, -1), repeat=d):
            c = [(s * v) % p for s, v in zip(signs, perm)]
            inv = pow(c[0], -1, p)
            norm = tuple((v * inv) % p for v in c)
            for r in range(p):
                key = (norm, (r * inv) % p)
                if key not in seen:
                    seen[key] = c, r
    out = []
    steps = [v for v in product((-1, 0, 1), repeat=d) if any(v)]
    for (norm, r0), (c, r) in seen.items():
        assert all(sum(a * b for a, b in zip(norm, v)) % p for v in steps)   # independent
        out.append(norm + (r0,))
    return p, out


def coset_points(p, coeff, r, d):
    pts = []
    for y in product(range(p), repeat=d - 1):
        partial = sum(a * b for a, b in zip(coeff[1:], y)) % p
        x0 = ((r - partial) * pow(coeff[0], -1, p)) % p
        pts.append((x0,) + y)
    return pts


def part_b(d):
    """Axes 0,1,2 of Z_p^(d+1). Template on axis u lives on the other d coordinates."""
    p, temps = templates(d)
    n = d + 1
    pts = {}
    for t in temps:
        pts[t] = coset_points(p, t[:-1], t[-1], d)
        assert len(set(pts[t])) == p ** (d - 1)
    axes = range(3)
    def others(u):
        return [i for i in range(n) if i != u]
    def key(t, u, v):
        """Projection of {x in T_u : x_v in {0,1}} onto coordinates other than u, v."""
        o = others(u)
        j = o.index(v)
        return frozenset(q[:j] + q[j + 1:] for q in pts[t] if q[j] in (0, 1))
    keys = {}
    for u in axes:
        for v in axes:
            if u != v:
                keys[u, v] = {t: key(t, u, v) for t in temps}
    def compatible(u, v):
        index = {}
        for t in temps:
            index.setdefault(keys[u, v][t], []).append(t)
        return {t: index.get(keys[v, u][t], []) for t in temps}   # t on axis v -> list on axis u
    c01 = compatible(0, 1)
    c02 = compatible(0, 2)
    c12 = compatible(1, 2)
    pairs01 = sum(len(x) for x in c01.values())
    assert pairs01 > 0          # the pairwise identities alone are satisfiable (non-vacuous)
    triples = 0
    for t2 in temps:                     # template on axis 2
        for t0 in c02[t2]:               # compatible on axis pair (0,2)
            for t1 in c12[t2]:           # compatible on axis pair (1,2)
                if t0 in c01[t1]:
                    triples += 1
    assert triples == 0
    print("d=%d p=%d: %d templates, %d compatible pairs on two axes, %d compatible triples"
          % (d, p, len(temps), pairs01, triples))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O: assertions are the checks")
    t = time.time()
    part_a()
    part_b(3)
    part_b(4)
    print("all assertions hold; %.1f s" % (time.time() - t))
