"""Exact checks for the CCE calibration, approximate clearing and rank ceilings."""
import sys
from fractions import Fraction as F
from itertools import product
from math import isqrt

if not __debug__:
    sys.exit("Refusing -O: assertions are required.")


def payoff(a):
    if len(set(a)) == 1:
        return (1, 1, 1)
    for i, x in enumerate(a):
        if a[(i + 1) % 3] == a[(i + 2) % 3] == (x + 1) % 6:
            return tuple(2 if j == i else -1 for j in range(3))
    return (0, 0, 0)


def dev(a, j, x):
    return payoff(a[:j] + (x,) + a[j + 1:])[j]


def check_cce():
    # Dual certificate, one inequality for each of the 6^3 profiles.
    for a in product(range(6), repeat=3):
        welfare = sum(payoff(a))
        assert welfare == 3 * (len(set(a)) == 1)
        assert sum(dev(a, j, 5) for j in range(3)) - welfare >= 6 * (a == (0, 0, 0)) - 3
    # Primal witness uses two equiprobable consensus profiles.
    for j in range(3):
        gains = [F(sum(dev((c,) * 3, j, x) - payoff((c,) * 3)[j] for c in (0, 3)), 2)
                 for x in range(6)]
        assert max(gains) == 0
    # At the zero-welfare equilibrium deviations can be strictly harmful.
    outcomes = {dev((0, 1, 2), j, x) for j in range(3) for x in range(6)}
    assert outcomes == {0, -1}


def check_clearing():
    for q in (2, 3, 4, 6):
        for k in (3, 4):
            for cut in range(1, k):
                # By permutation symmetry the first cut traders suffice.
                labels = lambda r: [sum(x) % q for x in product(range(q), repeat=r)]
                left, right = labels(cut), labels(k - cut)
                rows = {tuple(int((a + b) % q == 0) for b in right) for a in left}
                assert len(rows) == q and all(sum(r) == q ** (k - cut - 1) for r in rows)
                assert all(sum(col) == 1 for col in zip(*rows))  # disjoint supports
                # A constant acceptance rule gives rank one and cosine^2 = 1/q.
                p = F(1, 2)
                yes = sum(sum(int((a + b) % q == 0) for b in right) for a in left)
                cosine2 = (p * yes) ** 2 / (yes * p ** 2 * q ** k)
                assert cosine2 == F(1, q)
                assert p ** 2 / (p + (q - 1) * p) == p / q < cosine2
    p, delta = F(7, 8), F(1, 64)
    assert 16 * p ** 2 / (p + 15 * delta) == F(784, 71)


def check_ceilings():
    # 504*log_{100M}(M sqrt(63)/(sqrt(63)+1)), with exact integer bounds.
    scale = 10 ** 12
    lo = isqrt(63 * scale * scale)
    for m, r in ((128, 253), (65536, 353)):
        assert (100 * m) ** (r - 1) * (scale + lo) ** 504 < (m * lo) ** 504
        assert (m * (lo + 1)) ** 504 < (100 * m) ** r * (scale + lo + 1) ** 504

    # The strict operator norm bound gives squared error < 8, hence s=505.
    # Use lower and upper rational enclosures of sqrt(8/505).
    a = isqrt((8*scale*scale)//505)
    assert 505*a*a <= 8*scale**2 < 505*(a+1)**2
    for m,r in ((128,253), (65536,354)):
        assert (100*m)**(r-1)*(scale+a+1)**505 < (m*scale)**505
        assert (m*scale)**505 < (100*m)**r*(scale+a)**505

def log_interval(x):
    # ln(x) = 2 atanh((x-1)/(x+1)), after binary scaling.
    def small(y):
        assert 1 <= y <= 2
        t = (y-1)/(y+1)
        lo = 2*sum(t**(2*n+1)/(2*n+1) for n in range(28))
        return lo, lo + 2*t**57/(57*(1-t*t))
    x = F(x)
    e = 0
    while x > 2:
        x /= 2
        e += 1
    base = small(F(2))
    return tuple(a+e*b for a, b in zip(small(x), base))


def check_nilsson():
    # Nilsson v2, Theorem 2. Identity target, 512 singleton rectangles,
    # squared radius 8, denominator 100 after the second difference.
    for m, z, answer in [(128, F(219, 200), 257), (65536, F(1043, 1000), 356)]:
        c = 1/(2*z*(z-1))
        u, v = log_interval(m/z)
        assert 1 < z <= 2 and 2*(z-1)*v < 2-z
        a, b = (x+c*(z-1)**2 for x in (u, v))
        l, h = log_interval(100*m)
        assert (answer-1)*h < 512*a-8*c <= 512*b-8*c < answer*l


def check_panel():
    # 12 distinct point types on four single periods. A word has weight
    # 1000/12. Check the exact nonzero flattening pattern, and compare
    # the bound at s=12 with the two adjacent integers by taking powers.
    words = [(*divmod(h, 4), *divmod((5*h+1) % 16, 4)) for h in range(12)]
    assert len({w[:2] for w in words}) == len({w[2:] for w in words}) == 12
    for m, b in ((65537, 6), (2**31-1, 8)):
        assert F(250, 3) + F(1, 2) > 83 and F(250, 3) + F(2, 3) <= 84
        assert (100*m)**(b-1)*84**12 < m**12 < (100*m)**b*83**12
    # Former paired-period distribution fails. On the 14|23 split a
    # 15-minor of 6750*Y has nonzero determinant modulo 7. The integer
    # entries of each pair vector are 735 at the peak and 1 elsewhere.
    a = [[sum((735 if 4*i+j == h else 1)*(735 if 4*k+l == (5*h+1) % 16 else 1)
              for h in range(12)) % 7 for j, k in product(range(4), repeat=2)]
         for i, l in product(range(4), repeat=2)]
    del a[13]
    a = [row[:-1] for row in a]
    det = 1
    for p in range(15):
        r = next(r for r in range(p, 15) if a[r][p])
        if r != p:
            a[p], a[r] = a[r], a[p]
            det *= -1
        det *= a[p][p]
        for r in range(p+1, 15):
            fac = a[r][p]*pow(a[p][p], -1, 7)
            a[r] = [(x-fac*y) % 7 for x, y in zip(a[r], a[p])]
    assert det % 7 == 2


def check_cut_comparison():
    # q=2 and a single extra acceptance. The cut across the gap of
    # length 3 has rank 2. The global estimate 4 log2(8/5) is below 3.
    words = set(product(range(2), repeat=3))
    accepted = {w for w in words if sum(w) % 2 == 0} | {(0, 0, 1)}
    rows = [tuple(int((i, j, k) in accepted) for i, j in product(range(2), repeat=2))
            for k in range(2)]
    assert all(any(r) for r in rows) and rows[0] != rows[1]
    assert len(accepted) == 5 and F(8, 5)**4 < 2**3

if __name__ == "__main__":
    check_cce()
    check_clearing()
    check_ceilings()
    check_nilsson()
    check_panel()
    check_cut_comparison()
    print("REPAIR CHECKS: 216 profile inequalities, two-point optimum, clearing cuts, old and new panel, option and Nilsson ceilings")
