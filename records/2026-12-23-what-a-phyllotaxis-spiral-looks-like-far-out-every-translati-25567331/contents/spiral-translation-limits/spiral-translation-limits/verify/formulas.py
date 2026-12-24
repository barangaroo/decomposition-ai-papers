"""Exact checks of the closed-form inequalities and identities cited in the paper.

Arithmetic is exact: rationals (fractions.Fraction) and elements a + b*sqrt(d) of real quadratic
fields with exact sign tests. Every summary line is printed only after its assertions pass.
This script checks the formulas the proofs cite; it does not check the proofs.
Usage: python3 formulas.py
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from fractions import Fraction as Fr
from math import isqrt
import random

DMAX = 200          # shifted-product inequalities checked for 4 <= D <= DMAX
N_DELTAS = 400      # rational values of delta^4 for the least-ceiling formula
N_GRAM = 2000       # random rational inputs for the identities of the product test


class Q:
    """a + b*sqrt(d), a, b rational, d > 0 not a square."""
    __slots__ = ("a", "b", "d")

    def __init__(self, a, b=0, d=None):
        self.a, self.b, self.d = Fr(a), Fr(b), d

    def _c(self, o):
        if isinstance(o, Q):
            assert self.d is None or o.d is None or self.d == o.d
            return o
        return Q(o, 0, self.d)

    def _d(self, o):
        return self.d if self.d is not None else o.d

    def __add__(self, o):
        o = self._c(o); return Q(self.a + o.a, self.b + o.b, self._d(o))
    __radd__ = __add__

    def __neg__(self):
        return Q(-self.a, -self.b, self.d)

    def __sub__(self, o):
        return self + (-self._c(o))

    def __rsub__(self, o):
        return self._c(o) - self

    def __mul__(self, o):
        o = self._c(o); d = self._d(o) or 0
        return Q(self.a * o.a + self.b * o.b * d, self.a * o.b + self.b * o.a, self._d(o))
    __rmul__ = __mul__

    def inv(self):
        d = self.d or 0
        n = self.a * self.a - self.b * self.b * d
        assert n != 0
        return Q(self.a / n, -self.b / n, self.d)

    def __truediv__(self, o):
        return self * self._c(o).inv()

    def __rtruediv__(self, o):
        return self._c(o) * self.inv()

    def sign(self):
        a, b, d = self.a, self.b, self.d or 0
        if b == 0 or d == 0:
            return (a > 0) - (a < 0)
        if a >= 0 and b >= 0:
            return 1
        if a <= 0 and b <= 0:
            return -1
        # opposite signs: compare a^2 and b^2 d
        s = (a * a > b * b * d) - (a * a < b * b * d)
        return s if a > 0 else -s

    def __lt__(self, o): return (self - o).sign() < 0
    def __le__(self, o): return (self - o).sign() <= 0
    def __gt__(self, o): return (self - o).sign() > 0
    def __ge__(self, o): return (self - o).sign() >= 0
    def __eq__(self, o): return (self - o).sign() == 0
    __hash__ = None


def ML(D):
    """M_D = (sqrt(D^2+4D) - D)/2 and l_D = M_D / D in Q(sqrt(D^2+4D))."""
    d = D * D + 4 * D
    M = Q(Fr(-D, 2), Fr(1, 2), d)
    return M, M / D


# ---------------------------------------------------------------- shifted products and the accessible region
def check_interval_lemma(D, ratio_bound=Fr(1)):
    """Gap and overlap inequalities of the shifted-product lemma and the accessible region, one ceiling D."""
    M, l = ML(D)
    assert M * M + D * M == D
    assert M == 1 / (1 + l) and l == 1 / (D + M)
    w = M - l
    g = 1 - w
    assert g > 0 and w > 0
    # (g/w)(2+M)/(1+M) < ratio_bound, i.e. g(2+M) < ratio_bound * w (1+M)
    assert g * (2 + M) < ratio_bound * w * (1 + M), ("gap ratio", D)
    assert g < w
    assert w > Fr(1, 2)
    # overlap of consecutive layers at k = 1 (the difference increases with k by w - 1/2 > 0)
    assert (Fr(1, 2) + M) * (Fr(1, 2) + M) - Fr(1, 4) > (1 + l) * (1 + l)
    # least layer endpoint below 3/4
    assert (Fr(1, 2) + l) * (Fr(1, 2) + l) < Fr(3, 4)
    # necessity constants: (D/2+M)^2 = (D^2+4D)/4, and the k <= D-1 layers stay below by > 1/4
    assert (Fr(D, 2) + M) * (Fr(D, 2) + M) == Fr(D * D + 4 * D, 4)
    assert (2 * D - 1 + 4 * M) / 4 > Fr(1, 4)
    return M, l


def check_monotone(Dmax):
    """M_D increases and l_D decreases (compared across fields through rational brackets)."""
    prev = None
    for D in range(3, Dmax + 1):
        lo, hi = bracket(D * D + 4 * D)
        Mlo, Mhi = (lo - D) / 2, (hi - D) / 2
        llo, lhi = Mlo / D, Mhi / D
        if prev is not None:
            pMlo, pMhi, pllo, plhi = prev
            assert pMhi < Mlo, D
            assert lhi < pllo, D
        prev = (Mlo, Mhi, llo, lhi)


def bracket(n, scale=10**40):
    """Rationals lo < sqrt(n) < hi with hi - lo = 1/scale."""
    r = isqrt(n * scale * scale)
    lo, hi = Fr(r, scale), Fr(r + 1, scale)
    assert lo * lo <= n < hi * hi
    return lo, hi


# ---------------------------------------------------------------- one-turn threshold
def least_ceiling_direct(delta4, coef=4):
    """Least D for which one turn serves all lattices with shortest length^4 >= delta4."""
    if delta4 > Fr(4, 3):
        return 1                      # empty family
    if delta4 == Fr(4, 3):
        return 2                      # triangular lattice only (small ceilings)
    if delta4 >= Fr(1, 5):
        return 3                      # threshold theorem with D = 3
    D = 4
    while not delta4 >= Fr(coef, D * D + 4 * D - 1):
        D += 1
    return D


def least_ceiling_formula(delta4):
    if delta4 > Fr(4, 3):
        return 1
    if delta4 == Fr(4, 3):
        return 2
    if delta4 >= Fr(1, 5):
        return 3
    # ceil(sqrt(5 + 4/delta4) - 2): least D with (D+2)^2 >= 5 + 4/delta4
    x = 5 + 4 / delta4
    D = isqrt(x.numerator // x.denominator) - 2
    while Fr((D + 2) ** 2) < x:
        D += 1
    while D > 0 and Fr((D + 1) ** 2) >= x:
        D -= 1
    return D


def check_threshold(n, seed=1, coef=4):
    rng = random.Random(seed)
    assert Fr(4, 3 * 3 + 4 * 3 - 1) == Fr(1, 5)     # threshold formula at D = 3
    vals = [Fr(4, 3), Fr(1, 5), Fr(4, 31), Fr(4, 44), Fr(2), Fr(1, 10**6)]
    vals += [Fr(rng.randint(1, 10**6), rng.randint(1, 10**7)) for _ in range(n - len(vals))]
    for v in vals:
        a, b = least_ceiling_direct(v, coef), least_ceiling_formula(v)
        assert a == b, (v, a, b)
        if v < Fr(1, 5):
            assert b >= 4
    return len(vals)


# ---------------------------------------------------------------- small ceilings
def check_small(c41=Fr(41, 8), num235=235, num407=407):
    # (i) D = 1: K_1 = {(sqrt5-1)/2}; the k = 1 products at h = 1/2 are 5/4 - j^2, never 3/4
    a = Q(Fr(-1, 2), Fr(1, 2), 5)
    for j in range(-4, 5):
        p = (j + Fr(1, 2) + a) * (Fr(1, 2) - j + a)
        assert p == Fr(5, 4) - j * j and not p == Fr(3, 4)
    # (ii) D = 2
    l = Q(Fr(-1, 2), Fr(1, 2), 3)
    M = Q(-1, 1, 3)
    assert M * M + 2 * M == 2 and l == M / 2
    assert (Fr(1, 2) + l) * (Fr(1, 2) + l) == Fr(3, 4)
    assert (1 + l) * (1 + l) - Fr(1, 4) > Fr(3, 4)
    assert (1 + M) * (1 + M) - Fr(9, 4) == Fr(3, 4)
    assert (Fr(1, 2) + M) * (Fr(1, 2) + M) - 1 < Fr(3, 4)
    g = lambda x: (1 + x) / (3 + 2 * x)
    assert g(l) == l
    c = 1 / (2 + 1 / (2 + l))
    assert g(M) < c                                   # cylinder order: g(K_2) lies left of c
    t = lambda x: (x - l) / (x + 1 + l)
    rho = (2 - Q(0, 1, 3)) * (2 - Q(0, 1, 3))
    for x in (Q(0, 0, 3), Q(1, 0, 3), Q(Fr(1, 2), 0, 3), M, c, Q(Fr(2, 7), 0, 3)):
        assert t(g(x)) == rho * t(x)                  # Moebius identity, checked at 6 points
        assert (Fr(1, 2) + x) / (Fr(1, 2) + l) == (1 + t(x)) / (1 - t(x))
    lhs = t(c) - 2 * rho * t(M)
    assert lhs == Q(Fr(-num407, 26), Fr(num235, 26), 3)
    assert lhs > 0
    # (iii) D = 3, h = 1/2, R^2 = 41/8
    M3, l3 = ML(3)
    assert (Fr(3, 2) + M3) * (Fr(3, 2) + M3) == Fr(21, 4)
    assert (Fr(3, 2) + M3) * (Fr(3, 2) + M3) - 1 == Fr(17, 4)
    assert (1 + M3) * (1 + M3) - Fr(1, 4) < Fr(17, 4) and (Fr(1, 2) + M3) * (Fr(1, 2) + M3) < Fr(17, 4)
    lo21, hi21 = Fr(458257, 10**5), Fr(458258, 10**5)
    assert lo21 * lo21 < 21 < hi21 * hi21
    left = (Fr(3, 2) + M3) * (Fr(3, 2) + (2 + M3) / (3 + M3))
    right = (Fr(3, 2) + (3 + l3) / (4 + l3)) * (Fr(3, 2) + (3 + l3) / (4 + l3))
    assert left < c41 < right
    assert Fr(17, 4) < c41 < Fr(21, 4)
    # cylinder order in K_3: prefix (1,3) above prefix (1,2)
    assert (2 + M3) / (3 + M3) < (3 + l3) / (4 + l3)
    return True


# ---------------------------------------------------------------- product test
def check_gram(n, seed=2, flip=False):
    rng = random.Random(seed)
    done = 0
    while done < n:
        D = rng.randint(1, 6)
        k = rng.randint(1, D)
        a = Fr(rng.randint(1, 999), 1000)
        b = Fr(rng.randint(1, 999), 1000)
        h = Fr(rng.randint(-500, 500), 1000)
        j = rng.randint(-2, 2)
        f1, f2 = j + h + a, k - j - h + b
        if f1 <= 0 or f2 <= 0:
            continue
        R2 = f1 * f2
        hp = -j - h if not flip else j + h
        S = k + a + b
        X2s = (k + b + hp) / S          # X^2 / s^2
        Y2s = (a - hp) / S              # Y^2 / s^2
        assert X2s + Y2s == 1                                   # |v| = s
        assert X2s * Y2s * S * S == R2                          # (k+a+b)^2 X^2 Y^2 / s^4 = R^2
        assert (a * X2s - (k + b) * Y2s) == hp                  # v.w = s^2 h'
        # necessity direction: for arbitrary X^2, Y^2 > 0 the factors reproduce the Gram data
        X2, Y2 = Fr(rng.randint(1, 99), 7), Fr(rng.randint(1, 99), 5)
        s2 = X2 + Y2
        hq = (a * X2 - (k + b) * Y2) / s2
        assert (a - hq) == S * Y2 / s2 and (k + b + hq) == S * X2 / s2
        assert (a - hq) * (k + b + hq) == S * S * X2 * Y2 / (s2 * s2)
        done += 1
    return done


# ---------------------------------------------------------------- continued fractions, part (d)
def check_cf_bound(D_list=(2, 3, 4, 5), qmax=3000, seed=3, const=4):
    """q ||q alpha|| >= 1/(const (D+1)) for turns with digits <= D (exact rational alpha, 60 digits)."""
    rng = random.Random(seed)
    for D in D_list:
        for trial in range(3):
            digits = [D, 1] * 30 if trial == 0 else [rng.randint(1, D) for _ in range(60)]
            x = Fr(0)
            for dg in reversed(digits):
                x = 1 / (dg + x)
            for q in range(1, qmax + 1):
                y = q * x
                dist = min(y - (y.numerator // y.denominator), (y.numerator // y.denominator) + 1 - y)
                assert q * dist >= Fr(1, const * (D + 1)), (D, q)
    return True


def main():
    for D in range(4, DMAX + 1):
        check_interval_lemma(D)
    check_interval_lemma(4, ratio_bound=Fr(95, 100))
    check_monotone(DMAX)
    print(f"[1] shifted-product lemma and accessible-region inequalities exact for 4 <= D <= {DMAX} "
          f"(gap ratio < 1, < 0.95 at D=4; w > 1/2; overlaps; necessity constants); M_D increasing, l_D decreasing")
    m = check_threshold(N_DELTAS)
    print(f"[2] one-turn threshold: least-ceiling formula equals direct search for {m} rational values of delta^4; 4/(D^2+4D-1) = 1/5 at D=3")
    check_small()
    print("[3] small ceilings: D=1 products 5/4-j^2; D=2 identities, t(g(x)) = rho t(x), t(c)-2 rho t(M) = (235 sqrt3 - 407)/26 > 0; D=3 example 41/8 strictly between the two cylinder bounds")
    n = check_gram(N_GRAM)
    print(f"[4] product test: Gram and determinant identities exact on {n} random rational inputs")
    check_cf_bound()
    print("[5] continued fractions (d): q||q alpha|| >= 1/(4(D+1)) for q <= 3000, D = 2..5, 12 turns (exact rationals)")
    print("ALL FORMULA CHECKS SUCCEEDED")


if __name__ == "__main__":
    main()
