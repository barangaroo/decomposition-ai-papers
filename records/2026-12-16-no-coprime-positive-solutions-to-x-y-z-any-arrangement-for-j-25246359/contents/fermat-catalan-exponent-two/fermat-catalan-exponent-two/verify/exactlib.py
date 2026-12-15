"""Clean-room exact arithmetic for auditing spectral-height constants.

Written by the verifier independently of covers/ and finite/.
Every quantity is held as an exact linear form

    q0 + sum_p q_p * log(p) + qG * Gamma0,     Gamma0 = gamma + log(2*pi),

with rational coefficients (fractions.Fraction).  Interval enclosures
(mpmath.iv, outward rounded) are produced only at the very end.

Formulas implemented (read in the TeX source, not from memory):
  * Paper 4 (OpenAI, 'Absolute spectral height inequalities on the projective
    line', Dec 14 2026) Sec 2.1, eqs. (E1gain), (E1same), (E1opposite), and the
    subdivision identity R(I)H(T_I)=F(h)-F(l)-F(h-l), F(t)=t log t.
  * Paper 1 (OpenAI, 'Beal's conjecture and primes of order three') Sec 4.2:
    interval/cross/reflection formulas in reciprocal frequency s=1/z, and
    eq. (Fisolated): isolated gains I_1, I_2 against dR(z)=dz/z^2.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction as Fr
from collections import defaultdict
from mpmath import iv

iv.dps = 40


def factor(n):
    n = int(n)
    assert n > 0
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


class LL:
    """Exact element q0 + sum q_p log p + qG*Gamma0."""

    __slots__ = ("c",)

    def __init__(self, c=None):
        self.c = defaultdict(Fr)
        if c:
            for k, v in c.items():
                if v != 0:
                    self.c[k] += Fr(v)

    @staticmethod
    def const(q):
        return LL({1: Fr(q)})

    @staticmethod
    def log(q):
        """log of a positive rational q."""
        q = Fr(q)
        assert q > 0
        r = LL()
        for p, e in factor(q.numerator).items():
            r.c[p] += e
        for p, e in factor(q.denominator).items():
            r.c[p] -= e
        return r

    @staticmethod
    def gamma0():
        return LL({"G": 1})

    def __add__(self, o):
        if not isinstance(o, LL):
            o = LL.const(o)
        r = LL(self.c)
        for k, v in o.c.items():
            r.c[k] += v
        return r

    __radd__ = __add__

    def __neg__(self):
        return LL({k: -v for k, v in self.c.items()})

    def __sub__(self, o):
        if not isinstance(o, LL):
            o = LL.const(o)
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, q):
        assert not isinstance(q, LL)
        q = Fr(q)
        return LL({k: v * q for k, v in self.c.items()})

    __rmul__ = __mul__

    def __truediv__(self, q):
        return self * (1 / Fr(q))

    def clean(self):
        return {k: v for k, v in self.c.items() if v != 0}

    def __eq__(self, o):
        if not isinstance(o, LL):
            o = LL.const(o)
        return (self - o).clean() == {}

    def iv(self):
        tot = iv.mpf(0)
        for k, v in self.clean().items():
            cv = iv.mpf(v.numerator) / v.denominator
            if k == 1:
                tot += cv
            elif k == "G":
                tot += cv * (iv.euler + iv.log(2 * iv.pi))
            else:
                tot += cv * iv.log(iv.mpf(k))
        return tot

    def __repr__(self):
        parts = []
        for k in sorted(self.clean(), key=lambda x: (isinstance(x, str), x if not isinstance(x, str) else 0)):
            v = self.c[k]
            parts.append(f"{v}" if k == 1 else (f"{v}*Gamma0" if k == "G" else f"{v}*log{k}"))
        return " + ".join(parts) if parts else "0"


def F(t):
    """F(t) = t log t, F(0)=0, for rational t >= 0."""
    t = Fr(t)
    assert t >= 0
    if t == 0:
        return LL()
    return LL.log(t) * t


def lt(a, b):
    """certified a < b for LL or numbers (raises if undecidable)."""
    d = (LL.const(0) + b - a).iv() if isinstance(b, LL) or isinstance(a, LL) else None
    if d is None:
        return Fr(a) < Fr(b)
    if d.a > 0:
        return True
    if d.b < 0:
        return False
    raise AssertionError(f"interval comparison undecided: {d}")


# ---------------------------------------------------------------------------
# Archimedean constants for a step profile with ONE constant mark.
# profile: list of (z_lo, z_hi, order) with rational endpoints, disjoint.
# ---------------------------------------------------------------------------

def to_s(profile):
    out = []
    for (zl, zh, b) in profile:
        zl, zh = Fr(zl), Fr(zh)
        assert 0 < zl < zh and b >= 0
        out.append((1 / zh, 1 / zl, int(b)))
    return out


def R_of(profile):
    return sum((h - l) * b for (l, h, b) in to_s(profile))


def B_of(profile):
    """B(a)=int a dz/z (exact LL)."""
    tot = LL()
    for (zl, zh, b) in profile:
        tot = tot + LL.log(Fr(zh) / Fr(zl)) * b
    return tot


def C_P(profile, same_mark=True):
    """Paper 4 eq. (E1same) with eps_IJ=+1 (same mark) on every pair."""
    S = to_s(profile)
    tot = LL()
    for (l, h, b) in S:
        tot = tot + (F(h) - F(l) - F(h - l) - LL.gamma0() * (h - l)) * (Fr(b * b, 2))
    for i in range(len(S)):
        for j in range(i + 1, len(S)):
            (l, h, b), (l2, h2, b2) = S[i], S[j]
            if l2 < l:
                (l, h, b), (l2, h2, b2) = (l2, h2, b2), (l, h, b)
            assert h <= l2, "intervals must be disjoint"
            cross = F(h2 - l) - F(l2 - l) - F(h2 - h) + F(l2 - h)
            eps = 1 if same_mark else -1
            tot = tot - cross * (Fr(b * b2, 2) * eps)
    return tot


def D_plus(profile):
    """Paper 4 eq. (E1opposite) with eta=+1 throughout: (1/4) iint a a'/(u+u') dB dB'."""
    S = to_s(profile)
    tot = LL()
    for (l, h, b) in S:
        for (l2, h2, b2) in S:
            tot = tot + (F(h + h2) - F(h + l2) - F(l + h2) + F(l + l2)) * Fr(b * b2, 4)
    return tot


def primes_upto(n):
    n = int(n)
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


def C0_all(profile):
    """sum_p C_p^0(a) = sum_p log p sum_{k>=1} int a(z) a(z/p^k) dR(z)."""
    S = to_s(profile)
    zmax = max(Fr(zh) for (_, zh, _) in profile)
    zmin = min(Fr(zl) for (zl, _, _) in profile)
    ratio = zmax / zmin
    tot = LL()
    for p in primes_upto(int(ratio) + 1):
        k = 1
        while Fr(p) ** k < ratio:
            q = Fr(p) ** k
            acc = Fr(0)
            for (l, h, b) in S:          # z in this interval
                for (l2, h2, b2) in S:   # z/p^k in this interval  <=> s in [l2/q, h2/q]
                    lo, hi = max(l, l2 / q), min(h, h2 / q)
                    if hi > lo:
                        acc += (hi - lo) * b * b2
            tot = tot + LL.log(p) * acc
            k += 1
    return tot


def Phi(profile, eta_sign=+1):
    """Paper 1 eq. (Fcomparison): (C_P + D + sum C_p^0)/(2R).  eta_sign=+1 gives D_+."""
    R = R_of(profile)
    return (C_P(profile) + D_plus(profile) * eta_sign + C0_all(profile)) / (2 * R)


# ---------------------------------------------------------------------------
# Isolated local gains (Paper 4 Lemma 2.4 = lem:E1layers; Paper 1 eq. Fisolated)
# in units of log p, against dR(z).
# ---------------------------------------------------------------------------

def I_r(r, x, c, d):
    x, c, d = Fr(x), Fr(c), Fr(d)
    if r == 0:
        return Fr(0)
    if r == 1:
        return min(x / 2, c - x / 2)
    if r == 2:
        return min(x, d, 2 * c - x)
    raise AssertionError("Paper 4 Lemma 2.4 gives only orders 1 and 2; order >=3 needs a separate cited source")


def integral_I(profile, w, c, d):
    """exact LL value of int I_{a(z)}(w z) dR(z) (piecewise-linear integrand)."""
    w, c, d = Fr(w), Fr(c), Fr(d)
    tot = LL()
    for (zl, zh, r) in profile:
        zl, zh = Fr(zl), Fr(zh)
        # breakpoints of the piecewise linear function z -> I_r(wz)
        bps = {zl, zh}
        if w > 0:
            cand = [c / w] if r == 1 else [d / w, (2 * c - d) / w, c / w]
            for b in cand:
                if zl < b < zh:
                    bps.add(b)
        pts = sorted(bps)
        for a, b in zip(pts, pts[1:]):
            m = (a + b) / 2
            # integrand linear on [a,b]: alpha*z + beta
            if r == 1:
                opts = [(w / 2, Fr(0)), (-w / 2, c)]
            else:
                opts = [(w, Fr(0)), (Fr(0), d), (-w, 2 * c)]
            val = lambda o, z: o[0] * z + o[1]
            alpha, beta = min(opts, key=lambda o: val(o, m))
            # sanity: the chosen piece is the min at both ends too
            for z in (a, b):
                assert val((alpha, beta), z) == min(val(o, z) for o in opts)
            # int (alpha z + beta)/z^2 dz = alpha log z - beta / z
            tot = tot + LL.log(b / a) * alpha + LL.const(beta * (1 / a - 1 / b))
    return tot


def gain(profile, w, c, d, S):
    """g_v = (int I_a(wz) dR - S w)/R, S an LL (flag height)."""
    R = R_of(profile)
    return (integral_I(profile, w, c, d) - S * Fr(w)) / R


def lt_q(x, q):
    """certified x < q for x an LL and q rational/decimal string."""
    d = (x - LL.const(Fr(str(q)) if isinstance(q, float) else Fr(q))).iv()
    return bool(d.b < 0)


def gt_q(x, q):
    d = (x - LL.const(Fr(str(q)) if isinstance(q, float) else Fr(q))).iv()
    return bool(d.a > 0)
