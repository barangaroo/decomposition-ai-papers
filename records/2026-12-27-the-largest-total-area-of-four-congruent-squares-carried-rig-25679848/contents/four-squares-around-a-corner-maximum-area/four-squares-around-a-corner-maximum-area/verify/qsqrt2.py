"""Exact arithmetic in Q(sqrt 2): numbers a + b sqrt2 with rational a, b. Used by motion.py and stress.py."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction


class F:
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = Fraction(a), Fraction(b)

    @staticmethod
    def of(o):
        return o if isinstance(o, F) else F(o)

    def __add__(self, o):
        o = F.of(o)
        return F(self.a + o.a, self.b + o.b)
    __radd__ = __add__

    def __neg__(self):
        return F(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-F.of(o))

    def __rsub__(self, o):
        return F.of(o) - self

    def __mul__(self, o):
        o = F.of(o)
        return F(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)
    __rmul__ = __mul__

    def __truediv__(self, o):
        o = F.of(o)
        n = o.a * o.a - 2 * o.b * o.b
        assert n != 0
        return self * F(o.a / n, -o.b / n)

    def __rtruediv__(self, o):
        return F.of(o) / self

    def sign(self):
        a, b = self.a, self.b
        if a == 0 and b == 0:
            return 0
        if a >= 0 and b >= 0:
            return 1
        if a <= 0 and b <= 0:
            return -1
        big = a if a * a > 2 * b * b else b
        return 1 if big > 0 else -1

    def __eq__(self, o):
        return (self - F.of(o)).sign() == 0

    def __lt__(self, o):
        return (self - F.of(o)).sign() < 0

    def __le__(self, o):
        return (self - F.of(o)).sign() <= 0

    def __gt__(self, o):
        return (self - F.of(o)).sign() > 0

    def __ge__(self, o):
        return (self - F.of(o)).sign() >= 0

    def __hash__(self):
        return hash((self.a, self.b))

    def __float__(self):
        return float(self.a) + float(self.b) * 2 ** 0.5

    def __repr__(self):
        return f"({self.a} + {self.b}*sqrt2)"


SQ2 = F(0, 1)
W = 4 * SQ2 - 4
D = W - 1


def rot(t):
    """cos and sin of the angle whose half-angle tangent is t (t in Q(sqrt2))."""
    t = F.of(t)
    n = 1 + t * t
    return (1 - t * t) / n, 2 * t / n


def fmax(xs):
    m = None
    for x in xs:
        if m is None or x > m:
            m = x
    return m


def fmin(xs):
    m = None
    for x in xs:
        if m is None or x < m:
            m = x
    return m
