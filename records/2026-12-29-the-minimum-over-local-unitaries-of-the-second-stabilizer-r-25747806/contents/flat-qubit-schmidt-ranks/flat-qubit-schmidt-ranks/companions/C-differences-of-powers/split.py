"""Rational Bernstein proof of the two-parameter block estimate."""
from fractions import Fraction as Q
from math import comb, lcm
import sys

if not __debug__:
    raise SystemExit("Run without -O.")

class Poly(dict):
    def coerce(self, z):
        return z if isinstance(z, Poly) else Poly({(0, 0): Q(z)})

    def __add__(self, z):
        t = Poly(self)
        for key, val in self.coerce(z).items():
            t[key] = t.get(key, 0) + val
        return t

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.items()})

    def __sub__(self, z):
        return self + (-z)

    def __rsub__(self, z):
        return (-self) + z

    def __mul__(self, z):
        out = Poly()
        for (i, j), x in self.items():
            for (k, h), y in self.coerce(z).items():
                out[i+k, j+h] = out.get((i+k, j+h), 0) + x*y
        return out

    __rmul__ = __mul__

    def __pow__(self, n):
        p = self.coerce(1)
        for _ in range(n):
            p *= self
        return p


def bernstein(poly, width):
    # Divide by s when the constant in s vanishes.
    power = min(i for (i, j), x in poly.items() if x)
    assert power in (0, 1)
    scaled = {(i-power, j): z*width**(i-power) for (i, j), z in poly.items() if z}
    assert all(0 <= i <= 8 and 0 <= j <= 4 for i, j in scaled)
    a = {(i, j): z/(comb(8, i)*comb(4, j)) for (i, j), z in scaled.items()}
    scale = lcm(*(t.denominator for t in a.values()))
    b = {(i, j): int(t*scale) for (i, j), t in a.items()}
    return [[sum(t*comb(m, i)*comb(n, j) for (i, j), t in b.items())
             for n in range(5)] for m in range(9)]


def half(a):
    u, v = [], []
    while a:
        u.append(a[0] << (len(a)-1))
        v.append(a[-1] << (len(a)-1))
        a = [x+y for x, y in zip(a, a[1:])]
    return u, v[::-1]


def bisect(m, axis):
    if axis == 0:
        halves = [half(a) for a in zip(*m)]
        return tuple(list(zip(*(h[k] for h in halves))) for k in range(2))
    halves = [half(a) for a in m]
    return tuple([h[k] for h in halves] for k in range(2))


def prove(blocks, level=0):
    if any(all(min(row) > 0 for row in mat) for mat in blocks):
        return 1, level
    assert level < 45, "uncovered rectangle"
    cuts = [bisect(b, level % 2) for b in blocks]
    (l, i), (r, j) = [prove(box, level+1) for box in zip(*cuts)]
    return l+r, max(i, j)



def cap(j):
    u = (2*j-1)**2
    return 1-u*(1-u)


def bounds(s, b, lo, hi, kind):
    a = 1-s
    c = s*a*b
    x, y = a-c, s-c
    tail = y**4 + 28*c*c*(x*x + 6*x*y + y*y) + 16*c**4
    thresholds = [Q(5, 9)]
    if lo and kind == "small":
        thresholds.append(Q(5, 4)*lo**2*x*x)
    elif lo and kind == "large":
        thresholds.append(Q(8, 5)*lo**2*x*x)
    elif lo and kind == "upper":
        thresholds.append(lo**4)
    for p in thresholds:
        for v in [p*a*a, cap(hi)*x**4]:
            for q in [a*s*s*y, x*x*y*y]:
                yield p-v-14*q-tail


def run(base, mutate):
    s, b = Poly({(1, 0): Q(1)}), Poly({(0, 1): Q(1)})
    if mutate:
        assert max(bounds(Q(7, 50), 1, 0, 1, "small")) > 0, "missing fidelity cap"
    cuts = [0, Q(7, 8), Q(15, 16), 1]
    depth = count = cases = 0
    for kind in ["small", "large", "upper"]:
        width = Q(3, 20) if kind == "small" else Q(24, 125)
        for lo, hi in zip(cuts, cuts[1:]):
            if not lo and kind == "upper":
                continue  # Same as the first large box.
            polynomials = bounds(s, b, lo, hi, kind)
            n, level = prove([bernstein(z, width) for z in polynomials])
            count += n
            depth = max(depth, level)
            cases += 1
            print(kind, lo, hi, "rectangles", n, "depth", level)
            if base:
                return
    assert cases == 8
    print("positive covers", cases, "rectangles", count, "maximum depth", depth)


if __name__ == '__main__':
    run('--base' in sys.argv, '--mutate' in sys.argv)
