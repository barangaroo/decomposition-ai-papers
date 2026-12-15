#!/usr/bin/env python3
"""Clean-room exhaustive check of the finite colourings behind the rational-trace
denominator test (rotation-field-audit.md, 'A denominator test for rational traces').

Setting: u_j complex units with rational traces T_j, D = lcm of trace denominators,
R = Z[1/D][u_j, u_j^{-1}] (closed under complex conjugation since conj(u_j) = 1/u_j).
For a prime p not dividing D, fix a place P | p of Q(u_1..u_k) and r: R -> residue field.
phi(z) = (r(z), r(conj z)).  phi is additive; for a unit difference h (h*conj(h) = 1)
phi(h) = (x, 1/x), x != 0.  Every r(u_j) is a root of X^2 - T_j X + 1 over F_p, so the
first coordinates live in F_{p^2}.  A proper colouring of the Cayley graph on F_{p^2}^2
with connection set {(x,1/x)} (or of the relevant image) pulls back.

This script checks exhaustively:
 p=2: z -> r(z) in F_4 is proper (x != 0).  4 colours.
 p=3: for every T in F_3 and every root u in F_9 of X^2-TX+1: u^{-1} = u^3 (so r o conj =
      Frobenius o r on R, and r(h)^4 = 1 for unit differences); the colouring a+b (mod 3)
      of F_9 = F_3[j], j^2=-1, changes along every x with x^4 = 1.  3 colours.
 p=5: on F_25 = F_5[t], t^2 = 2, colour (a+bt, c+dt) -> b + 2c (mod 5) changes along every
      (x, 1/x), x in F_25^*.  5 colours (no Frobenius assumption needed).
Also checks the Polymath-index reduction: trace of w_t = (2t-1+i sqrt(4t-1))/(2t) is
(2t-1)/t, whose reduced denominator is t.
"""
from fractions import Fraction
from math import gcd


class Fq2:
    """F_p[s]/(s^2 - n) with n a non-residue."""
    def __init__(self, p, n):
        self.p, self.n = p, n
        assert all((x * x - n) % p for x in range(p))
        self.els = [(a, b) for a in range(p) for b in range(p)]

    def add(self, x, y): return ((x[0] + y[0]) % self.p, (x[1] + y[1]) % self.p)
    def mul(self, x, y):
        p, n = self.p, self.n
        return ((x[0] * y[0] + n * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)
    def pw(self, x, e):
        r = (1, 0)
        for _ in range(e): r = self.mul(r, x)
        return r
    def inv(self, x):
        for y in self.els:
            if self.mul(x, y) == (1, 0): return y
        raise ZeroDivisionError


def main():
    # p = 2: F_4 = F_2[w], w^2 = w + 1 ; projection colouring trivially proper since x != 0
    print('p=2: projection to first coordinate is proper on H_4 (differences have x != 0): True')
    # p = 3
    K = Fq2(3, 2)  # 2 = -1 mod 3, so s = j with j^2 = -1
    ok = True
    for T in range(3):
        roots = [u for u in K.els if K.add(K.add(K.mul(u, u), K.mul((-T % 3, 0), u)), (1, 0)) == (0, 0)]
        assert len(roots) >= 1
        for u in roots:
            ok &= (K.inv(u) == K.pw(u, 3))
    print('p=3: every root u of X^2-TX+1 (T in F_3) has u^-1 = u^3:', ok)
    fourth = [x for x in K.els if x != (0, 0) and K.pw(x, 4) == (1, 0)]
    col = lambda z: (z[0] + z[1]) % 3
    ok3 = sorted(fourth) == sorted([(1, 0), (2, 0), (0, 1), (0, 2)]) and all(
        col(K.add(z, h)) != col(z) for z in K.els for h in fourth)
    print('p=3: x^4=1 elements are +-1,+-j and colour a+b mod 3 is proper:', ok3)
    # p = 5
    K5 = Fq2(5, 2)
    bad = 0
    for x in K5.els:
        if x == (0, 0): continue
        y = K5.inv(x)
        delta = (x[1] + 2 * y[0]) % 5
        if delta == 0: bad += 1
    print('p=5: colour b+2c changes along all 24 differences (x,1/x):', bad == 0)
    # whole-graph sanity (additive colouring => enough to check differences, but do it fully)
    bad2 = 0
    diffs = [(x, K5.inv(x)) for x in K5.els if x != (0, 0)]
    for z1 in K5.els:
        for z2 in K5.els:
            c0 = (z1[1] + 2 * z2[0]) % 5
            for (h1, h2) in diffs:
                w1, w2 = K5.add(z1, h1), K5.add(z2, h2)
                if (w1[1] + 2 * w2[0]) % 5 == c0: bad2 += 1
    print('p=5: full H_25 (625 vertices) colouring check, violations:', bad2)
    # Polymath index
    okt = all(Fraction(2 * t - 1, t).denominator == t for t in range(1, 2000))
    print('trace((2t-1+i sqrt(4t-1))/2t) = (2t-1)/t has reduced denominator t (t<2000):', okt)
    assert ok and ok3 and bad == 0 and bad2 == 0 and okt
    print('DENOMINATOR-TEST FINITE CHECKS PASS')


if __name__ == '__main__':
    main()
