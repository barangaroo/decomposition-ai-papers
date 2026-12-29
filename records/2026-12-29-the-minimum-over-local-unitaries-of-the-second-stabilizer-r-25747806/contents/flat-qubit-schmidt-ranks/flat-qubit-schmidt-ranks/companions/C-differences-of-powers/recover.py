"""Independently recover the inequalities by interpolation and positive orthant maps."""
from fractions import Fraction as F
from math import comb, factorial, lcm
from itertools import product
import sys

if not __debug__:
    raise SystemExit("Run without -O.")


def mult(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out


def interpolation(n):
    # Evaluations at 0,1,...,n to power coefficients times n!.
    basis = []
    for k in range(n+1):
        p = [(-1)**(n-k)*comb(n, k)]
        for j in range(n+1):
            if j != k:
                p = mult(p, [-j, 1])
        assert all(sum(c*x**i for i,c in enumerate(p)) == factorial(n)*(x == k)
                   for x in range(n+1))
        basis.append(p)
    return list(zip(*basis))


def lift(low, high, n):
    # Clear (1+t)^n at x=(low+high*t)/(1+t), using integer coefficients.
    scale = lcm(low.denominator, high.denominator)
    rows = []
    for i in range(n+1):
        p = [scale**(n-i)]
        for k in range(n):
            p = mult(p, [int(low*scale), int(high*scale)] if k < i else [1, 1])
        rows.append(p)
    return list(zip(*rows))


def apply(left, right, mat):
    rows = [list(zip(*mat))]
    for transform in (left, right):
        vals = [[sum(x*y for x,y in zip(a,b)) for b in rows[-1]] for a in transform]
        rows.append(vals)
    return list(zip(*rows[-1]))


def alternatives(case, i, j, s, w, mutate=False):
    h, t = 1-s, s*(1-s)*w
    a, b = h-t, s-t
    # Directly classify the sixteen-by-sixteen contributions.
    base = b**4 + 16*t**4 + 28*t*t*(a*a+b*b) + 168*a*b*t*t
    if mutate:
        base += s
    cap = 1-4*j*(1-j)*(2*j-1)**2
    p = [F(5,9)]
    if i:
        p.append([5*(a*i)**2/4, 8*(a*i)**2/5, i**4][case])
    for bound, use_cap, keep_plane in product(p, [True,False], [True,False]):
        value = cap*a**4 if use_cap else bound*h**2
        value += 14*(b*s**2*h if keep_plane else (a*b)**2)
        yield bound-value-base


def recover(k, lo, hi, mut):
    node = lambda i, j: list(alternatives(k, lo, hi, F(i), F(j), mut))
    table = [[node(i, j) for j in range(5)] for i in range(9)]
    polynomials = []
    for t in range(len(table[0][0])):
        sample = [[entry[t] for entry in row] for row in table]
        coeff = apply(interpolation(8), interpolation(4), sample)
        for x, y in [(F(1,7), F(9,10)), (F(1,100), F(2,37)), (F(0), F(1))]:
            independent = node(x, y)[t]*factorial(8)*factorial(4)
            assert sum(c*x**m*y**n for m,row in enumerate(coeff)
                       for n,c in enumerate(row)) == independent
        scale = lcm(*(x.denominator for row in coeff for x in row))
        polynomials.append([[int(x*scale) for x in row] for row in coeff])
    return polynomials


def cover(polynomials, a, b, c, d, depth=0):
    x = lift(a, b, 8)
    y = lift(c, d, 4)
    for m in polynomials:
        rows = apply(x, y, m)
        if (min(min(q) for q in rows) >= 0 and min(rows[-1]) > 0 and
                (a == 0 or min(rows[0]) > 0)):
            return 1
    assert depth < 10, "orthant uncovered"
    # Split both axes together. The last row controls every positive first variable.
    return sum(cover(polynomials, i, j, k, l, depth+1)
               for i,j in [(a,(a+b)/2), ((a+b)/2,b)]
               for k,l in [(c,(c+d)/2), ((c+d)/2,d)])


def main():
    cuts = [F(0), F(7,8), F(15,16), F(1)]
    checks = leaves = 0
    for k in (0,1,2):
        for i,j in zip(cuts, cuts[1:]):
            if k == 2 and not i:
                continue
            matrices = recover(k, i, j, '--mutate' in sys.argv)
            n = cover(matrices, F(0), (F(3,20), F(24,125))[k>0], F(0), F(1))
            print(k, i, j, n)
            checks += 1
            leaves += n
    assert checks == 8
    print("orthant covers", checks, "rectangles", leaves)


if __name__ == "__main__":
    main()
