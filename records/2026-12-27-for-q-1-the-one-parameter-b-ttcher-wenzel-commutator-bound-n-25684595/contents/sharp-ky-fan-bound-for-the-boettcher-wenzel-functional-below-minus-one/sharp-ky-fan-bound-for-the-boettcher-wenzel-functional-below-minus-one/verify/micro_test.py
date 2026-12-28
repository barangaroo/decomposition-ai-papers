"""Real slices of the four-dimensional test space, using exact rationals."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from fractions import Fraction as F
from math import comb
import sys


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def times(A, b):
    return [dot(a, b) for a in A]


def det(rows):
    A = [row[:] for row in rows]
    f = F(1)
    for j in range(len(A)):
        for i in range(j, len(A)):
            if A[i][j]:
                break
        else:
            return F(0)
        if i != j:
            A[i], A[j] = A[j], A[i]
            f = -f
        f *= A[j][j]
        for i in range(j+1, len(A)):
            q = F(A[i][j], A[j][j])
            A[i] = [x-q*y for x, y in zip(A[i], A[j], strict=True)]
    return f


def test_form(t, c, h, s, b, r, old=False, bad=False):
    # s=m, p=s, e=b^2. Use the actual third coordinate.
    assert c*c+h*h == s*s+b*b == 1
    u = [1, 0, 0]
    v = [c, h, 0]
    x = [0, s, b]
    a = [0, 1, 0]
    unit = [h, -c, 0]
    tail = [0, 0, 1]
    w = 1+2*t-t*t
    rho, K = 2*t/w, (1-t)**2/w
    theta = K*(1-2*t*t*r*r/w)
    eta = K*(2*t*t/w-r*r) + (F(1, 1000) if bad else 0)
    X = [-s*unit[i]+b*tail[i] for i in range(3)]
    T = [[dot(v, u), dot(v, x)], [r*dot(X, u), r*dot(X, x)]]
    g = a if old else [a[i]+s*x[i] for i in range(3)]
    basis = [(0, u), (0, a), (1, u), (1, g)]

    def cost(hvec):
        H = [[sum(q*y[j] for q, (i1, y) in zip(hvec, basis) if i == i1)
              for j in range(3)] for i in range(2)]
        total = theta*sum(dot(y, y) for y in H) + hvec[1]**2+r*r*hvec[3]**2*dot(g, g)
        total += (rho*r)**2*sum(dot(y, y)-dot(y, v)**2 for y in H)
        if old:
            # For C b_unit = r*(-s*x+b*(a-s*x)/b), use a*C b_unit = r*(b²-s²).
            total -= 2*rho*r*(b*b-s*s)*dot([hvec[1], hvec[3]], times(T, times(H, unit)))
            return total
        total -= 2*rho*r*s*dot([hvec[1], 2*hvec[3]], times(T, times(H, X)))
        total += 3*rho*r*r*b*b*(hvec[1]**2+hvec[3]**2)
        Y = [[sum(L[i]*H[i][j] for i in range(2)) for j in range(3)] for L in T]
        total += rho*sum(dot(y, y)-dot(y, v)**2-dot(y, X)**2 for y in Y)/3
        return total

    E = [[cost([int(i == l)+int(j == l) for l in range(4)]) for i in range(4)]
         for j in range(4)]
    D = [row[i]/4 for i, row in enumerate(E)]
    P = [[(val-D[i]-D[j])/2 for j, val in enumerate(row)] for i, row in enumerate(E)]
    Z = [[T[i][k]*dot(y, u)-int(k == i)*rho*dot(y, v) for k in range(2)]
         for i, y in basis]
    assert all(det([row[:j] for row in P[:j]]) > 0 for j in range(1, 5))
    return det([row+z for row, z in zip(P, Z)] +
               [[theta*z[k] for z in Z]+[int(k == i)*eta for i in range(2)]
                for k in range(2)])


def positive_bernstein(row, depth=0):
    if min(row) >= 0:
        return 1
    assert depth < 18 and row[0] >= 0 and row[-1] >= 0
    left, right = [], []
    while row:
        left.append(row[0])
        right.append(row[-1])
        row = [(x+y)/2 for x, y in zip(row, row[1:])]
    return positive_bernstein(left, depth+1)+positive_bernstein(right[::-1], depth+1)


def main():
    t = F(2, 7)
    bad = "--mutate" in sys.argv
    if "--base" in sys.argv:
        assert test_form(t, F(1), F(0), F(1), F(0), t) == 0
        print("base case at a diagonal equality")
        return
    assert test_form(t, F(3, 5), F(4, 5), F(1), F(0), F(1, 14), bad=bad) == 0
    t = F(12, 29)
    fixed = (t, F(9999, 10001), F(200, 10001), F(24, 25), F(7, 25))
    assert test_form(*fixed, t, old=True) < 0
    assert test_form(*fixed, t) > 0
    # r=3tX/2. Four top rows have degree <=2 in the left columns,
    # <=1 at right. Each bottom row has degrees <=3 at left and <=2 at
    # right. Every permutation term has degree <=12.
    n = 12
    rows = [test_form(*fixed, F(3*j, 2*n)*t) for j in range(n+1)]
    b = [F(0)]*(n+1)
    g = [F(1)]
    for j in range(n+1):
        for k, v in enumerate(g):
            b[k] += v*rows[0]
        rows = [y-x for x, y in zip(rows, rows[1:])]
        # g_{j+1} = (nX-j)g_j/(j+1)
        g = [(n*x-j*y)/(j+1) for x, y in zip([F(0)]+g, g+[F(0)])]
    assert not rows
    for z in (F(1, 9), F(3, 7)):
        assert sum(y*z**k for k, y in enumerate(b)) == test_form(*fixed, F(3, 2)*z*t)
    coeff = [sum(b[j]*F(comb(k, j), comb(n, j)) for j in range(k+1)) for k in range(n+1)]
    leaves = positive_bernstein(coeff)
    print("equality, rejected plane relaxation, full r slice, intervals", leaves)


if __name__ == "__main__":
    main()
