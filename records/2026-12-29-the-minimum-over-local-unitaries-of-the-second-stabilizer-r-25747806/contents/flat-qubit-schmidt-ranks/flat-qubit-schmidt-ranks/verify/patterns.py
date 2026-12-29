"""Finite parts of the proof. Standard Python, exact rational arithmetic."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

MUTATE = "--mutate" in sys.argv
V = frozenset(range(8))
planes = {frozenset(a) for a in combinations(V, 4) if a[0] ^ a[1] ^ a[2] ^ a[3] == 0}
words = planes | {V, frozenset()}
assert len(planes) == 14 and len(words) == 16


def f(n):
    if not n:
        return 0
    u = 1 << (n.bit_length() - 1)
    return u**4 + 14*u*g(n-u) + f(n-u)


def g(n):
    if not n:
        return 0
    u = 1 << (n.bit_length() - 1)
    return u**3 + 6*u*(n-u)**2 + g(n-u)


def basic():
    for n in range(1, 17):
        # On a diagonal, four values on one plane determine the fourth
        # from the other three. Translate this plane to get the other four.
        square = cube = 0
        for i in range(n):
            for j in range(n):
                for k in range(n):
                    y = i ^ j ^ k
                    if y >= n:
                        continue
                    square += 1
                    cube += sum(max(i^z, j^z, k^z, y^z) < n for z in range(16))
        assert (square, cube) == (g(n), f(n))
    assert (f(3), g(3)) == (45, 21)


# d0,a,b,c,d,k,l,j in the linear estimate of the zero-count probability.
DUALS = [(3,19,-49,63,-33,7,10,0), (9,58,-154,210,-119,28,42,0),
         (5,33,-91,133,-84,21,35,0), (2,16,-56,105,-84,21,42,0),
         (1,8,-28,56,-56,14,35,0), (5,34,-98,154,-112,28,70,15),
         (1,8,-28,54,-48,12,36,9), (1,8,-28,56,-56,14,50,15)]


def patterns():
    counts = {}
    seen = set()
    for A in words:
        for B in words:
            n = len(A ^ B)
            k = len(A & B)
            counts[n, k] = counts.get((n, k), 0) + 1
            if n == 4:
                assert A ^ B in planes
                for j in V:
                    if j.bit_count() % 2 and j not in {i ^ min(A ^ B) for i in A ^ B}:
                        break
                else:
                    raise AssertionError("no odd reflection")
                if k == 2:
                    assert ((A & B) | {i ^ j for i in A & B}) in planes
    assert counts == {(0, 0):1, (0, 8):1, (0, 4):14, (8, 0):16,
                      (4, 0):28, (4, 2):168, (4, 4):28}
    for d in planes:
        assert sum(len(a & (V-d)) for a in words) == 32
        for k in range(5):
            assert 0 <= comb(k, 2)-comb(k, 3)+comb(k, 4) <= F(3, 4)*k
    for measured in combinations(V, 6):
        M = frozenset(measured)
        terms = []
        for a in planes:
            need = min(len(a & M), 3)
            assert any(frozenset(J) not in planes and len(a.intersection(J)) == need
                       for J in combinations(M, 4))
            terms.append(need)
        assert (terms.count(2), terms.count(3)) == (3, 11)
    for k in range(9):
        for T in combinations(V, k):
            H = frozenset(T)
            p = sum(A <= H for A in planes)
            seen.add((k, p))
            assert 0 <= comb(k, 6)-comb(k, 7)+comb(k, 8) <= 21*F(comb(k, 5), 56)
            for den,a,b,c,d,K,L,J in DUALS:
                # Replace q times the plane test by the plane-and-one-more test.
                rhs = (den-a*F(k,8)-b*F(comb(k,2),28)-c*F(comb(k,3),56)
                       -d*F(comb(k,4)-p,56)+K*F(p,14)-L*F(comb(k,5),56)
                       +J*F(comb(k,6),28))
                if MUTATE and J == 15:
                    rhs -= F(comb(k,6),28)
                assert rhs >= den*(k==0), ("invalid dual bound", k, p, J, rhs)
    assert len(seen) == 10


def constants():
    for i in range(1024, 2048):
        assert 100*f(i) > 43*(i+1)**4
        assert F(f(i),(i+1)**4)**3 > (F(1,4)+F(3*(i+1),16384))**4
    for n in range(65):
        h=1 << ((n+1).bit_length()-1)
        lines=(h-1)*(h-2)//6+(n+1-h)*(n-h)//2
        assert lines==sum(1 for i in range(1,n+1) for j in range(i+1,n+1) if j<(i^j)<=n)
    assert (2*F(854,1000)-1)**2 > F(1,2)
    assert F(1,1)/(1+F(41,100)**2) > F(854,1000)
    assert (1+F(41,100))**2 < 2
    assert 4*(1-F(9,10))/21 < F(41,100)**4
    assert F(94,100)**4 > 1-4*F(91,100)*F(9,100)*F(82,100)**2
    assert F(f(3),16) < (2*F(94,100)*F(91,100))**4
    assert F(455,1000) < (1-F(3,10))**2
    assert F(94,100)*F(91,100) > F(9,10)**2
    for y,ceiling in [(900,940),(925,940),(980,972),(1000,1000)]:
        Y = F(y,1000)
        slack = F(ceiling,1000)-Y**2
        assert slack >= 0 and slack**2 >= F(16,9)**2*F(21,4)*(1-Y)**3
    # Bounds on triples of different nonzero binary labels.
    for n,b in enumerate((0,0,0,1,1,2,4,7)):
        best = 0
        # Check all subsets of seven points in F_2^4. For arbitrary
        # dimension the combinatorial argument in Section 7 is required.
        for labels in combinations(range(1,16),n):
            k = sum(x ^ y in labels for x,y in combinations(labels,2))
            assert k % 3 == 0
            best = max(best,k//3)
        assert best == b


def endpoint():
    # At s=9z/10 use the fourth linear bound and the first three saturated squares.
    # Check all coefficients after multiplying out, by interpolation at six values.
    for z in map(F, range(6)):
        u = F(1,2)+z
        q = u/2
        a = u-9*z/5
        r = 2*u-u*u-3*a*a
        assert r == z*(F(17,5)-F(73,25)*z)
        target = (1+14*(F(1,8)-z+3*z*z-4*z**3)+F(1,16)-z
                  +7*z*z-28*z**3+56*z**4)
        H = (u**4+3*a**4+r*r)/2
        gap = 2*(target/16-1)+16*q-56*q*q+105*q**3-84*q**4-(21-42*q)*H/8
        assert gap == (F(21,160)*z-F(11907,1600)*z*z+F(107121,4000)*z**3
                       -F(327761,10000)*z**4+F(70581,5000)*z**5)
    assert F(21,160)-F(11907,1600*64)-F(327761,10000*64**3) > 0
    # No large loss w >= z is possible in the small-complement calculation.
    # The full trace cap at w=z exceeds the allowed deficit.
    for b,upper in [(F(1,8),F(1)),(F(1,4),F(1,2))]:
        for lo,hi in [(F(0),F(1,4)),(F(1,4),upper)]:
            gap_lower = 1-2*b+(7-4*b-(1+2*b))*lo
            limit_upper = 21*b*(1+2*min(hi,F(1,4)))/(28-35*(1+hi)*b)
            assert gap_lower > limit_upper


if __name__ == "__main__":
    basic()
    if "--base" in sys.argv:
        print("Direct prefix square and cube counts through 16, including rank three.")
    else:
        patterns()
        constants()
        endpoint()
        print("Checked 256 bit-word pairs, 256 success patterns, eight linear bounds,")
        print("28 omitted pairs, the endpoint polynomial and the large-loss exclusion.")

