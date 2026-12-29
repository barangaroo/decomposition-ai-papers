"""Exact homogeneous moments via integer Pauli coefficients and Walsh transforms."""
from fractions import Fraction as F
import sys

if not __debug__:
    raise SystemExit("Run without -O.")


def fourth_sum(v):
    # Pauli signs are Walsh characters. The overall Pauli phase has fourth power one.
    a, b = (list(c) for c in zip(*v))
    for data in a, b:
        s = 1
        while s < len(data):
            for i in range(0, len(data), 2*s):
                for j in range(i, i+s):
                    data[j], data[j+s] = data[j]+data[j+s], data[j]-data[j+s]
            s *= 2
    return sum((x*x+y*y)**2 for x, y in zip(a, b))


def gamma(A):
    d = len(A)
    return F(sum(fourth_sum([row[i^h] for i, row in enumerate(A)]) for h in range(d)), d)


def phi(A):
    v = sum(A, [])
    ans = 0
    for h in range(len(v)):
        data = []
        for i, (x, y) in enumerate(v):
            u, w = v[i^h]
            data.append((x*u+y*w, x*w-y*u))
        ans += fourth_sum(data)
    return F(ans, len(v))


def diagonal(entries):
    return [[(c*int(i == j), 0) for i, c in enumerate(entries)] for j in range(len(entries))]


def checks(mutate):
    # A rotation between a full entry and a smaller one, with real or imaginary sine.
    c, s, q = 144, 17, 145
    assert c*c+s*s == q*q
    D = 16*q*q
    cases = 0
    for a in (1, 2, 4, 8):
        for d in [b for b in (2*a, 4*a) if b <= 16]:
            for tail in ([a], [1]*a, [1], [a-1, 1] if a >= 2 else [1]):
                assert sum(tail) <= a
                # Small tails here are constant, dyadic steps or two entries.
                t = F(sum(tail), 16)
                T = diagonal(tail+[0]*(a-len(tail)))
                G = a**3 + 6*a*t*t + gamma(T)/16**4
                P = a**4 + (13 if mutate else 14)*a*gamma(T)/16**4 + phi(T)/16**8
                shifted = [0]*a+tail+[0]*(d-a-len(tail))
                for scatter in (False, True):
                    if scatter and (d == 2*a or len(tail) <= 1):
                        continue
                    occupied = shifted[:]
                    if scatter:
                        occupied[a+1], occupied[2*a] = occupied[2*a], occupied[a+1]
                    B = diagonal(occupied)
                    g, p = gamma(B)/16**4, phi(B)/16**8
                    A = diagonal([D]*a+[b*q*q for b in occupied[a:]])
                    assert (gamma(A)/D**4 == G) == (not scatter)
                    assert (phi(A)/D**8 == P) == (not scatter), "ordered cube value"
                    if scatter:
                        assert phi(A)/D**8 < a**4+14*a*g+p
                    for j in sorted(set([a, d-1])):
                        for phase in (0, 1):
                            N = [row[:] for row in A]
                            w = (16-occupied[j])*s*s
                            l = F(w, D)
                            assert 0 < l <= F(a, 64)
                            v = (16-occupied[j])*c*s
                            N[0][0] = (D-w, 0)
                            N[j][j] = (N[j][j][0]+w, 0)
                            N[0][j] = (v*(1-phase), v*phase)
                            N[j][0] = (v*(1-phase), -v*phase)
                            assert gamma(N)/D**4 < G
                            assert phi(N)/D**8 <= a**4+14*a*g+p-F(3, 4)*a**3*l
                            cases += 1
    print("Complex and real rotations checked by Pauli sums", cases)


if __name__ == '__main__':
    checks('--mutate' in sys.argv)
