"""Exact finite polynomial tests used in the tripartite proof. No numeric grid."""
from collections import Counter
from functools import cache
import sys

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")

import sympy as s

B, t, x, y = s.symbols("B t x y")
K = s.Matrix([[t, 0, 0], [0, B, 2], [0, 2, B]])
M = s.Matrix([[0, B, 2], [t, 0, 1], [0, 1, 0]])
e = s.eye(3)[:, 0]
P = [s.Matrix([1, 1, 0])]
for j in range(8):
    P.append((M*P[-1]).applyfunc(s.expand))
L = B-t
N = B*L-2
rays = [P[0], s.Matrix([L, 0, 1]), e]
counts = Counter()
totals = Counter()
degrees = Counter()
maxcoeff = Counter()
zeros = Counter()
trace = {}


def multiply(X, Y):
    h, p, q = X
    z, u, v = Y
    return s.Matrix([h*z, p*u+q*v, p*v+q*u])


def dot(X, Y):
    return (X.T*K*Y)[0]


@cache
def positive_coefficients(expr):
    """Clear powers of k, k+y after B=k+1/k, t=1/(k+y), k=1+x."""
    divisor, f = s.Poly(expr, B, t, domain="QQ").clear_denoms(convert=True)
    assert divisor > 0
    if f.is_zero:
        return 0, 0, 0, 0
    m, n = f.degree(B), f.degree(t)
    k = 1+x
    # Keep the expansion in integer polynomial arithmetic.
    X, Y = s.Poly(k, x, y), s.Poly(y, x, y)
    a = sum(c*(1+X**2)**i*X**(m-i)*(X+Y)**(n-j) for (i, j), c in f.terms())
    assert a.domain == s.ZZ
    assert a.terms() and min(a.coeffs()) > 0, (expr, a)
    return len(a.terms()), a.total_degree(), int(max(a.coeffs())), int(a.eval({x: 2, y: 3}))


def sign(section, expr):
    trace.setdefault(section, [])
    # Every denominator is a positive monomial in B,t, up to a rational factor.
    num, den = s.fraction(s.cancel(expr))
    D = s.Poly(den, B, t)
    assert len(D.terms()) == 1 and D.LC() > 0, (num, den)
    terms, degree, biggest, value = positive_coefficients(num)
    zeros[section] += terms == 0
    trace[section].append(value)
    counts[section] += 1
    totals[section] += terms
    degrees[section] = max(degrees[section], degree)
    maxcoeff[section] = max(maxcoeff[section], biggest)


def terminal():
    # Rows A_j represent N times the projected comparison on a path of order j.
    for j in (1, 2, 3):
        Y = P[j-1]

        def F(U):
            H, J, R = M*U
            beta = B*(H-J)-2*R
            return (N*H-B*beta)*dot(Y, P[0])+beta*dot(Y, P[1])

        for i in (0, 1, 2):
            sign("terminal base", F(P[i])-N*dot(Y, P[i+1]))
        for a, b in ((1, 1), (1, 2), (2, 2)):
            pair = multiply(P[a], P[b])
            sign("terminal base", F(pair)-N*dot(Y, P[1+a+b]))
            for T in rays:
                R = multiply(P[2], T) if a == 2 else T
                sign("terminal merge", F(multiply(R, pair-P[a+b])))
    U = P[0]
    for i in range(1, 4):
        U = multiply(U, P[2])
        if i >= 2:
            H, J, R = M*U
            sign("short double arms", B*(H-J)-2*R)


def two_steps(mutate):
    # Both admissible moves with a leaf left behind, and the all-two case.
    cube = multiply(P[2], multiply(P[2], P[2]))
    lo, hi = 2/B, B/2
    for C, U in ((L, P[1]), (1/t, P[1]), (1/t, cube)):
        for T in rays:
            h, p, q = multiply(U, T)
            for eta in (0, 1/B):
                def pair(z):
                    a, b = C*z-1, C-z
                    W = a*p+b*q
                    f = a*h-(2*B*eta-z/t)*W+eta*(B**2-4)*q
                    g = b*h-(4*eta-1/t)*W-eta*(B**2-4)*p
                    return f, g
                left, right = pair(lo), pair(hi)
                mid = pair((lo+hi)/2)
                assert s.cancel(2*mid[1]-left[1]-right[1]) == 0
                center = 2*mid[0]-(left[0]+right[0])/2
                if mutate:
                    center = -center
                for u in (left[0], center, right[0], left[1], right[1]):
                    sign("two edges", u)


EXPECTED = {
    "terminal base": (18, 352, 15, 7, "fbfb4f336f6841c5"),
    "terminal merge": (27, 1312, 17, 0, "dbc7a46bde07907e"),
    "short double arms": (2, 82, 11, 0, "888cb6102361d265"),
    "two edges": (90, 2957, 14, 0, "412ae0ff81aaf4d3"),
}


def fingerprint(values):
    import hashlib
    return hashlib.sha256(repr(values).encode()).hexdigest()[:16]


def identities():
    assert (K*M-M.T*K).is_zero_matrix
    assert (M**3-(1+B*t)*M-2*t*s.eye(3)).applyfunc(s.expand).is_zero_matrix
    # The direct two-colour count for a component is at least its parity weight.
    for j in range(1, 10):
        vals = [2**a*2**a+2**(2*j-2*a) for a in range(j+1)]
        assert min(vals) == 2**j*(2 if j % 2 == 0 else s.Rational(5, 2))
    assert positive_coefficients(B-2*t)[0] > 0


def main(args):
    identities()
    if "--base" in args:
        print("path recurrence, two-colour control and first sign passed")
        return
    terminal()
    two_steps("--mutate" in args)
    # Named coverage: tests, nonzero coefficients, maximum degree, identically zero entries per named table,
    # and a fingerprint of every tested polynomial (its value at x=2, y=3, in order).
    got = {k: (counts[k], totals[k], degrees[k], zeros[k], fingerprint(trace[k])) for k in counts}
    assert got == EXPECTED, got
    for label in counts:
        print(label, "tests", counts[label], "terms", totals[label],
              "degree", degrees[label], "max", maxcoeff[label])
    print("polynomial comparisons passed", sum(counts.values()))


if __name__ == "__main__":
    main(sys.argv[1:])
