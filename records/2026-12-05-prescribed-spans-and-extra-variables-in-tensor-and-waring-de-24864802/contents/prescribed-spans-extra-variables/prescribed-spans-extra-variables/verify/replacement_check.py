"""Exact checks of three finite identities used in the paper (standard library, exact rationals).

1. Line replacement (proof of Proposition 2 and Theorems 4-6): for d = 2..10 and the d+1
   nodes s = 1, -1, 2, -2, ... (first d+1 of them), the binary powers (a + s z)^d are a basis of
   the binary degree-d tensor space and a^d has all d+1 coefficients nonzero in that basis.
   The explicit cubic identity a^3 = 2/3((a+z)^3+(a-z)^3) - 1/6((a+2z)^3+(a-2z)^3) is checked
   coefficientwise.
2. Chord polynomial (proof of Theorem 3): for d = 2..10 and weight pairs (w1, w2) in a fixed
   list, g(t) = w1(-t)^d + w2(1-t)^d is nonconstant with a root different from 0 and 1;
   when w1 + w2 != 0 it is squarefree of degree d (d distinct roots), as used in Theorem 4.
3. Collinear deletion (remark after Theorem 3): for k distinct nodes s_1..s_k, 2 <= k <= d, with
   nonzero weights, sum_i w_i (s_i - t)^d is a nonconstant polynomial in t (checked on a grid).
Every printed line follows passing assertions; any failure raises AssertionError.
"""
from fractions import Fraction as Fr
from itertools import product
from math import comb


def solve(m, b):
    n = len(m)
    a = [row[:] + [b[i]] for i, row in enumerate(m)]
    for c in range(n):
        p = next(r for r in range(c, n) if a[r][c] != 0)
        a[c], a[p] = a[p], a[c]
        for r in range(n):
            if r != c and a[r][c] != 0:
                f = a[r][c] / a[c][c]
                a[r] = [x - f * y for x, y in zip(a[r], a[c])]
    return [a[i][n] / a[i][i] for i in range(n)]


def det(m):
    m = [row[:] for row in m]
    n, s = len(m), Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if m[r][c] != 0), None)
        if p is None:
            return Fr(0)
        if p != c:
            m[c], m[p] = m[p], m[c]
            s = -s
        s *= m[c][c]
        for r in range(c + 1, n):
            f = m[r][c] / m[c][c]
            m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return s


def poly_mul(p, q):
    out = [Fr(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return out


def poly_pow(p, d):
    out = [Fr(1)]
    for _ in range(d):
        out = poly_mul(out, p)
    return out


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def poly_mod(a, b):
    a, b = trim(a), trim(b)
    while len(a) >= len(b) and a:
        f = a[-1] / b[-1]
        sh = len(a) - len(b)
        a = trim([x - (f * b[i - sh] if i >= sh else 0) for i, x in enumerate(a)])
    return a


def poly_gcd(a, b):
    a, b = trim(a), trim(b)
    while b:
        a, b = b, poly_mod(a, b)
    return [x / a[-1] for x in a]


def deriv(p):
    return [i * p[i] for i in range(1, len(p))]


def evaluate(p, t):
    return sum(c * t ** i for i, c in enumerate(p))


def line_replacement():
    for d in range(2, 11):
        nodes = [s for k in range(1, d + 2) for s in (k, -k)][:d + 1]
        # coordinate k of (a + s z)^d in the binary symmetric basis a^(d-k) z^k: comb(d,k) s^k
        cols = [[Fr(comb(d, k) * s ** k) for k in range(d + 1)] for s in nodes]
        mat = [[cols[j][k] for j in range(d + 1)] for k in range(d + 1)]
        assert det(mat) != 0
        target = [Fr(1)] + [Fr(0)] * d  # a^d
        coeff = solve(mat, target)
        assert all(c != 0 for c in coeff), (d, coeff)
        for k in range(d + 1):
            assert sum(coeff[j] * cols[j][k] for j in range(d + 1)) == target[k]
    w = {1: Fr(2, 3), -1: Fr(2, 3), 2: Fr(-1, 6), -2: Fr(-1, 6)}
    for k in range(4):
        assert sum(c * comb(3, k) * s ** k for s, c in w.items()) == (1 if k == 0 else 0)
    print("line replacement: d = 2..10 bases with all coefficients nonzero; cubic identity holds")


def chord():
    weights = [(1, 1), (1, 2), (1, -1), (2, -1), (3, 5), (1, -2), (Fr(1, 3), Fr(-1, 3))]
    for d, (w1, w2) in product(range(2, 11), weights):
        g = [w1 * c for c in poly_pow([Fr(0), Fr(-1)], d)]
        h = [w2 * c for c in poly_pow([Fr(1), Fr(-1)], d)]
        g = trim([x + y for x, y in zip(g, h)])
        assert len(g) >= 2, (d, w1, w2)
        assert evaluate(g, 0) != 0 and evaluate(g, 1) != 0
        if w1 + w2 != 0:
            assert len(g) == d + 1
            assert len(poly_gcd(g, deriv(g))) == 1, (d, w1, w2)  # squarefree: d distinct roots
        else:
            assert len(g) == d  # degree d - 1 >= 1
    print("chord polynomial: nonconstant, roots avoid 0 and 1, squarefree of degree d when w1+w2 != 0")


def collinear():
    for d in range(2, 9):
        for k in range(2, d + 1):
            nodes = list(range(1, k + 1))
            for wts in ([1] * k, [(-1) ** i for i in range(k)], list(range(1, k + 1))):
                p = [Fr(0)] * (d + 1)
                for s, wv in zip(nodes, wts):
                    q = poly_pow([Fr(s), Fr(-1)], d)
                    p = [x + wv * y for x, y in zip(p, q)]
                assert len(trim(p)) >= 2, (d, k, wts)
    print("collinear deletion: weighted sums of (s_i - t)^d nonconstant for 2 <= k <= d <= 8")


if __name__ == "__main__":
    line_replacement()
    chord()
    collinear()
