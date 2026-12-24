"""The rank lower bound can fail on a cut outside the requested family.

Standard library, Python 3.9+. Run with python3 -B -I outside.py.

One label with 251 symbols is shared by parties 1 and 2; party 3 carries no label.
The requested family is {12|3}, so L = 1 and N = 251. Take ell = 877, b = 1, q = 251
and epsilon = 1/(2 sqrt(251)), the upper endpoint of interval (2). The unrequested
cut 13|2 has target I_251 and ceil(rho n) = 251. We build an exact feasible
approximation whose flattening on that cut has rank 250.

Construction. B is integral with diagonal A = 901, superdiagonal (-30, -1, ..., -1)
and, in rows 3..n, entries x[i], y[i] in the first two columns. Each nontrivial
permutation in the expansion of det B crosses 2 -> 3, so
  det B = A^n + y[2] A^(n-2) + sum_{j=3}^{n-1} (30 x[j] + y[j]) A^(n-j) + 30 x[n].
Centered base-A digits make det B = ell^(n+1), with x[n] = 18 reserved. Adding
30 ell^(n+1) to x[n] and subtracting ell^(n+1) from y[n-1] changes the determinant by
ell^(n+1) (30^2 - A) = -ell^(n+1), giving the matrix B' with det B' = 0. Both
determinants are recomputed below by exact elimination.
Then Z = B'/ell, G = (B - B')/ell and E = I - B/ell give I = Z + G + E.
"""
from fractions import Fraction
from math import isqrt

if not __debug__:
    raise SystemExit("Verification requires assertions. Rerun without -O.")

n, ell, b, q = 251, 877, 1, 251
assert n == q and all(ell % i for i in range(2, isqrt(ell) + 1))   # ell is prime
rho = Fraction(q, b + q)
assert n - 1 < rho * n < n                                           # ceil(rho n) = n
# Interval (2) with N = n, L = 1, d = gcd(b, q) = 1: (ell^2 - 1)^(-1/2) <= eps = 1/(2 sqrt(n)).
assert 4 * n * 1 <= ell ** 2 - 1

A = 901
T, rem = divmod(ell ** (n + 1) - A ** n - 540, A)
assert not rem
x, y = {n: 18}, {}
for j in range(n - 1, 2, -1):
    T, digit = divmod(T + 450, A)
    x[j], y[j] = divmod(digit - 450 + 15, 30)
    y[j] -= 15
y[2] = T
assert T == -47

B = [[0] * n for _ in range(n)]
for i in range(n):
    B[i][i] = A
    if i < n - 1:
        B[i][i + 1] = -30 if i == 0 else -1
    if i >= 2:
        B[i][0], B[i][1] = x[i + 1], y[i]
Bp = [row[:] for row in B]
Bp[-1][0] += 30 * ell ** (q + b)
Bp[-1][1] -= ell ** (q + b)

# Feasibility: ell^b Z = B' integral; G = (B - B')/ell has entries in ell^q Z;
# ||E||_F^2 = ||B - ell I||_F^2 / ell^2 <= eps^2 N = 1/4.
assert all((u - v) % ell ** (q + b) == 0 for r, s in zip(B, Bp) for u, v in zip(r, s))
cost = sum((v - ell * (i == j)) ** 2 for i, row in enumerate(B) for j, v in enumerate(row))
assert cost == 183886 and 4 * cost <= ell ** 2


def det(m):
    """Exact determinant of a matrix whose columns 1..n-1 form a lower triangular
    block with nonzero pivots on rows 0..n-2 (column 0 moved to the end)."""
    v = [Fraction(1)]
    piv = 1
    for i, row in enumerate(m[:-1]):
        assert not any(row[i + 2:]) and row[i + 1]
        piv *= row[i + 1]
        v.append(-sum(a * u for a, u in zip(row, v)) / row[i + 1])
        assert sum(a * u for a, u in zip(row, v)) == 0
    assert piv == 30   # the shifted minor of order n-1 is nonzero, so rank >= n-1
    return (-1) ** (n - 1) * piv * sum(a * u for a, u in zip(m[-1], v))


def det_gauss(m):
    """Independent exact determinant by fraction-free Bareiss elimination."""
    a = [row[:] for row in m]
    sign, prev = 1, 1
    for k in range(n - 1):
        if a[k][k] == 0:
            r = next((r for r in range(k + 1, n) if a[r][k]), None)
            if r is None:
                return 0
            a[k], a[r] = a[r], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * a[k][k] - a[i][k] * a[k][j]) // prev
        prev = a[k][k]
    return sign * a[-1][-1]


assert det(B) == ell ** (n + 1) == det_gauss(B)
assert det(Bp) == 0 == det_gauss(Bp)
# Mutation: without the change to y[n-1] the determinant does not vanish.
mutant = [row[:] for row in Bp]
mutant[-1][1] += ell ** (q + b)
assert det_gauss(mutant) != 0
print("Requested cut 12|3 has L = 1; unrequested cut 13|2 has n = N = 251.")
print("det B = 877^252, det(877 Z) = 0, shifted minor of order 250 equals 30.")
print("Squared Frobenius error", Fraction(cost, ell ** 2), "<= 1/4 = eps^2 N.")
print("rank Z = 250 < ceil(rho n) = 251: the bound fails outside the requested family.")
