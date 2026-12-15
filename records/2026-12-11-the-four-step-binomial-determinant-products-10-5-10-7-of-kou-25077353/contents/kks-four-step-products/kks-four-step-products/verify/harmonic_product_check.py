"""Exact product comparison for the harmonic proof of equations (10.5)-(10.9) of Koutschan,
Krattenthaler and Schlosser (arXiv:2401.08481v1).

1. Twenty symbolic identities (five families, four residue classes of r modulo 4): the ratio
   T(n+4)/T(n) of the harmonic evaluation, encoded from (C1)-(C3) of the paper, divided by the
   ratio of the product printed in the source, is normalised with the gamma recurrence and
   Gauss's multiplication formula; every exponent must vanish identically in t (t >= 2).
2. The encoded ratio is compared exactly with T(n+4)/T(n) computed from the Gram formula (H1),
   for 2 <= t <= 12.
3. Base values: T(n), the direct determinant and the printed product agree for 1 <= n <= 16.
4. The Gram formula (H1) against direct Gram determinants for L < 48.
5. The thirteen companion evaluations against direct determinants for 1 <= n <= 16.

Every printed line follows assertions that can fail. The program does not check the proofs
of (K1), of the projection link or of (H1). Requires SymPy.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import comb, factorial, gcd, lcm, prod

from sympy import Integer, Rational, Symbol, expand, factorint

from four_step_compression_check import basis, gram_matrix, original

t = Symbol("t", integer=True)

# The case labeled 7 uses G_{5,2,5,1}(n), the core at size n+1 of (10.7).
# Entries are (alpha, beta, gamma, delta), the offset in r=n-offset,
# the largest-Z form's P exponent, the Q exponent, and the prefactor scale.
CASES = {
    5: ((0, 2, 3, -1), 1, 1, 0, 1),
    6: ((1, 3, 6, 0), 2, 2, 0, 1),
    7: ((5, 2, 5, 1), 3, 1, 1, 1),
    8: ((3, 0, 3, 3), 5, 2, 1, 2),
    9: ((2, 1, 2, 0), 2, 0, 1, 1),
}


def target_term(case, i):
    """Scalar, linear factors, and gamma arguments for the ith source factor."""
    if case == 5:
        return (1, (2*i-1, 4*i-3, 4*i-1), (i, i+1, i+2, 3*i-1),
                6*i, 5*i-1, i+3, 5*i+3)
    if case == 6:
        return (8, (2*i-1, 2*i+1, 2*i+1, 4*i-1, 4*i+1), (i+1, i+2, i+3, i+4),
                6*i+2, 5*i+2, i+2, 5*i+6)
    if case == 7:
        return (Fraction(1, 8), (3*i-2,), (), 6*i-5, 5*i-4, i, 5*i)
    if case == 8:
        return (1, (), (), 6*i-1, 5*i, i+3, 5*i-1)
    assert case == 9
    return (Fraction(1, 2), (), (2*i-1,), 6*i-1, 5*i-1, i+2, 5*i-2)


def target_product(case, n):
    size = n + int(case == 7)
    factors = []
    for i in range(1, size+1):
        scalar, numerator, denominator, g, h, a, b = target_term(case, i)
        length, remainder = divmod(b-a, 4)
        assert length >= 0 and remainder == 0
        factors.append(
            scalar * Fraction(prod(numerator)*factorial(g-1), prod(denominator)*factorial(h-1))
            / prod(Fraction(a+4*j, 4) for j in range(length))
        )
    return (2 if case in (7, 8) else 1) * prod(factors)


@cache
def pairs(N):
    return tuple(((N-3*c)//2, c) for c in range(N//3+1) if (N-3*c) % 2 == 0)


@cache
def fischer_volume(N, p, eta):
    if N < 0:
        return 1
    total = N + 3*eta
    result = 1
    for k in range(total//3+1):
        for j in range(k+eta, (total-k-eta)//2+1):
            triple = (total-j-k, j, k)
            orbit = 6 // prod(factorial(v) for v in Counter(triple).values())
            result *= orbit * prod(factorial(2*v+p) for v in triple)
    return result


def harmonic_volume(L, eta):
    p = L % 2
    N = (L-3*p-6*eta)//2
    support = pairs(N)
    radial = prod((2*j*(2*L-2*j+1))**len(pairs(N-j)) for j in range(1, N+1))
    scaling = sum(4*p+8*b+8*c+10*eta for b, c in support)
    return Fraction(
        fischer_volume(N, p, eta) * 2**scaling,
        fischer_volume(N-1, p, eta) * (2**L*factorial(L))**len(support) * radial,
    )


def harmonic_product(case, n):
    (a, beta, gamma, _), offset, s, eta, prefactor = CASES[case]
    r = n - offset
    L = 3*r + 4*s + 6*eta
    E = range(r, -1, -4)
    q = gamma-a
    vandermonde = 2**(beta*n+3*comb(n, 2)) * prod(
        Fraction(factorial(j)*factorial(4*j+a+q), factorial(j+q)*factorial(4*j+a))
        for j in range(n)
    )
    return (
        prefactor * 6**len(E) * vandermonde
        / (harmonic_volume(L, eta) * prod(comb(2*L, e) for e in E))
    )


def verify_base_values():
    for case, (parameters, _, _, _, _) in CASES.items():
        for n in range(1, 17):
            assert harmonic_product(case, n) == original(n, *parameters) == target_product(case, n), (case, n)
    assert original(1, 1, 1, 0, -2) == -2


def verify_companions():
    companions = [
        ((0, 1, -2, -4), 8, Fraction(3, 2), -1, {}),
        ((1, 3, -2, -8), 8, -672, -1, {1: -24, 2: 1624}),
        ((5, 4, 3, -5), 8, 63, 0, {1: -126}),
        ((6, 6, 3, -9), 8, Fraction(1002001, 4), 0, {1: 3003}),
        ((9, 5, 8, -2), 8, Fraction(-5, 8), 1, {}),
        ((4, 2, 3, -1), 8, Fraction(1, 2), 0, {}),
        ((8, 3, 8, 2), 8, Fraction(1, 2), 1, {}),
        ((2, 3, 0, -6), 7, -49, 0, {1: 21}),
        ((6, 4, 5, -3), 7, Fraction(-7, 2), 1, {}),
        ((7, 6, 5, -7), 7, Fraction(-5577, 4), 1, {1: -1716}),
        ((5, 2, 5, 1), 7, Fraction(-1, 2), 1, {}),
        ((7, 4, 7, -1), 9, Fraction(1, 2), 1, {}),
        ((3, 3, 2, -4), 9, -10, 0, {}),
    ]
    for parameters, case, factor, shift, exceptions in companions:
        for n in range(1, 17):
            size = n + shift
            if case == 7:
                value = -2 * target_product(7, size-1)
            else:
                value = target_product(case, size)
            assert original(n, *parameters) == exceptions.get(n, factor*value), (parameters, n)


def verify_gram_volumes():
    for L in range(48):
        for eta in (0, 1):
            p = L % 2
            exponents = [p+2*c for b, c in pairs((L-3*p-6*eta)//2)]
            direct = gram_matrix(basis(2*L, exponents, eta), 2*L).det(method="domain-ge")
            assert direct == harmonic_volume(L, eta), (L, eta)


@cache
def integer_factors(n):
    assert n > 0
    return factorint(n)


def h(N):
    quotient, residue = divmod(N, 6)
    return quotient + int(residue != 1)


class FactorProduct:
    """Normalize a symbolic product by the gamma recurrence and Gauss formula."""

    def __init__(self):
        self.factors = defaultdict(int)

    def number(self, value, power=1):
        numerator, denominator = Rational(value).as_numer_denom()
        for prime, count in integer_factors(int(numerator)).items():
            self.factors["prime", prime] += power*count
        for prime, count in integer_factors(int(denominator)).items():
            self.factors["prime", prime] -= power*count

    def linear(self, expr, power=1):
        expr = expand(expr)
        slope, intercept = expr.coeff(t), expr.subs(t, 0)
        if slope == 0:
            self.number(intercept, power)
            return
        denominator = lcm(int(slope.q), int(intercept.q))
        a, b = int(slope*denominator), int(intercept*denominator)
        common = gcd(a, b)
        assert a > 0 and 2*a+b > 0, (a, b)
        self.number(Rational(common, denominator), power)
        self.factors["linear", a//common, b//common] += power

    def gamma(self, expr, power=1):
        expr = expand(expr)
        slope = int(expr.coeff(t))
        intercept = expr.subs(t, 0)
        assert expr.coeff(t) == slope and slope > 0
        self.factors["2pi",] += power*Rational(1-slope, 2)
        self.number(slope, power*(expr-Rational(1, 2)))
        for j in range(slope):
            offset = (intercept+j)/slope
            shift = offset.floor()-1
            remainder = offset-shift
            self.factors["gamma", remainder] += power
            for i in range(max(0, shift)):
                self.linear(t+remainder+i, power)
            for i in range(min(0, shift), 0):
                self.linear(t+remainder+i, -power)

    def fact(self, expr, power=1):
        self.gamma(expr+1, power)

    def fact_ratio(self, expr, step, power=1):
        for i in range(1, step+1):
            self.linear(expr+i, power)

    def residual(self):
        return {key: exponent for key, power in self.factors.items() if (exponent := expand(power)) != 0}


class NumericProduct:
    """The same interface as FactorProduct, evaluated exactly at an integer value of t.

    Only the calls used by harmonic_step are supported: every argument must then be an
    integer (or, for linear factors and scalars, a rational number).
    """

    def __init__(self):
        self.value = Fraction(1)

    @staticmethod
    def _fraction(value):
        value = Rational(value)
        return Fraction(int(value.p), int(value.q))

    @staticmethod
    def _integer(value):
        value = Rational(value)
        assert value.q == 1, value
        return int(value.p)

    def number(self, value, power=1):
        self.value *= self._fraction(value) ** self._integer(power)

    def linear(self, expr, power=1):
        self.value *= self._fraction(expr) ** self._integer(power)

    def fact(self, expr, power=1):
        argument = self._integer(expr)
        assert argument >= 0, argument
        self.value *= Fraction(factorial(argument)) ** self._integer(power)

    def fact_ratio(self, expr, step, power=1):
        for i in range(1, step+1):
            self.linear(expr+i, power)


def harmonic_step(factors, case, rho, tt, mutate=False):
    """Factors of T(n+4)/T(n) from (C1)-(C3) of the paper, for r = 4*tt + rho.

    T(n) is the value harmonic_product(case, n) given by the Gram formula (H1).
    With tt the symbol t the factors are recorded symbolically; with tt an integer
    (and a NumericProduct) they are evaluated exactly.
    """
    (a, beta, gamma, _), offset, s, eta, _ = CASES[case]
    q = gamma-a
    r = 4*tt+rho
    p = rho % 2
    n = r+offset
    N = (3*r+4*s-3*p)/2
    N0, remainder = divmod(3*rho+4*s-3*p, 2)
    assert remainder == 0
    M = N+3*eta
    L = 3*r+4*s+6*eta
    D = 2*L
    m = tt+1

    # Projection and Vandermonde prefactor.
    factors.number(6)
    factors.number(2, 4*beta+12*n+18)
    for j in range(4):
        factors.fact_ratio(n+j, q, -1)
        factors.fact_ratio(4*(n+j)+a, q)

    # Reciprocal of the step of the binomial normalizations.
    factors.fact(D+24, -1)
    factors.fact(r+4)
    factors.fact(D+24-r-4)
    factors.fact_ratio(D, 24, -m)
    for j in range(6):
        factors.fact(D-r+4*m+4*j)
        factors.fact(D-r+4*j, -1)

    # Reciprocal of the step of F_N/F_(N-1).
    factors.number(6, -1)
    for j in (4, 8, 12):
        factors.fact(2*(M-eta)+p+j, -1)
    if (N0+3*eta) % 2 == 0:
        factors.fact_ratio(M+p, 6, 2*eta-1)
    if N0 % 3 == 0:
        factors.fact_ratio(2*M/3+p, 4, -1)
    if N0 % 3 == 1:
        factors.fact_ratio(2*(M-1)/3+p, 4)

    # Binary normalization and the pullback scalar with the new largest exponent.
    factors.number(2, L+12*(m+1))
    factors.fact(L+12)
    factors.fact_ratio(L, 12, m)
    c = (r-p)/2+2
    factors.number(2, -24*m-4*p-8*s-8*c-10*eta)

    # Two parts of the radial step, grouping the odd factors into two factorials.
    factors.number(2, N+5)
    factors.fact(N+6)
    if not mutate:                      # the mutation test drops this one factor
        factors.linear(N+5, -1)
    factors.linear(2*N+6*p+12*eta+3)
    factors.fact(2*L, -1)
    factors.fact(N+3*p+6*eta, -1)
    factors.number(2, N)
    factors.fact(2*N+6*p+12*eta)
    factors.fact(L)
    for j in range(12):
        factors.linear(2*L+2*j+1, tt+h(N0+j-6))


def source_step(factors, case, rho, tt):
    """Divide by the four new factors of the product printed in the source."""
    _, offset, _, _, _ = CASES[case]
    n = 4*tt+rho+offset
    for j in range(1, 5):
        scalar, numerator, denominator, g, h_arg, aa, bb = target_term(case, n+j+int(case == 7))
        factors.number(scalar, -1)
        for linear in numerator:
            factors.linear(linear, -1)
        for linear in denominator:
            factors.linear(linear)
        factors.gamma(g, -1)
        factors.gamma(h_arg)
        factors.gamma(aa/4, -1)
        factors.gamma(bb/4)


def step_comparison(case, rho, mutate=False):
    """Return the factors of (harmonic step)/(source step) after normalization."""
    factors = FactorProduct()
    harmonic_step(factors, case, rho, t, mutate)
    source_step(factors, case, rho, t)
    return factors.residual()


def verify_step_encoding(t_max=12):
    """Tie the symbolic harmonic step to the Gram formula (H1).

    For every case, residue class and 2 <= t <= t_max, the factors recorded by
    harmonic_step, evaluated exactly at that t, must equal T(n+4)/T(n) computed from
    harmonic_product, which implements (K1), the projection link and (H1) directly.
    """
    count = 0
    for case, (_, offset, _, _, _) in CASES.items():
        for rho in range(4):
            for value in range(2, t_max+1):
                n = 4*value+rho+offset
                expected = harmonic_product(case, n+4) / harmonic_product(case, n)
                numeric = NumericProduct()
                harmonic_step(numeric, case, rho, Integer(value))
                assert numeric.value == expected, (case, rho, value)
                mutated = NumericProduct()
                harmonic_step(mutated, case, rho, Integer(value), mutate=True)
                assert mutated.value != expected, (case, rho, value)
                count += 1
    return count


if __name__ == "__main__":
    for case in CASES:
        for rho in range(4):
            residual = step_comparison(case, rho)
            assert not residual, (case, rho, residual)
            assert step_comparison(case, rho, mutate=True), (case, rho)
    print("20 symbolic product-ratio identities (and 20 mutated ones rejected)")
    count = verify_step_encoding()
    print(f"{count} exact comparisons of the encoded harmonic step with the Gram formula (H1), 2 <= t <= 12")
    verify_base_values()
    print("80 direct base comparisons and the size-one case of (10.7)")
    verify_gram_volumes()
    print("96 direct Gram volume comparisons")
    verify_companions()
    print("208 direct comparisons for the thirteen companion evaluations")
