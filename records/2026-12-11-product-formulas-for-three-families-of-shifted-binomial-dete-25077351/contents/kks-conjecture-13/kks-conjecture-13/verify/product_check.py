"""Exact comparison of the factorial evaluation with the three gamma products."""
from collections import Counter
from fractions import Fraction
from math import factorial, prod
import sympy as sp

n = sp.Symbol("n", integer=True, positive=True)


def factorial_ratio(left, right):
    """Cancel factorials with the same linear coefficient using (j+1)!."""
    slopes = {slope for slope, _ in left} | {slope for slope, _ in right}
    answer = sp.Integer(1)
    for slope in slopes:
        offsets = {offset for s, offset in left if s == slope}
        offsets |= {offset for s, offset in right if s == slope}
        assert sum(left[(slope, b)] - right[(slope, b)] for b in offsets) == 0
        lower = min(offsets)
        for b in offsets:
            answer *= sp.sympify(sp.prod(slope * n + j for j in range(lower + 1, b + 1))) ** (
                left[(slope, b)] - right[(slope, b)]
            )
    return answer


def certify_three_step(a):
    # Terms are (coefficient of n, offset).
    lhs = Counter((1,j) for j in range(3))
    lhs.update((4,j) for j in range(-1,11))
    lhs[(1,1-a)] += 1
    lhs_den = Counter((3,j) for j in range(-1,8))
    lhs_den.update((3,3*j+a) for j in range(3))
    lhs_den.update((4,1-a+3*j) for j in range(4))
    rhs = Counter()
    rhs_den = Counter()
    for h in range(1,4):
        # Xi(n+3)/Xi(n)
        rhs.update([(1,h-1),(4,4*h-4),(4,4*h-3)])
        rhs_den.update([(3,3*h-3),(3,3*h-3),(3,3*h-2)])
        # D(n+3,0,a)/D(n,0,a), integer factorials
        rhs[(4,4*h-4+2*a)] += 1
        rhs_den[(3,3*h-3+a+(a==2))] += 1

    v = 1 + (1,0,2)[a]
    w = 2 + 2*a
    # Triplication formula for the three remaining numerator/denominator Gamma factors.
    rhs[(1,v-1)] += 1
    rhs_den[(4,w-1)] += 1
    rhs_power_of_three = 3 - 3*(a==1) + 3*n + w-v+3
    lhs_power_of_three = 3*n+3
    assert sp.factor(
        64 * sp.Integer(3)**(lhs_power_of_three-rhs_power_of_three)
        * factorial_ratio(lhs+rhs_den,rhs+lhs_den)
        * (4*n+w+1)*(4*n+w+2)*(4*n+w+5)
    ) == 1

    for x in range(1,4):
        signed_magnitude, expected = base_check(x, a)
        assert signed_magnitude == expected


def base_check(x, a):
    N = x-a
    allowed = list(range((N-1) % 3, N, 3))
    sign = (-1)**(sum(allowed)+3*x*(x-1)//2+a*x)
    correction = 4**(0 in allowed) * 8**sum(allowed)
    b = Fraction(3**(x*(x-1)//2) * prod(
        factorial(i)*factorial(3*x-1+i) for i in range(x)
    ),prod(factorial(3*j+a)*factorial(4*x-2-3*j-a) for j in range(x)))

    xi = prod(Fraction(3*factorial(i-1)*factorial(4*i-4)*factorial(4*i-3),
                       2*factorial(3*i-3)**2*factorial(3*i-2)) for i in range(2,x+1))
    base = 2 * prod(Fraction(2)**(i-1-a) * Fraction(
        factorial(4*i-4+2*a), 3**(a==1)*factorial(3*i-3+a+(a==2))
    ) * Fraction(3**(i-(a==0)),prod(i+(1,0,2)[a]+3*j for j in range(i-(a==0))))
                   for i in range(1,x+1))
    target_sign = (-1)**((x+(0,2,1)[a])//3)
    mu_ratio = Fraction(2**((x-a)%3==1),2**(a==2))
    return sign*correction*b,target_sign*mu_ratio*xi*base


if __name__ == "__main__":
    for a in range(3):
        certify_three_step(a)
        print(f"Residue {a}: exact three-step quotient and three base values agree.")
