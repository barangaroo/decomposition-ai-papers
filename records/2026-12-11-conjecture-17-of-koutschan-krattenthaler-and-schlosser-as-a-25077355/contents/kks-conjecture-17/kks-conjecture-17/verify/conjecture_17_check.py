"""Checks for the derivation of Conjecture 17 of Koutschan, Krattenthaler and Schlosser
(arXiv:2401.08481v1) from the cofactor recurrences of their Theorem 15.

1. The three coefficients of relation (3) of the paper at m = n + 1 equal the coefficients of
   the conjectured recurrence, as polynomials in n and x.
2. The three initial polynomials, symbolically, from the determinants in (8.10); and the
   determinants in (8.10) against the values predicted by the recurrence for 1 <= n <= 16 at
   positive integer values of x where the prefactor is nonzero.
3. With --annc PATH (the file detx41/annc.m of the authors' electronic material, which is not
   distributed with this program): the j = 0 restrictions of the second and third operators
   are the two relations (2) of the paper.

It does not check that the authors' operators annihilate the cofactors for all sizes; that is
the content of the published proof of Theorem 15. Requires SymPy.
"""

import argparse
import re
from hashlib import sha256
from math import comb, factorial, prod
from pathlib import Path

from sympy import Matrix, Rational, binomial, cancel, expand, prod as symbolic_prod, symbols, sympify

m, j, x = symbols("m j x")
T = 3*x+22
U = T*m*(m-1)+(x+2)*(x+4)*(x+5)
V = 27*m**2+18*m*x+9*m+3*x**2+21*x+62
W = (
    27*m**4+27*m**3*x-27*m**3+9*m**2*x**2+27*m**2*x+120*m**2
    +m*x**3-3*m*x**2-49*m*x-126*m+3*x**3+33*x**2+114*x+120
)
G = (x+5-m)*(m+x+4)
H = (x+4-m)*(x+5-m)
J = (x+3-m)*(m+x+4)
INITIAL = (
    sympify(1),
    (3*x**2+31*x+60)/3,
    (9*x**4+234*x**3+2061*x**2+6956*x+7680)/9,
)


def source_coefficients(n, parameter):
    a = parameter
    return (
        2*(18*n**2+9*n*a+72*n-3*a**2-3*a+49),
        -(
            135*n**4+108*n**3*a+810*n**3-54*n**2*a**2+108*n**2*a+1395*n**2
            -52*n*a**3-510*n*a**2-1100*n*a+120*n-9*a**4-152*a**3
            -855*a**2-1780*a-1020
        ),
        6*(n+1)*(n-a-2)*(n+a+2)*(3*n+a+3)*(3*n+a+5)*(3*n+a+7),
    )


def check_elimination():
    assert expand(H.subs(m,m+1)*G-J*H) == 0
    calculated = (
        V.subs(m,m+1)-9*J,
        3*J*V-6*T*H.subs(m,m+1)-2*W.subs(m,m+1),
        -6*J*W+18*U*H.subs(m,m+1),
    )
    assert all(expand(a-b) == 0 for a,b in zip(calculated,source_coefficients(m-1,x)))
    print("All three coefficients agree as polynomial identities.")


def prefactor(n, parameter):
    return (
        2*6**comb(n,2) * prod(Rational(factorial(i),factorial(2*i+3)) for i in range(n))
        * (parameter+2)*(parameter+3)
        * prod(symbolic_prod(parameter+3*i+1+k for k in range(n-i)) for i in range(n))
    )


def determinant(n, parameter, choose):
    return Matrix(n,n,lambda i,j: (
        4**i*choose(parameter+i+2*j+3,2*j+3) + choose(parameter-i+2*j+3,2*j+3)
    )).det(method="domain-ge")


def integer_binomial(top, k):
    top = int(top)
    if top < 0:
        return (-1)**k * comb(k-top-1,k)
    return comb(top,k) if top >= k else 0


def check_determinants():
    for n, expected in enumerate(INITIAL,1):
        actual = determinant(n,x,lambda a,b: expand(binomial(a,b).expand(func=True)))
        assert cancel(actual-prefactor(n,x)*expected) == 0
    parameters = (1,2,3,5,8,12)
    count = 0
    for value in parameters:
        polynomials = [p.subs(x,value) for p in INITIAL]
        for n in range(1,14):
            a,b,c = source_coefficients(n,value)
            polynomials.append((a*polynomials[-1]+b*polynomials[-2]+c*polynomials[-3])/3)
        for n, p in enumerate(polynomials,1):
            assert prefactor(n,value) != 0, (n,value)
            assert determinant(n,value,integer_binomial) == prefactor(n,value)*p, (n,value)
            count += 1
    print(f"Three symbolic initial values and {count} direct specialization checks with nonzero prefactor.")


def check_source_operators(path):
    source = path.read_bytes()
    assert sha256(source).hexdigest() == "4ec416668e4b764e43bae80bf64f2b64b3dbe7af55f5343ca373d75e7f733e76"
    ops = []
    for block in source.decode().split("OrePolynomial[")[1:]:
        data = block.split("OreAlgebraObject",1)[0]
        operator = {}
        for coefficient, row, column in re.findall(r"\{\s*([^{}]+?),\s*\{(\d+),\s*(\d+)\}\s*\}",data):
            coefficient = sympify(coefficient.replace("^","**"), locals={"n":m,"j":j,"x":x})
            operator[int(row),int(column)] = coefficient.subs(j,0)
        ops.append(operator)
    K = (x+2)*(2*x+3)
    expected = (
        (
            27*(x+3)**2,
            {(1,1):2*m*(2*m+1)*K,(1,0):6*m*(2*m+1)*T,(0,1):-3*K*G,(0,0):9*U},
        ),
        (
            162*(m+1)*(x+3)**2*K,
            {(2,0):6*m*(m+1)*(2*m+1)*(2*m+3),(1,0):m*(2*m+1)*V,(0,1):-K*H,(0,0):W},
        ),
    )
    assert len(ops) == 3
    for operator, (scale, coefficients) in zip(ops[1:],expected):
        assert operator.keys() == coefficients.keys()
        assert all(expand(operator[shift]-scale*expression) == 0 for shift,expression in coefficients.items())
    print("Both j=0 restrictions match the published cofactor equations exactly.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("FAILED: run without -O; the checks are assert statements")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--annc",type=Path,help="detx41/annc.m from the authors' archive")
    args = parser.parse_args()
    check_elimination()
    check_determinants()
    if args.annc:
        check_source_operators(args.annc)
