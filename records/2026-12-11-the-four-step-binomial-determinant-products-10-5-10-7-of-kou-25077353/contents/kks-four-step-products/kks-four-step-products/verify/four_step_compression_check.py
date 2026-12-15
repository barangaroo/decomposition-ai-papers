"""Check the finite-difference reduction and four product corollaries."""

from fractions import Fraction
from math import comb, factorial, prod

from sympy import Matrix, Poly, Symbol, eye

from conjecture_21_check import binomial
from equation_10_7_check import conjectured_product


def original(n, alpha, beta, gamma, delta):
    return Matrix(n, n, lambda i, j: (
        Fraction(2) ** (i + beta) * binomial(i + 4*j + gamma, 4*j + alpha)
        + binomial(-i + 4*j + delta, 4*j + alpha)
    )).det(method="domain-ge")


def base_product(n, alpha, beta, q):
    return Fraction(2) ** (beta*n + 3*comb(n, 2)) * prod(
        Fraction(factorial(i)*factorial(4*i+alpha+q), factorial(i+q)*factorial(4*i+alpha))
        for i in range(n)
    )


def reduced_matrix(n, alpha, beta, gamma, delta):
    q = gamma - alpha
    ell = alpha - delta - 1
    assert alpha >= 0 and q >= 0 and ell >= 0
    m = min(n, max(0, (n+ell-alpha+3)//4))
    if n == 0 or m == 0:
        return eye(0)

    theta = [4*j+alpha+q+1 for j in range(n)]
    products = [prod(t+h for t in theta) for h in range(n)]
    factors = [
        [Fraction((-1)**(alpha+i)*comb(q+i, i)*comb(i+ell, 4*j+alpha))
         * Fraction(2) ** (-i-beta) if 4*j+alpha <= i+ell else Fraction()
         for i in range(n)]
        for j in range(m)
    ]
    rows = []
    for u in range(m):
        denominator = 4**(n-1)*factorial(u)*factorial(n-1-u)
        samples = [Fraction((-1)**u*value, (theta[u]+h)*denominator)
                   for h, value in enumerate(products)]
        deltas = []
        while samples:
            deltas.append(samples[0])
            samples = [b-a for a,b in zip(samples,samples[1:])]
        column_scale = comb(4*u+alpha+q, q)
        rows.append([sum(x*y for x,y in zip(deltas,column))/column_scale
                     for column in factors])
    return eye(m) + Matrix(rows)


def reduced(n, alpha, beta, gamma, delta):
    return base_product(n, alpha, beta, gamma-alpha) * reduced_matrix(
        n, alpha, beta, gamma, delta
    ).det(method="domain-ge")


def check_reduction():
    cases = [(0,2,3,-1), (1,3,6,0), (2,1,2,0), (1,1,1,-2),
             (3,-1,6,-3), (7,2,9,6), (2,0,6,-9)]
    sizes = range(21)
    for parameters in cases:
        for n in sizes:
            assert original(n,*parameters) == reduced(n,*parameters), (n,parameters)
    print(f"{len(cases)*len(sizes)} exact comparisons with the reduced determinant.")


def check_corollaries():
    cases = [
        ((2,3,0,-6),196,0,2,21),
        ((6,4,5,-3),14,1,1,None),
        ((7,6,5,-7),5577,1,2,-1716),
        ((5,2,5,1),2,1,1,None),
    ]
    products = {n:-conjectured_product(n)/4 for n in range(1,34)}
    for parameters, scale, shift, start, singleton in cases:
        for n in range(1,33):
            rhs = scale*products[n+shift] if n >= start else singleton
            assert original(n,*parameters) == rhs, (n,parameters)
    print("128 exact product comparisons for the four shifted determinants.")


def krawtchouk(degree, source, target):
    return sum(
        (-1)**i * comb(source,i) * comb(degree-source,target-i)
        for i in range(max(0,target-degree+source), min(source,target)+1)
    )


def check_krawtchouk():
    cases = [(0,2,3,-1), (1,3,6,0), (0,6,11,-1), (2,1,2,0),
             (0,1,0,-1), (2,0,2,-1), (5,-2,5,1), (3,3,5,2)]
    for a,b,c,d in cases:
        assert not (c-a)*(a-d-1)
        for n in range(1,23):
            q, ell = c-a, a-d-1
            degree = 6*n+q+ell-1
            exponents = list(range(n-1-a+ell,-1,-4))
            weight = (-1)**ell * Fraction(2)**(3-3*n-b)
            correction = eye(len(exponents)) + Matrix(len(exponents),len(exponents),
                lambda i,j: weight * krawtchouk(degree,exponents[i],exponents[j]))
            assert original(n,a,b,c,d) == base_product(n,a,b,q)*correction.det(), (a,b,c,d,n)
    print("176 exact comparisons with the Krawtchouk determinant.")


z = Symbol("z")
Z = Poly(z*(z**4-1), z)
P = Poly(1+14*z**4+z**8, z)
Q = Poly(1-33*z**4-33*z**8+z**12, z)


def basis(degree, exponents, eta):
    forms = []
    for e in exponents:
        power, remainder = divmod(degree-6*e-12*eta,8)
        assert remainder == 0 and power >= 0
        forms.append(Z**e * P**power * Q**eta)
    return forms


def gram_matrix(forms, degree):
    maps = [
        {k[0]: int(v) for k, v in form.terms() if v}
        for form in forms
    ]
    weights = [Fraction(1,comb(degree,k)) for k in range(degree+1)]
    inner = lambda i,j: sum(v*maps[j].get(k,0)*weights[k] for k,v in maps[i].items())
    return Matrix(len(forms),len(forms),inner)


def check_octahedral():
    cases = [(0,2,3,-1,0), (1,3,6,0,0), (0,6,11,-1,0), (2,1,2,0,1)]
    for a,b,c,d,eta in cases:
        for n in range(1,19):
            q, ell = c-a, a-d-1
            degree = 6*n+q+ell-1
            exponents = list(range(n-1-a+ell,-1,-4))
            gram = gram_matrix(basis(degree,exponents,eta),degree)
            scale = Fraction(6**len(exponents),prod(comb(degree,e) for e in exponents))
            assert original(n,a,b,c,d)*gram.det() == base_product(n,a,b,q)*scale, (a,b,c,d,n)
    print("72 exact comparisons with the octahedral Gram determinant.")


def check_additional_grams():
    assert Q**2 == P**3-108*Z**4
    for n in range(1,21):
        degree = 6*n-2
        exponents = list(range(n-5,-1,-4))
        m = len(exponents)
        gram = gram_matrix(basis(degree,exponents,1),degree)
        scale = Fraction(2 * 6**m,prod(comb(degree,e) for e in exponents))
        assert original(n,3,0,3,3)*gram.det() == base_product(n,3,0,0)*scale, n

        degree = 6*n+2
        exponents = list(range(n-3,-1,-4))
        m = len(exponents)
        forms = basis(degree,exponents,1)
        gram = gram_matrix(forms,degree)
        product = -conjectured_product(n+1)/2
        scale = Fraction(6**m,prod(comb(degree,e) for e in exponents))
        assert product*gram.det() == base_product(n,5,2,0)*scale, n
    print("40 exact comparisons for the two additional Gram formulas.")


def falling(n, k):
    return prod(range(n-k+1,n+1))


def differential_matrix(forms, degree, exponents, multiplier, d, above, below):
    weights = [(k[0], int(v)) for k,v in multiplier.terms() if v]
    columns = []
    for j, form in enumerate(forms):
        output = {}
        for (k,),coefficient in (form*multiplier).terms():
            for a,w in weights:
                if a <= k and d-a <= degree+d-k:
                    term = int(coefficient)*w*falling(k,a)*falling(degree+d-k,d-a)
                    output[k-a] = output.get(k-a,0) + term
        col = [0]*len(forms)
        for i in reversed(range(len(forms))):
            e = exponents[i]
            c = output.get(e,0)*(-1)**e
            if c:
                assert -above <= i-j <= below, (degree,i,j)
                col[i] = c
                for (k,), value in forms[i].terms():
                    output[k] = output.get(k,0) - c*int(value)
        assert not any(output.values()), (degree,j)
        columns.append(col)
    return Matrix(len(forms),len(forms),lambda i,j:columns[j][i])


def jets(e, s, order):
    p = [
        sum(comb(s,k-h)*comb(k-h,h)*14**(k-2*h)
            for h in range(k//2+1) if k-h <= s)
        for k in range(order+1)
    ]
    return [sum((-1)**a*comb(e,a)*p[i-a] for a in range(min(i,e)+1))
            for i in range(order+1)]


def jet_matrix(degree, exponents, multiplier, d, above, below):
    m = len(exponents)
    polynomial = [int(multiplier.nth(4*k)) for k in range(d//4+1)]
    local = [jets(e,(degree-6*e)//8,above+below) for e in exponents]
    columns = []
    for j, e in enumerate(exponents):
        weighted = [
            sum(w*local[j][h-k] for k,w in enumerate(polynomial) if k <= h)
            for h in range(above+below+1)
        ]
        col = [0]*m
        high = min(j+below,m-1)
        for i in range(high,max(j-above,0)-1,-1):
            delta = i-j
            value = 0
            for k,w in enumerate(polynomial):
                h = k-delta
                if h >= 0 and weighted[h]:
                    u = e+4*h
                    value += w*falling(u,4*k)*falling(degree+d-u,d-4*k)*weighted[h]
            col[i] = value - sum(col[h]*local[h][h-i] for h in range(i+1,high+1))
        columns.append(col)
    return Matrix(m,m,lambda i,j:columns[j][i])


def check_banded():
    cases = [(0,2,3,-1,2,4,P*Q,20,6,5), (1,3,6,0,4,3,Q,12,4,3)]
    for a,b,c,g,offset,shift,multiplier,d,above,below in cases:
        for n in [*range(1,25), 33, 42]:
            degree = 6*n+offset
            exponents = list(range(n-1-a,-1,-4))
            forms = basis(degree,exponents,0)
            m = len(exponents)
            operator = differential_matrix(forms,degree,exponents,multiplier,d,above,below)
            assert operator == jet_matrix(degree,exponents,multiplier,d,above,below), (n,a)
            adjoint_scale = Fraction(factorial(degree),factorial(degree+d))**m
            binomial_scale = prod(Fraction(comb(degree+d,e),comb(degree,e)) for e in exponents)
            known_factor = original(n+shift,3,0,3,3)/ (2*8**comb(n+shift,2))
            assert original(n,a,b,c,g) == (base_product(n,a,b,c-a)*known_factor*binomial_scale
                * adjoint_scale*operator.det()), (n,a,b,c,g)
    print("52 exact determinant, bandwidth, and fixed-order jet checks.")


def check_pentadiagonal():
    cases = [(2,2,1,2,0,1), (3,5,2,5,1,1), (5,3,0,3,3,2)]
    for r in [*range(13),20,32]:
        exponents = list(range(r,-1,-4))
        m = len(exponents)
        products = []
        for s,(shift,a,b,c,g,factor) in enumerate(cases):
            n = r+shift
            degree = 6*r+12+8*s
            value = original(n,a,b,c,g)
            weight = prod(comb(degree,e) for e in exponents)
            products.append(factor*6**m*base_product(n,a,b,c-a)/(weight*value))
        for s in range(2):
            degree = 6*r+12+8*s
            forms = basis(degree,exponents,1)
            op = differential_matrix(forms,degree,exponents,P,8,2,2)
            adjoint_scale = Fraction(factorial(degree),factorial(degree+8))**m
            assert products[s]*adjoint_scale*op.det() == products[s+1], (r,s)
    print("30 exact comparisons with the two pentadiagonal products.")


def check_size_shift():
    for n in range(1,27):
        assert original(n,0,6,11,-1) * base_product(n+1,1,3,5) == (
            original(n+1,1,3,6,0) * base_product(n,0,6,11)
        ), n
    print("26 exact cross-multiplied comparisons for the size shift.")


if __name__ == "__main__":
    check_reduction()
    check_corollaries()
    check_krawtchouk()
    check_octahedral()
    check_additional_grams()
    check_banded()
    check_pentadiagonal()
    check_size_shift()
