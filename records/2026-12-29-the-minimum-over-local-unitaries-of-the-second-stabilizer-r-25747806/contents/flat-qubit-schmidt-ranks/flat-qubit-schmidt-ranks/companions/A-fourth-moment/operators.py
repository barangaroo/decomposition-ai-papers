"""Exact dyadic matrix tests with bounded Gaussian values and integral Walsh transforms."""
from itertools import permutations, product

if not __debug__:
    raise SystemExit("Enable assertions.")


def walsh(f):
    if len(f) == 1:
        return f
    n = len(f)//2
    a = walsh(f[:n])
    b = walsh(f[n:])
    return [x+y for x, y in zip(a, b)]+[x-y for x, y in zip(a, b)]


def fourth(a):
    # The missing Pauli phase has unit modulus.
    n = len(a)
    assert all(complex(x).real.is_integer() and complex(x).imag.is_integer() and
               abs(complex(x).real) <= 4096 and abs(complex(x).imag) <= 4096
               for row in a for x in row)
    assert n <= 16 and n & (n-1) == 0
    # Walsh addition is exact on these Gaussian integers. All nonlinear arithmetic
    # in the moment sum is done with arbitrary-precision integers.
    value = sum((int(c.real)**2 + int(c.imag)**2)**2
                for shift in range(n) for c in walsh([a[i][i^shift] for i in range(n)]))
    assert value % n == 0
    return value//n


def xor_count(mu):
    return sum(mu[i]*mu[j]*mu[k]*mu[i^j^k] for i, j, k in product(range(len(mu)), repeat=3))


def monomial(n):
    tests = tied = 0
    for r in range(1, n+1):
        mu = [4]*(r-1) + [3] + [0]*(n-r)
        maximum = xor_count(mu)
        for labels in permutations(range(n), r):
            for p in product(range(4), repeat=r-1):
                a = [[0]*n for _ in range(n)]
                seq = [0]+list(p)
                for i, j in enumerate(labels):
                    a[j][i] = 1j**seq[i]*mu[i]
                value = fourth(a)
                shifts = {i^j for i, j in enumerate(labels)}
                linear = any(all(2*((b & i).bit_count() % 2) == seq[i] for i in range(r))
                             for b in range(n))
                assert value <= maximum
                assert (value == maximum) == (len(shifts) == 1 and linear)
                tied += value == maximum
                tests += 1
    assert n == 4 and tests == 1972 and tied == 44
    print('Four-dimensional partial monomials', tests, 'equalities', tied)


def test(n):
    def frame(shift, inv):
        # Product of a Walsh matrix and a signed phase permutation.
        return [[(1j if inv else -1j)**(((j+shift)**2) % 4)
                 * (-1)**((i & ((j+shift) % n)).bit_count()) for j in range(n)]
                for i in range(n)]

    def paired(u, v, mu):
        return [[sum(a*b.conjugate()*w for a, b, w in zip(row, col, mu))
                 for col in v] for row in u]

    seen = strict = 0
    for i in range(4*n+1):
        mu = [min(4, max(i-4*j, 0)) for j in range(n)]
        baseline = xor_count(mu)*n**4
        for shift in range(4):
            u = frame(0, False)
            v = frame(shift, shift % 2 == 1)
            score = fourth(paired(u, v, mu))
            left = fourth(paired(u, u, mu))
            right = fourth(paired(v, v, mu))
            assert score**2 <= left*right <= baseline**2
            assert shift or score == baseline
            seen += 1
            strict += score < baseline
    assert strict and seen == 4*(4*n+1)
    print('Dimension', n, 'nonnegative and complex operator checks', seen, 'strict', strict)


if __name__ == '__main__':
    monomial(4)
    test(8)
    test(16)
