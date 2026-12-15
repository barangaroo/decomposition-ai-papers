"""Generate four optimal symmetric seven-term-input convolutions over F5.

Run as a script to write the JSON in the same directory. Inputs and outputs
use coefficients in ascending powers of X. Each term [a,c] adds (a.u)(a.v)c.
"""
from itertools import product
from pathlib import Path
import json


def field_product(a, b, modulus=5):
    n = len(a)
    v = [0]*(2*n-1)
    for i, u in enumerate(a):
        for j, w in enumerate(b):
            v[i+j] += u*w
    for j in range(2*n-2, n-1, -1):
        if n == 2:  # s² = 2
            v[j-n] += 2*v[j]
        elif n == 6:  # z⁶ = -(1 + z + ... + z⁵)
            for i in range(n):
                v[j-n+i] -= v[j]
    return [w % modulus for w in v[:n]]


def matrix_product(a, b, modulus=5):
    return [[sum(s*t for s,t in zip(row,col)) % modulus for col in zip(*b)] for row in a]


def inverse(matrix, modulus=5):
    n = len(matrix)
    rows = [list(row)+[int(i==j) for j in range(n)] for i,row in enumerate(matrix)]
    for j in range(n):
        pivot = next(i for i in range(j,n) if rows[i][j] % 5)
        rows[j], rows[pivot] = rows[pivot], rows[j]
        factor = pow(rows[j][j], -1, modulus)
        rows[j] = [factor*u % modulus for u in rows[j]]
        for i in range(n):
            if i != j:
                rows[i] = [(u-rows[i][j]*v) % modulus for u,v in zip(rows[i],rows[j])]
    return [row[n:] for row in rows]


def evaluation(x, y, order, modulus=5):
    x_powers = [[1]+[0]*(len(x)-1)]
    for _ in range(order//2):
        x_powers.append(field_product(x_powers[-1], x, modulus))
    xy = [field_product(y, w, modulus) for w in x_powers[:(order-3)//2+1]]
    return list(map(list, zip(*(x_powers+xy))))


def on_curve(x, y, modulus=5):
    cube = field_product(x, field_product(x, x, modulus), modulus)
    return field_product(y, y, modulus) == [(a+3*b) % modulus for a,b in zip(cube, x)]


def lift_point(point, h):
    """Fix x, successively lift y. The only rational point with y=0 is (0,0)."""
    x, y = point
    precision = 5
    if not any(y):
        assert not any(x)
        return x, y
    derivative = [(2*u) % 5 for u in y]
    basis = [[int(i==j) for j in range(len(y))] for i in range(len(y))]
    matrix = list(zip(*(field_product(derivative, e) for e in basis)))
    derivative_inverse = inverse(matrix)
    for _ in range(1,h):
        higher = precision*5
        cube = field_product(x, field_product(x, x, higher), higher)
        square = field_product(y, y, higher)
        residual = [(a+3*b-c) % higher for a,b,c in zip(cube,x,square)]
        assert all(v % precision == 0 for v in residual)
        digit = matrix_product(derivative_inverse, [[v//precision] for v in residual])
        y = [u + precision*d[0] for u,d in zip(y,digit)]
        precision = higher
    assert on_curve(x,y,precision)
    return x, y


def schemes(h=1, twists=None):
    modulus = 5**h
    points = [([x],[y]) for x,y in product(range(5), repeat=2) if on_curve([x],[y])]
    points = [lift_point(point,h) for point in points]
    degree_two = lift_point(([1,2], [1,4]), h)
    degree_six = lift_point(([0,0,0,0,1,2], [3,1,3,4,0,2]), h)
    assert len(points) == 9

    def all_places(order):
        rows = [evaluation(x, y, order, modulus)[0] for x,y in points]
        # At infinity take the leading x^(order/2) coefficient.
        rows.append([int(j==order//2) for j in range(order)])
        return rows + evaluation(*degree_two, order, modulus)

    def at_output(order):
        return evaluation(*degree_six, order, modulus)

    inputs = matrix_product(all_places(6), inverse(at_output(6), modulus), modulus)
    inputs.append([(a+b) % modulus for a,b in zip(inputs[-2],inputs[-1])])
    karatsuba = [[int(i==j) for j in range(13)] for i in range(10)]
    karatsuba.extend([[0]*10+[1,2,0], [0]*10+[-1,-1,1]])
    output = matrix_product(at_output(12), inverse(all_places(12), modulus), modulus)
    output = matrix_product(output, karatsuba, modulus)

    formulas = {}
    exponent = pow(7, -1, 4*5**(h-1))
    for twist in range(1,5) if twists is None else twists:
        assert twist % 5 != 0
        c = pow(twist, exponent, modulus)
        assert pow(c, 7, modulus) == twist % modulus
        powers = [[1,0,0,0,0,0]]
        for _ in range(6):
            powers.append(field_product(powers[-1], [0,c,0,0,0,0], modulus))
        crt = [[pow(c,j,modulus) for j in range(7)]] + list(map(list,zip(*powers)))
        left = [crt[0]] + matrix_product(inputs, crt[1:], modulus)
        block = [[1]+[0]*13] + [[0]+row for row in output]
        right = matrix_product(inverse(crt, modulus), block, modulus)
        formulas[twist] = [[a,list(w)] for a,w in zip(left,zip(*right))]
    return formulas


if __name__ == '__main__':
    path = Path(__file__).with_name("f5_twisted_rank14.json")
    path.write_text(json.dumps(schemes(), separators=(',',':'))+'\n')
    print(path.name)
