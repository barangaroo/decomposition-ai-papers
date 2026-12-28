"""Second, independent check of the pentagon certificate with 6x6 Hermitian matrices over Z[sqrt(-3)].

An element a + b*sqrt(-3) is stored as (a, b). For every leaf of certificate.json the program
builds three times the Hermitian matrix of the weighted sum of forms, with the sign tables
taken from the cyclic rules of Section 3.3 (no coordinates), and computes its six leading
principal minors by the permutation expansion. It also checks the Fourier values used in
Section 3.2. No floating point, no sampled vectors. Python 3.10 or later, standard library.
Usage: python3 check_hermitian.py [--mutate]
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import sys
from pathlib import Path
import json
from itertools import permutations

zero = (0, 0)


def plus(a, b):
    return (a[0]+b[0], a[1]+b[1])


def adj(a):
    return (a[0], -a[1])


def mult(a, b):
    x, y = a
    z, t = b
    return (x*z - 3*y*t, x*t + y*z)


def scale(k, z):
    return (k*z[0], k*z[1])


def subtract(a, b):
    return plus(a, scale(-1, b))


def indicator(i):
    return [(int(j == i), 0) for j in range(6)]


def diff(i, j):
    return [subtract(a, b) for a, b in zip(indicator(i), indicator(j))]


def chosen(i, j, k, ears):
    """P(i,j,k): positive orientation of (v_i - v_j, v_i - v_k) in the type with these ear centers."""
    if i == 5:                      # a cyclic permutation moves the point 5 to the last place
        i, j, k = j, k, i
    elif j == 5:
        i, j, k = k, i, j
    if k != 5:                      # three hull vertices: negative exactly for a clockwise triple
        return (k-i) % 5 < (j-i) % 5
    d = (j-i) % 5
    if d in (3, 4):                 # reverse the two hull indices and change the sign
        return not chosen(j, i, 5, ears)
    return d == 2 and (i+1) % 5 in ears


def add_outer(H, m, u, v):
    for i in range(6):
        for j in range(6):
            H[i][j] = plus(H[i][j], mult(m, mult(adj(u[i]), v[j])))


def area(H, k, u, v):
    # 3k (2/sqrt3) Im(conj(u) v) = k( -sqrt(-3) u*v + sqrt(-3) v*u ) as a Hermitian matrix
    add_outer(H, (0, -k), u, v)
    add_outer(H, (0, k), v, u)


def square(H, k, u):
    add_outer(H, (k, 0), u, u)


def minor(H, r):
    result = zero
    for p in permutations(range(r)):
        m = (1, 0)
        for j in range(r):
            m = mult(m, H[j][p[j]])
        parity = sum(x > y for i, x in enumerate(p) for y in p[i+1:]) % 2
        result = plus(result, scale(1 - 2*parity, m))
    return result


def leaf_matrix(L, path, ears):
    """Three times the Hermitian matrix of the weighted form at a leaf."""
    assert len(L) == 31 + len(path) and all(type(k) is int and k >= 0 for k in L)
    H = [[zero]*6 for _ in range(6)]
    m = 0
    for i in range(6):
        for j in range(6):
            if j == i:
                continue
            c = [mult((3, 2), b) for b in indicator(i)]          # 3 z e_i, 3z = 3 + 2 sqrt(-3)
            for k in range(6):
                if k != i and k != j and chosen(i, j, k, ears):
                    c = [subtract(a, scale(3, b)) for a, b in zip(c, diff(i, k))]
            area(H, L[m], diff(i, j), c)
            m += 1
    for i in range(5):
        square(H, 3*L[30], indicator(i))
        square(H, -9*L[30], diff(i, (i+1) % 5))
    for w, (j, U, V) in zip(L[31:], path, strict=True):
        h = (1 if j % 2 == 0 else -1)*w
        k = 6*(4 if j < 4 else 1)*w
        square(H, k, U)
        square(H, k, V)
        if j <= 1:
            square(H, 42*h, U)
            square(H, -42*h, V)
        elif j <= 3:
            add_outer(H, (42*h, 0), U, V)
            add_outer(H, (42*h, 0), V, U)
        else:
            area(H, 6*h, U, V)
    assert all(H[i][j] == adj(H[j][i]) for i in range(6) for j in range(6))
    return H


def leaves(root, ears):
    """Yield (weights, path) for every leaf; path entries are (child index, U, V)."""
    stack = [(root, [])]
    while stack:
        n, path = stack.pop()
        if set(n) == {'weights'}:
            yield n['weights'], path
        else:
            assert set(n) == {'coeffs', 'children'} and len(n['children']) == 6
            real, imag = n['coeffs']
            assert len(real) == len(imag) == 2
            U, V = [list(zip(x, y, strict=True)) for x, y in zip(real, imag, strict=True)]
            assert len(U) == len(V) == 6 and all(type(v) is int for z in U+V for v in z)
            for j in reversed(range(6)):
                stack.append((n['children'][j], path + [(j, U, V)]))


def check(root, ears):
    a = splits = 0
    for L, path in leaves(root, ears):
        H = leaf_matrix(L, path, ears)
        for r in range(1, 7):
            value, imag = minor(H, r)
            assert imag == 0 and value > 0, (r, value, imag)
        a += 1
    splits = (a - 1)//5
    assert a == 5*splits + 1
    return a, splits


def mode_check():
    """Mode k of Section 3.2 with x = 2 zeta^k: conj(d) w has sqrt(-3)-part 12 p_k/sqrt3 = (0,0,0,0,24,24),
    and w/(3d) = (z-1+zeta^k)/(1-zeta^{2k}) equals 1/3 and -1/3 for k = 1, 2."""
    roots = [(2, 0), (1, -1), (-1, -1), (-2, 0), (-1, 1), (1, 1)]
    for k, x in enumerate(roots):
        d = subtract((2, 0), roots[(2*k) % 6])          # 2(1 - zeta^{2k})
        w = plus((0, 4), scale(3, x))                   # 6(z - 1 + zeta^k), since 6(z-1) = 4 sqrt(-3)
        assert mult(adj(d), w)[1] == [0, 0, 0, 0, 24, 24][k]
        if k in (1, 2):
            assert w == scale(1 if k == 1 else -1, d)


if __name__ == '__main__':
    mode_check()
    a, b, c = json.loads(Path(__file__).with_name("certificate.json").read_text())
    if '--mutate' in sys.argv:
        c['children'].pop()
    res = [check(a, ()), check(b, (0,)), check(c, (0, 1))]
    assert res == [(1, 0), (1, 0), (26, 5)], res
    print("HERMITIAN OK: (leaves, six-way splits) per order type = (1, 0), (1, 0), (26, 5);"
          " 168 leading minors in Z[sqrt(-3)], all real and positive; scaled Fourier values 12p_k/sqrt3 = (0,0,0,0,24,24)")
