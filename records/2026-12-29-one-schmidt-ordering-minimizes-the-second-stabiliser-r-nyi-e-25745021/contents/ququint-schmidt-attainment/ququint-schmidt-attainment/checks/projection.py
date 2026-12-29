"""Verify the cyclotomic projection and its third-minor contribution."""
from functools import lru_cache
from itertools import combinations, permutations, product

from flint import fmpz_mat

from model import load
from weyl import canonical, charge, det, dual, monomials, orbits


def labels():
    for q in range(25):
        for m in monomials(2, q):
            if det(*m):
                for sites in combinations(range(5), 3):
                    if sum(sites) % 5 == q//5:
                        yield m, sites


def shear(m):
    return canonical(5*(i//5) + (i + i//5) % 5 for i in m)


def phase(sites):
    return 3*sum(j*j for j in sites) % 5


def verify_projector(data, size):
    den = data['denominator']
    assert type(den) is int and den > 0
    mats = data['numerators']
    assert len(mats) == 4
    for layer in mats:
        assert len(layer) == size
        assert all(len(r) == size and all(type(x) is int for x in r) for r in layer)
    # Order 1, w, w^2, w^3. w^4 = -1-w-w^2-w^3.
    a, b, c, d = map(fmpz_mat, mats)
    assert [x.transpose() for x in (a, b, c, d)] == [a-b, -b, d-b, c-b]
    squares = [fmpz_mat(size, size) for _ in range(5)]
    for i, left in enumerate((a, b, c, d)):
        for j, right in enumerate((a, b, c, d)):
            squares[(i+j) % 5] += left*right
    assert all(squares[i]-squares[4] == den*v for i, v in enumerate((a, b, c, d)))
    assert [sum(layer[i][i] for i in range(size)) for layer in mats] == [360*den, 0, 0, 0]
    return den


# Base nine is injective since a label occurs at most eight times.
DIGITS = [9**j for j in range(25)]


def code(m):
    return sum(DIGITS[j] for j in m)


@lru_cache(None)
def minor_terms(left, right, freq):
    # Expand the three-by-three determinant by permutations. For a
    # neutral monomial the last clock label is forced by the other two.
    out = []
    for w in permutations(right):
        sign = (-1)**sum(a > b for i, a in enumerate(w) for b in w[i+1:])
        for r, t in product(range(5), repeat=2):
            clock = r, t, (freq-r-t) % 5
            mon = sum(DIGITS[5*((i-j) % 5)+v] for i, j, v in zip(left, w, clock))
            exp = 3*sum((i+j)*v for i, j, v in zip(left, w, clock)) % 5
            out.append((mon, exp, sign))
    return out


def contribution():
    data = load('projection')
    basis = list(labels())
    assert len(basis) == 480
    den = verify_projector(data, len(basis))
    matrix = data['numerators']
    pos = {item: i for i, item in enumerate(basis)}
    # We can take one first index per shear orbit if the shear acts
    # covariantly on the coefficients. Verify this before reducing.
    nxt = [pos[shear(m), sites] for m, sites in basis]
    phi = [phase(sites) for _, sites in basis]
    for i, a in enumerate(nxt):
        for j, b in enumerate(nxt):
            c = [layer[i][j] for layer in matrix] + [0]
            shift = (phi[i]-phi[j]) % 5
            assert all(layer[a][b] == c[k-shift]-c[4-shift]
                       for k, layer in enumerate(matrix))
    representatives, tags, _ = orbits()
    encoded = {code(m): k for m, k in tags.items()}
    assert len(encoded) == len(tags)
    out = [[0]*len(representatives) for _ in range(5)]
    seen = set()
    for i, (m, sites) in enumerate(basis):
        if i in seen:
            continue
        x = i
        for _ in range(5):
            assert x not in seen
            seen.add(x)
            x = nxt[x]
        assert x == i
        # z_0 times conjugate(z_m) z_n det M[sites, other].
        leading = 1 + code(dual(m))
        for j, (n, other) in enumerate(basis):
            assert (charge(n)//5-sum(other)) % 5 == 0
            left = leading + code(n)
            coeff = [layer[j][i] for layer in matrix] + [0]
            rot = [coeff[-l:] + coeff[:-l] for l in range(5)]
            for mon, exp, sign in minor_terms(sites, other, (sum(m)-sum(n)) % 5):
                k = encoded[left+mon]
                v = rot[exp]
                out[0][k] += sign*v[0]
                out[1][k] += sign*v[1]
                out[2][k] += sign*v[2]
                out[3][k] += sign*v[3]
                out[4][k] += sign*v[4]
    assert len(seen) == 480
    # Coefficient sums over each orbit, in Z[h] divided by den.
    result = []
    for a, b, c, d, e in zip(*out):
        assert b == e and c == d
        result.append((5*(a-c), 5*(b-c)))
    return result, den
