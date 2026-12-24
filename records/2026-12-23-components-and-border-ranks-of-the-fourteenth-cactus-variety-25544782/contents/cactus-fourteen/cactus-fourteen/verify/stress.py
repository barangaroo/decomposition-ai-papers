"""Independent tests based on the algebra, with mutations of the certificates."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction as Q
from functools import reduce
from itertools import combinations, combinations_with_replacement, product, permutations
from math import gcd, prod
from pathlib import Path
import subprocess
import sys

import check


def rational_rank(columns):
    """Column reduction over Q using primitive integer vectors, pivoting from the end."""
    basis = {}
    for column in columns:
        d = {i: x for i, x in column.items() if x}
        while d:
            pivot = max(d)
            div = reduce(gcd, d.values())
            if div > 1:
                d = {i: x//div for i, x in d.items()}
            if pivot not in basis:
                basis[pivot] = d
                break
            top = basis[pivot]
            a, b = top[pivot], d[pivot]
            d = {i: v for i in set(top) | set(d)
                 if (v := a*d.get(i, 0) - b*top.get(i, 0))}
    return len(basis)


def exact_det(matrix):
    """Rational Crout-style pivoting by column operations."""
    columns = [list(map(Q, col)) for col in zip(*matrix)]
    value = Q(1)
    for i in range(len(columns)):
        j = next(k for k in range(i, len(columns)) if columns[k][i])
        if j != i:
            columns[i], columns[j] = columns[j], columns[i]
            value *= -1
        a = columns[i]
        value *= a[i]
        for b in columns[i+1:]:
            c = b[i]/a[i]
            if c:
                for k in range(i, len(a)):
                    b[k] -= c*a[k]
    return value


def affine_test():
    # Reconstruct by signed positions rather than the row-array data.
    signed = [(1, 2, -6), (2, 3, -5, 6), (2, 5, 7), (3, 4, 5, -7),
              (-1, 4, 7), (1, -3, 4, 6), (1, -2, 3, 7), (-4, 5, 6)]
    rows = [tuple(int(i in e)-int(-i in e) for i in range(1, 8)) for e in signed]
    assert tuple(rows) == check.ROWS
    keep = [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19,
            21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 35, 36, 37, 38, 39, 45]
    test = []
    for r in keep:
        v, k = rows[r//7], r % 7
        test.append([sum(v[m[(a+1) % 3]]*v[m[(a+2) % 3]] for a in range(3) if m[a] == k)
                     for m in combinations(range(7), 3)])
    assert exact_det(test) == 2304
    for i in range(7):
        rows.append(tuple(int(i == j) for j in range(7)))

    points = [tuple(Q(v, sum(x)) for v in x[:6]) for x in rows]
    assert len(set(points)) == 15
    weights = [(-1 if i < 8 else 4)*sum(x)**2 for i, x in enumerate(rows)]
    assert all(weights)
    terms = [m for j in range(4) for m in combinations_with_replacement(range(6), j)]
    assert len(terms) == 84
    for m in terms:
        if len(m) <= 2:
            assert sum(w*prod(x[j] for j in m) for x, w in zip(points, weights)) == 0
    # Weight variations and affine coordinate variations of actual moments.
    jac = []
    for x, w in zip(points, weights):
        for j in range(-1, 6):
            col = {}
            for m in terms:
                if j == -1:
                    val = prod(x[k] for k in m)
                elif j in m:
                    rest = list(m)
                    rest.remove(j)
                    val = w*m.count(j)*prod(x[k] for k in rest)
                else:
                    continue
                assert (val*216).denominator == 1
                col[m] = int(val*216)
            jac.append(col)
    assert len(jac) == 105 and rational_rank(jac) == 84


def products():
    # Write the annihilator from its explicit quadratic relations.
    quadrics = ["13", "16", "22", "25", "26", "34", "44", "45", "11",
                "33-14", "15+36", "23-56", "24+55", "35-46", "12-66"]
    def read(word):
        return {tuple(sorted((int(word[j]), int(word[j+1])))):
                -1 if j and word[2] == "-" else 1 for j in range(0, len(word), 3)}
    q = [read(s) for s in quadrics]
    assert rational_rank(q) == 15
    for poly in q:
        for i in range(1, 7):
            assert sum(b*check.CUBIC.get(tuple(sorted(a+(i,))), 0)
                       for a, b in poly.items()) == 0
    def times(x, y):
        out = {}
        for u, a in x.items():
            for v, b in y.items():
                m = tuple((u+v).count(i) for i in range(1, 7))
                out[m] = out.get(m, 0)+a*b
        return out
    assert rational_rank(times(a, b) for a, b in combinations_with_replacement(q, 2)) == 120
    # The Fermat cubic fails the same test.
    monomials = [{(i, j): 1} for i in range(1, 7) for j in range(i+1, 7)]
    assert rational_rank(times(a, b) for a, b in
                         combinations_with_replacement(monomials, 2)) < 120


def multiplication(r):
    """Index 0 is the local unit, 1..6 lifts, 7..12 duals, 13 the socle."""
    assert r >= 14
    def blank():
        return [[0]*r for _ in range(r)]
    mats = [blank() for _ in range(7)]
    for i in range(r):
        mats[0][i][i] = 1
    for j in range(1, 7):
        mats[j][j][0] = mats[j][13][j+6] = 1
        for k in range(14, r):
            mats[j][k][k] = (k-13) if j == 1 else 0
    mats[1][13][1] = 1
    for term in ["124", "-155", "233", "356", "466"]:
        for i, j, k in set(permutations(map(int, term.strip("-")))):
            mats[i][k+6][j] = -1 if term[0] == "-" else 1
    exchange = [13]+list(range(7, 13))+list(range(1, 7))+[0]+list(range(14, r))
    b = [[m[i][:] for i in exchange] for m in mats]
    # w1^2 is the socle, so the Frobenius Gram matrix has one extra 1.
    for x, m in zip(b, mats):
        x[1] = [u+v for u, v in zip(x[1], m[1])]
        assert all(x[i][j] == x[j][i] for i in range(r) for j in range(r))
    return b


def columns(b, sym):
    """Perturb one matrix unit at a time and collect full ordered outputs."""
    r = len(b[0])
    for i in range(1, 7):
        for a, c in product(range(r), repeat=2):
            # V_i = E_ac. For symmetric test U_i = E_ca.
            right = {}
            left = {}
            for j in range(7):
                if i == j:
                    continue
                pair = (min(i, j), max(i, j))
                s = 1 if i < j else -1
                for x in range(r):
                    val = b[j][a][x] if sym else b[j][x][a]
                    if val:
                        right[pair+(x, c)] = -s*val
                    if b[j][a][x]:
                        left[pair+(c, x)] = s*b[j][a][x]
            if sym:
                for k, val in left.items():
                    right[k] = right.get(k, 0)+val
                yield right
            else:
                yield right
                yield left


def compare_and_restrict(b, sym, size):
    """Rational check of the fixed selected minor in the independent matrix."""
    r = len(b[0])
    direct = list(check.linear_rows(b, sym))
    picks = check.echelon(direct, record=True)[:size]
    rows = {i for i, _ in picks}
    cols = {j for _, j in picks}
    assert len(rows) == len(cols) == size
    addresses = [(i, j, a, c) for i, j in combinations(range(7), 2)
                 for a, c in product(range(r), repeat=2) if not sym or a < c]
    assert len(direct) == len(addresses)
    loc = {addr: k for k, addr in enumerate(addresses)}
    selected = []
    for index, raw in enumerate(columns(b, sym)):
        if sym:
            pos = index
        elif index % 2:
            # E_ca in slot U_i.
            i, rem = divmod(index//2, r*r)
            a, c = divmod(rem, r)
            pos = i*r*r+c*r+a
        else:
            pos = 6*r*r+index//2
        col = {loc[q]: value for q, value in raw.items() if q in loc and value}
        for j, value in col.items():
            assert direct[j].pop(pos) == value
        if pos in cols:
            selected.append({j: x for j, x in col.items() if j in rows})
    assert not any(any(d.values()) for d in direct)
    assert rational_rank(selected) == size


def linear_test():
    for r in (14, 15):
        witness = multiplication(r)
        if r == 14:
            assert witness == check.slices()
        diagonal = [[[int(i == j)*(i+1)**z for i in range(r)] for j in range(r)]
                    for z in range(7)]
        for sym in (True, False):
            threshold = 11*r*(r-1)//2 if sym else 6*r*r+5*r*(r-1)
            if r == 14:
                compare_and_restrict(witness, sym, threshold+1)
            assert rational_rank(columns(witness, sym)) == threshold+8
            assert rational_rank(columns(diagonal, sym)) == threshold
            assert check.echelon(check.linear_rows(witness, sym), 103) == threshold+8
            assert check.echelon(check.linear_rows(diagonal, sym), 103) == threshold
    single = [[[int(i == j == 0) for i in range(14)] for j in range(14)] for _ in range(7)]
    assert rational_rank(columns(single, False)) == 162
    assert rational_rank(columns(single, True)) == 78


def laplace_rows(b):
    """All cubic minors of a 14 by 7 matrix. Cache exterior products of pairs."""
    vec = {(i, j): {k: x for k, x in enumerate(b[j][i]) if x}
           for i, j in product(range(14), range(7))}
    minors = {}
    for i, j in combinations(range(14), 2):
        for u, v in combinations(range(7), 2):
            z = {}
            for a, c, sign in ((u, v, 1), (v, u, -1)):
                for h, x in vec[i, a].items():
                    for k, w in vec[j, c].items():
                        m = (1 << (2*h)) + (1 << (2*k))
                        z[m] = z.get(m, 0)+sign*x*w
            minors[i, j, u, v] = z
    for i, j, k in combinations(range(14), 3):
        for a, c, d in combinations(range(7), 3):
            z = {}
            for u, v, w, sign in ((c, d, a, 1), (a, d, c, -1), (a, c, d, 1)):
                for key, r in minors[i, j, u, v].items():
                    for h, x in vec[k, w].items():
                        m = key+(1 << (2*h))
                        z[m] = z.get(m, 0)+sign*r*x
            yield z


def nonsymmetric():
    def shear(b):
        # Same independent changes on the left and right of each slice.
        for s in b:
            s[5] = [x+3*y for x, y in zip(s[5], s[7])]
            for row in s:
                row[9] -= row[3]
        assert b[0] != [list(r) for r in zip(*b[0])]
        return b
    for b, r in [(multiplication(14), 1009),
                 ([[[int(i == j)*(i+1)**z for i in range(14)] for j in range(14)]
                   for z in range(7)], 1001)]:
        shear(b)
        assert rational_rank(columns(b, True)) == r
        assert check.echelon(check.linear_rows(b, True), 103) == r


def patterns():
    expected = check.triple_bounds()
    seen = set()
    labelled = 0
    for delta in product(range(2), repeat=3):
        # Index by the vertex opposite each edge.
        if all(delta):
            continue
        for u in product(*(range(3-x) for x in delta)):
            k = {i: 2-u[i]-delta[i] for i in range(3)}
            types = tuple(sorted((delta[i], u[i], k[i]) for i in range(3)))
            base = {i for i in range(3) if not delta[i]}
            # Root at a forced zero and connect free vertices in all possible orders.
            bounds = []
            for order in permutations(set(range(3))-base):
                done = set(base)
                score = 0
                for i in order:
                    score += min(u[3-i-j] for j in done)
                    done.add(i)
                bounds.append(score)
            first = min(bounds)
            second = min(6+k[i]+sum(k[j] for j in range(3) if j != i and u[3-i-j])
                         for i in range(3))
            vals = sorted(k.values())
            third = 1 if vals[0] == 0 else 1+vals[1] if vals[0] == 1 else 5
            assert (first, second, third) == expected[types]
            assert first+second+third <= 13
            seen.add(types)
            labelled += 1
    assert len(seen) == len(expected) == 31 and labelled == 117


def refusal(names=("check", "stress")):
    here = Path(__file__).resolve().parent
    for script, flag in product(names, ("-O", "-OO")):
        for args in ([script+".py"], ["-c", "import "+script]):
            obj = subprocess.run([sys.executable, flag, *args], cwd=here, capture_output=True)
            assert obj.returncode and b"Verification requires assertions" in obj.stderr


def mutations():
    rows = [list(r) for r in check.ROWS]
    rows[0][0] *= -1
    picks = list(check.PICKS)
    picks[0] = "33457"
    f = dict(check.CUBIC)
    f.pop((3, 5, 6))
    g = dict(check.CUBIC)
    g[(1, 2, 4)] *= -1
    bad = check.slices()
    bad[0][0] = [0]*14
    bad2 = check.slices()
    bad2[1:] = [[[0]*14 for _ in range(14)] for _ in range(6)]
    trunc = dict(check.triple_bounds())
    trunc.pop(next(iter(trunc)))
    def compare_cases(o):
        assert o == check.triple_bounds()
    def compare_entry():
        changed = check.slices()
        changed[2][0][0] += 1
        assert changed == multiplication(14)
    def compare_bound():
        compare_and_restrict(multiplication(14), True, 1010)
    corruptions = [
        lambda: check.configuration(rows),
        lambda: check.configuration(check.ROWS[:-1]),
        lambda: check.configuration(picks=picks),
        lambda: check.cubic_certificate(f),
        lambda: check.cubic_certificate(g),
        lambda: check.equations(bad),
        lambda: check.equations(bad2),
        lambda: check.equations(check.slices(check.PAIRS[:-1]+((0, 0),))),
        lambda: compare_cases(trunc),
        compare_entry,
        compare_bound,
    ]
    for i, action in enumerate(corruptions):
        try:
            action()
        except AssertionError:
            continue
        raise AssertionError("missed mutation %d" % (i+1))
    assert len(corruptions) == 11


def main():
    affine_test()
    products()
    print("Over Q the affine moment Jacobian has rank 84 and the product map rank 120.")
    patterns()
    linear_test()
    nonsymmetric()
    assert rational_rank(laplace_rows(multiplication(14))) == 372
    print("The three-minor comparison gives rank 372 over Q. Independent row and column shears preserve the smaller test.")
    print("Checked 117 labelled patterns. Over Q both matrix ranks exceed the diagonal values by 8 for sizes 14 and 15.")
    refusal()
    mutations()
    print("Rejected 11 mutations and checked optimized execution and import refusal.")


if __name__ == "__main__":
    main()
