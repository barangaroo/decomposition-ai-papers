"""Exact finite certificates for the fourteenth cactus variety. Python 3.9+."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from itertools import permutations, combinations, combinations_with_replacement as words, product
from math import prod

ROWS = (
    (1, 1, 0, 0, 0, -1, 0),
    (0, 1, 1, 0, -1, 1, 0),
    (0, 1, 0, 0, 1, 0, 1),
    (0, 0, 1, 1, 1, 0, -1),
    (-1, 0, 0, 1, 0, 0, 1),
    (1, 0, -1, 1, 0, 1, 0),
    (1, -1, 1, 0, 0, 0, 1),
    (0, 0, 0, -1, 1, 1, 0),
)
PICKS = ("13457", "1234567", "12346", "1234567", "12356", "12345", "4", "")
CUBIC = {(1, 2, 4): 1, (1, 5, 5): -1, (2, 3, 3): 1, (3, 5, 6): 1, (4, 6, 6): 1}
PAIRS = tuple((0, i) for i in range(7)) + ((2, 4), (1, 4), (2, 3), (1, 2),
                                               (3, 6), (3, 5), (1, 1))


def det(rows):
    """Fraction-free elimination with pivoting."""
    a = [list(row) for row in rows]
    n = len(a)
    assert n and all(len(row) == n for row in a)
    sign = last = 1
    for i in range(n - 1):
        if not a[i][i]:
            j = next((r for r in range(i + 1, n) if a[r][i]), None)
            if j is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign *= -1
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                a[r][c], rem = divmod(a[i][i]*a[r][c] - a[r][i]*a[i][c], last)
                assert rem == 0
        last = a[i][i]
    return sign*a[-1][-1]


def configuration(rows=ROWS, picks=PICKS):
    assert len(rows) == len(picks) == 8 and all(len(x) == 7 and sum(x) for x in rows)
    for a, b in product(range(7), repeat=2):
        assert sum(x[a]*x[b] for x in rows) == 4*(a == b)
    mat = []
    for x, indices in zip(rows, picks):
        for index in indices:
            j = int(index)-1
            mat.append([prod(x[i] for i in term if i != j) if j in term else 0
                        for term in combinations(range(7), 3)])
    assert len(mat) == 35 and det(mat) == 2304


def echelon(rows, p=101, record=False):
    """Sparse row reduction. Entries and pivots are computed in F_p."""
    assert p in (101, 103)
    pivots = {}
    retained = []
    for i, row in enumerate(rows):
        d = {k: a % p for k, a in row.items() if a % p}
        while d:
            j = min(d)
            if j not in pivots:
                v = pow(d[j], -1, p)
                pivots[j] = {k: w*v % p for k, w in d.items()}
                retained.append((i, j))
                break
            s = d[j]
            for k, t in pivots[j].items():
                v = (d.get(k, 0) - s*t) % p
                if v:
                    d[k] = v
                else:
                    d.pop(k, None)
    if record:
        return retained
    return len(retained)


def cubic_certificate(f=CUBIC):
    """The matrix of the quadratic annihilator has a unit pivot per gradient."""
    assert len(f) == 5 and all(tuple(sorted(m)) == m for m in f)
    indices = list(words(range(1, 7), 2))
    gradients = [[f.get(tuple(sorted((i,)+pair)), 0) for pair in indices]
                 for i in range(1, 7)]
    pivot = [indices.index(p) for p in PAIRS[7:13]]
    assert [[row[j] for j in pivot] for row in gradients] == [
        [int(a == b) for a in range(6)] for b in range(6)]
    ker = []
    for i, u in enumerate(indices):
        if i in pivot:
            continue
        q = {u: 1}
        for row, j in zip(gradients, pivot):
            if row[i]:
                q[indices[j]] = -row[i]
        ker.append(q)
    assert len(ker) == 15

    def multiply(a, b):
        out = {}
        for u, s in a.items():
            for v, t in b.items():
                m = tuple(sorted(u+v))
                out[m] = out.get(m, 0) + s*t
        return out
    assert echelon(multiply(a, b) for a, b in words(ker, 2)) == 120


def slices(pairs=PAIRS, f=CUBIC):
    """Read the quintic tensor entries on the indicated two pairs of slots."""
    def entry(m):
        key = tuple(sorted(i for i in m if i))
        return 1 if key == (1, 1) else f.get(key, 0)
    assert len(pairs) == 14
    return [[[entry(u+v+(i,)) for v in pairs] for u in pairs] for i in range(7)]


def linear_rows(matrices, symmetric):
    """One row per scalar output, using upper triangles for skew outputs."""
    r = len(matrices[0])
    n = r*r
    assert len(matrices) == 7 and all(len(b) == r for b in matrices)
    assert all(len(row) == r for b in matrices for row in b)
    def terms(i, j, k, l, sign):
        if i == 0:
            return
        base = (i-1)*n
        for a in range(r):
            if matrices[j][a][l]:
                q = a*r+k if symmetric else k*r+a
                yield base+q, sign*matrices[j][a][l]
            value = matrices[j][a][k] if symmetric else matrices[j][k][a]
            if value:
                yield base+(0 if symmetric else 6*n)+a*r+l, -sign*value

    for i, j in combinations(range(7), 2):
        for k in range(r):
            for l in range(k+1 if symmetric else 0, r):
                row = {}
                for key, value in [*terms(i, j, k, l, 1), *terms(j, i, k, l, -1)]:
                    row[key] = row.get(key, 0) + value
                yield row


def equations(matrices):
    assert abs(det(matrices[0])) == 1
    for symmetric, bound, expected in [(False, 2086, 2094), (True, 1001, 1009)]:
        rows = list(linear_rows(matrices, symmetric))
        piv = echelon(rows, record=True)
        assert len(piv) == expected > bound
        # Isolate the specified nonzero minor, including its column choices.
        chosen = piv[:bound+1]
        cols = {j for i, j in chosen}
        assert len(cols) == bound+1
        minor = ({j: a for j, a in rows[i].items() if j in cols} for i, _ in chosen)
        assert echelon(minor) == bound+1


def three_minors(b):
    """Coefficient rows of the earlier three-minor map, oriented along a pair."""
    assert len(b) == 7 and all(len(z) == 14 for z in b)
    linear = [[[(k, x) for k, x in enumerate(row) if x] for row in z] for z in b]
    signs = [(q, (-1)**sum(q[i] > q[j] for i, j in combinations(range(3), 2)))
             for q in permutations(range(3))]
    for a, c, d in combinations(linear, 3):
        for cols in combinations(range(14), 3):
            row = {}
            for (u, v, w), sign in signs:
                for (i, x), (j, y), (k, z) in product(a[cols[u]], c[cols[v]], d[cols[w]]):
                    key = tuple(sorted((i, j, k)))
                    row[key] = row.get(key, 0)+sign*x*y*z
            yield row


def triple_bounds():
    """All unordered edge types on a triangle with at least one missing constant."""
    types = sorted((d, 2-d-k, k) for d in range(2) for k in range(3-d))
    out = {}
    for triple in words(types, 3):
        d, u, k = map(list, zip(*triple))
        if min(d):
            continue
        if sum(d) == 0:
            linear = 0
        elif sum(d) == 1:
            linear = min(u[:2])
        else:
            linear = min(u[1]+u[2], u[0]+min(u[1:]))
        quad = 6 + min(k[i] + (k[j] if u[l] else 0) + (k[l] if u[j] else 0)
                       for i, j, l in [(0, 1, 2), (1, 2, 0), (2, 0, 1)])
        cubic = (1 if min(k) == 0 else 5 if min(k) == 2 else 3 if sum(k) == 5 else 2)
        out[triple] = (linear, quad, cubic)
    return out


def main():
    configuration()
    print("The 35 by 35 moment minor has determinant 2304.")
    cubic_certificate()
    print("The 15 apolar quadrics give 120 independent products modulo 101.")
    cases = triple_bounds()
    assert len(cases) == 31 and max(map(sum, cases.values())) == 13
    for missing, count, maximum in [(1, 9, 10), (2, 12, 11), (3, 10, 13)]:
        vals = [sum(r) for t, r in cases.items() if sum(1-d for d, u, k in t) == missing]
        assert (len(vals), max(vals)) == (count, maximum)
    print("All 31 missing-constant patterns give dimension at most 13.")
    equations(slices())
    assert echelon(three_minors(slices())) == 372 > 364
    print("The three-minor comparison gives rank 372 modulo 101.")
    print("Matrix ranks modulo 101 are 2094 and 1009. The selected minors have sizes 2087 and 1002.")


if __name__ == "__main__":
    main()
