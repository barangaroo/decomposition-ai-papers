"""A net of quadrics for a cubic in ten variables. Standard Python 3.9+."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from itertools import combinations, product
from check import CUBIC, echelon, slices

PAIRS = tuple(combinations(range(7), 2))
AXES = tuple(product(range(7), repeat=2))
COORD = tuple(product(PAIRS, repeat=2))


def restrictions(n):
    """Each column label of the input is a signed sum of coordinate inputs."""
    assert n in (10, 11)
    a = [[(i, 1)] for i in range(7)]
    b = [[(i, 1)] for i in range(7)]
    if n == 10:
        a[5].append((8, 1))
        for i, j in ((2, 7), (5, 9), (6, 8)):
            b[i].append((j, -1))
    else:
        for i, j in ((3, 8), (5, 10), (4, 9), (2, 7)):
            b[i].append((j, 1))
    return a, b


def cubic(n):
    f = dict(CUBIC)
    for i in range(1, n-6):
        f[0, i, i+6] = 1
    if n == 10:
        f[0, 4, 7] = 1
        f[0, 5, 8] = -1
    a, b = restrictions(n)
    return [[[sum(u*v*f.get(tuple(sorted((i, j, k))), 0)
                  for i, u in a[r] for j, v in b[s]) for s in range(7)]
             for r in range(7)] for k in range(n)]


def grouped():
    """Use the single slot and a shifted list on the first pair."""
    z = slices()
    shifts = {4: 11, 2: 9, 6: 7}
    return [[[z[i][j][k]+(z[i][shifts[j]][k] if j in shifts else 0)
              for j in range(7)] for i in range(7)] for k in range(14)]


def wedge(t):
    """Rows of the double exterior product, one for each pair of pairs."""
    for (i, j), (u, v) in COORD:
        row = {}
        for k, m in enumerate(t):
            for a, b, val in ((i, u, m[j][v]), (j, v, m[i][u]),
                              (j, u, -m[i][v]), (i, v, -m[j][u])):
                if val:
                    row[49*k+7*a+b] = val
        yield row


def selected(t, expected):
    rows = list(wedge(t))
    pivots = echelon(rows, record=True)
    assert len(pivots) == expected > 413
    use = pivots[:414]
    cols = {j for i, j in use}
    assert len(cols) == 414
    assert echelon({j: a for j, a in rows[i].items() if j in cols} for i, _ in use) == 414


def solve_constraints(t, p):
    """Pivot across the 441 variables, keeping the first independent equations."""
    equations = [{} for _ in range(49*len(t))]
    for j, col in enumerate(wedge(t)):
        for i, a in col.items():
            equations[i][j] = a
    basis = {}
    for equation in equations:
        d = {k: v % p for k, v in equation.items() if v % p}
        while d:
            i = min(d)
            if i not in basis:
                inv = pow(d[i], -1, p)
                basis[i] = {k: v*inv % p for k, v in d.items()}
                break
            c = d[i]
            for j, v in basis[i].items():
                w = (d.get(j, 0)-c*v) % p
                if w:
                    d[j] = w
                else:
                    d.pop(j, None)
    assert len(basis) == 411
    free = sorted(set(range(441)) - set(basis))
    assert len(free) == 30
    for z in (2, 3, 5):
        x = [0]*441
        for i, j in enumerate(free):
            x[j] = pow(z, i, p)
        for j in sorted(basis, reverse=True):
            x[j] = -sum(v*x[k] for k, v in basis[j].items()) % p
        assert not any(sum(v*x[k] for k, v in eq.items()) % p for eq in equations)
        yield x


def quadric(x):
    """Use the symmetric matrix of twice a linear combination of minors."""
    q = [[0]*49 for _ in range(49)]
    for ((i, j), (u, v)), a in zip(COORD, x):
        q[7*i+u][7*j+v] = q[7*j+v][7*i+u] = a
        q[7*i+v][7*j+u] = q[7*j+u][7*i+v] = -a
    return q


def times(a, b, p):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(r, c)) % p for c in cols] for r in a]


def net(t, p=101):
    v = [[pow(i, j, p) for j in range(37)] for i in range(1, 50)]
    return [times(list(zip(*v)), times(quadric(x), v, p), p)
            for x in solve_constraints(t, p)]


def inverse(a, p):
    """Ordinary elimination. A singular evaluation can be omitted."""
    n = len(a)
    m = [r+[int(i == j) for j in range(n)] for i, r in enumerate(a)]
    for i in range(n):
        if not m[i][i]:
            j = next((j for j in range(i+1, n) if m[j][i]), None)
            if j is None:
                return None
            m[i], m[j] = m[j], m[i]
        d = pow(m[i][i], -1, p)
        u = m[i] = [v*d % p for v in m[i]]
        for j in range(n):
            if i != j and m[j][i]:
                s = m[j][i]
                m[j] = [(x-s*y) % p for x, y in zip(m[j], u)]
    return [r[n:] for r in m]


def adjugate_span(triple, p=101):
    x, y, z = triple
    n = len(x)
    assert all(len(a) == n and all(len(r) == n for r in a) for a in triple)
    assert all(a[i][j] == a[j][i] for a in triple for i, j in combinations(range(n), 2))
    dim = n*(n+1)//2
    pivots = {}
    for a, b in product(range(p), range(12)):
        c = (a**5+b) % p
        m = [[(u+a*v+c*w) % p for u, v, w in zip(*rs)] for rs in zip(x, y, z)]
        inv = inverse(m, p)
        if inv is None:
            continue
        # At invertible evaluations the inverse differs from the adjugate by a scalar.
        row = [v for i, r in enumerate(inv) for v in r[i:]]
        while row:
            skip = next((i for i, v in enumerate(row) if v), len(row))
            row = row[skip:]
            if not row:
                break
            j = dim-len(row)
            if j not in pivots:
                d = pow(row[0], -1, p)
                pivots[j] = [v*d % p for v in row]
                break
            d = row[0]
            row = [(v-d*u) % p for v, u in zip(row, pivots[j])]
        if len(pivots) == dim:
            return dim
    return len(pivots)


def main():
    selected(grouped(), 421)
    selected(cubic(11), 417)
    print("The grouped quintic and the eleven-variable cubic give 421 and 417 modulo 101. Both chosen minors have size 414.")
    t = cubic(10)
    assert echelon(wedge(t)) == 411
    assert adjugate_span(net(t)) == 703
    print("The ten-variable cubic gives 411. The 37 by 37 net gives 703 independent cofactors modulo 101.")


if __name__ == "__main__":
    main()
