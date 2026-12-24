"""Independent construction by multiplication, reversed elimination and inverse updates."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from itertools import product, combinations
from stress import rational_rank, multiplication, refusal
import net

P = 103


def project(n):
    """Build the input lists in the algebra using dual basis vectors 7 through 12."""
    tab = multiplication(14)
    if n < 14:
        # Use the graded generators e_i instead of the w_i in the quintic.
        tab[0][1][1] = tab[1][0][1] = tab[1][1][0] = 0

    def basis(i):
        return {i: 1}
    x, y, z = ([basis(i) for i in range(d)] for d in (7, 7, n))
    if n == 10:
        # z7 = v1+v4, z8 = v2-v5, z9 = v3.
        z[7][10] = 1
        z[8][11] = -1
        x[5] = {5: 1, 8: 1, 11: -1}
        y[2] = {2: 1, 7: -1, 10: -1}
        y[5] = {5: 1, 9: -1}
        y[6] = {6: 1, 8: -1, 11: 1}
    elif n == 11:
        y[2][7] = y[3][8] = y[4][9] = y[5][10] = 1
    else:
        assert n == 14
        y[2][9] = y[4][11] = y[6][7] = 1

    def entry(i, j, k):
        if min(i, j, k) >= 7:
            return 0
        i, j, k = sorted((i, j, k))
        return tab[i][j][k]
    return [[[sum(s*t*u*entry(i, j, k) for i, s in l.items()
                  for j, t in m.items() for k, u in r.items())
              for m in y] for l in x] for r in z]


def exterior_columns(t):
    """Action on one domain vector at a time. Keep oriented pair labels."""
    for m in t:
        for i, j in product(range(7), repeat=2):
            out = {}
            for a, b in product(range(7), repeat=2):
                if a == i or b == j or not m[a][b]:
                    continue
                key = tuple(sorted((i, a))+sorted((j, b)))
                out[key] = m[a][b] if (a-i)*(b-j) > 0 else -m[a][b]
            yield out


def huge_rank(t):
    """Solve over Q and verify the primary choice of a nonzero 414-minor."""
    keys = [u+v for u, v in product(combinations(range(7), 2), repeat=2)]
    columns = list(exterior_columns(t))
    rank = rational_rank(columns)
    pivots = net.echelon(net.wedge(t), record=True)[:414]
    keep = {keys[i] for i, _ in pivots}
    assert len(keep) == 414
    assert rational_rank({k: v for k, v in columns[j].items() if k in keep}
                         for _, j in pivots) == 414
    return rank


def dependencies(t):
    """Find relations between gradients of minors, a different net modulo 103."""
    rows = {}
    for h, col in enumerate(exterior_columns(t)):
        for key, a in col.items():
            rows.setdefault(key, {})[h] = a
    keys = list(reversed(sorted(u+v for u, v in
                                product(combinations(range(7), 2), repeat=2))))
    basis = {}
    for k, key in enumerate(keys):
        d = dict(rows.get(key, {}))
        d[-k-1] = 1
        while max(d) >= 0:
            i = max(d)
            if i not in basis:
                scale = pow(d[i], -1, P)
                basis[i] = {j: val*scale % P for j, val in d.items()}
                break
            q = basis[i]
            mult = d[i]
            d = {j: v for j in d.keys() | q.keys()
                 if (v := (d.get(j, 0)-mult*q.get(j, 0)) % P)}
        else:
            yield {keys[-j-1]: v for j, v in d.items()}


def trial_matrices(t):
    dep = list(dependencies(t))
    assert len(dep) == 30
    # Compression by 38 row vectors in 49 coordinates.
    u = [[pow(3*i+1, j+3, P) for i in range(49)] for j in range(38)]
    for a in (9, 11, 13):
        h = [[0]*49 for _ in range(49)]
        for d in dep:
            h = [[(a*b) % P for b in row] for row in h]
            for (i, j, k, l), val in d.items():
                h[7*i+k][7*j+l] += val
                h[7*j+l][7*i+k] += val
                h[7*j+k][7*i+l] -= val
                h[7*i+l][7*j+k] -= val
        for r in t:
            vec = sum(r, [])
            assert all(sum(v*w for v, w in zip(row, vec)) % P == 0 for row in h)

        def apply(mat):
            return [[sum(a*b for a, b in zip(x, row)) % P for x in u] for row in mat]
        q = apply(zip(*apply(h)))
        assert all(len(r) == 38 for r in q) and len(q) == 38
        assert all(q[i][j] == q[j][i] for i, j in combinations(range(38), 2))
        yield q


def sweep(a):
    """Symmetric principal pivot transforms. Success returns minus the inverse."""
    n = len(a)
    m = [r[:] for r in a]
    for k in range(n):
        if not m[k][k]:
            return None
        h = pow(m[k][k], -1, P)
        row = m[k][:]
        for i in range(n):
            if i == k:
                continue
            c = h*row[i] % P
            m[i] = [(x-c*y) % P for x, y in zip(m[i], row)]
            m[i][k] = c
        m[k] = [x*h % P for x in row]
        m[k][k] = -h % P
    return m


def cofactors(triple):
    x, y, z = triple
    # Each successful value is a nonzero scalar times the cofactor matrix.
    n = len(x)
    piv = {}
    for b, k in product(range(30), range(P)):
        a = (pow(k, 7, P)+b) % P
        q = [[(u+a*v+k*w) % P for u, v, w in zip(*r)] for r in zip(x, y, z)]
        w = sweep(q)
        if w is None:
            continue
        assert all((sum(u*v for u, v in zip(q[i], w[i]))+1) % P == 0 for i in range(n))
        if not piv:
            for i, j in product(range(n), repeat=2):
                assert sum(u*v for u, v in zip(q[i], w[j])) % P == -int(i == j) % P
        v = [a for i, row in enumerate(w) for a in row[:i+1]]
        while v:
            if not v[-1]:
                v.pop()
                continue
            if len(v) not in piv:
                piv[len(v)] = v
                break
            h = piv[len(v)]
            a, c = h[-1], v[-1]
            v = [(a*u-c*w) % P for u, w in zip(v[:-1], h[:-1])]
        if len(piv) == n*(n+1)//2:
            break
    return len(piv)


def main():
    a, b, t = project(14), project(11), project(10)
    assert a == net.grouped() and b == net.cubic(11) and t == net.cubic(10)
    assert huge_rank(a) == 421 and huge_rank(b) == 417
    assert rational_rank(exterior_columns(t)) == 411
    print("Over Q the three exterior ranks are 421, 417 and 411. Both fixed 414-minors are nonzero.")
    assert cofactors(list(trial_matrices(t))) == 741
    print("A different 38 by 38 net gives 741 independent cofactors modulo 103.")
    # Corrupt the extra slices and repeat a parameter. Each change must fail.
    assert rational_rank(exterior_columns(t[:-1])) < 411
    assert rational_rank(exterior_columns(b[:7])) < 414
    m = [[1, 0, 1], [0, 1, 1], [1, 1, 1]]
    assert cofactors([m, m, m]) == 1
    assert sweep([[1, 1], [1, 1]]) is None
    refusal(("net", "stress_net"))
    print("The projections, degenerate test net, singular inverse and optimized execution were checked.")


if __name__ == "__main__":
    main()
