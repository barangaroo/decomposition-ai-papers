"""Independent recomputation, edge cases and negative controls. Standard library."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from functools import reduce
from itertools import permutations, product
from math import gcd
from pathlib import Path
import subprocess
import sys
import check


def cyclic():
    b = (1, 7, 16, 20, 23, 24, 25)
    h = sorted(set(range(29)) - {0} - {(-x) % 29 for x in b})
    assert tuple(h) == check.H and b == check.B
    table = [(x, 0) for x in b] + [(-x, 3) for x in h] + [(0, 1)]
    # In Z[X]/(1+X+...+X^28), reduce X^28 after X^29=1.
    traces = {}
    for i in range(29):
        co = [0]*29
        for j in range(29):
            co[(i*j) % 29] += 1
        rem = [c - co[28] for c in co[:-1]]
        assert rem[1:] == [0]*27 and rem[0] in (0, 29)
        traces[i] = rem[0] // 29
    target = {(28, 28, 28)}
    for i, j in product(range(7), repeat=2):
        target.update(permutations((i, j, h.index((b[i] + b[j]) % 29) + 7)))
    result = set()
    for i, j, l in product(range(29), repeat=3):
        (a, u), (c, v), (d, w) = table[i], table[j], table[l]
        val = traces[(a + c + d) % 29]
        assert u + v + w >= 3 or not val
        if val and u + v + w == 3:
            result.add((i, j, l))
    assert result == target and len(result) == 148
    # Seven binomials in the order used in the paper.
    rules = ((1, 7, 24), (23, 1, 16), (25, 1, 20), (7, 20, 23),
             (16, 7, 25), (20, 16, 24), (24, 23, 25))
    assert all((2*x-y-z) % 29 == 0 for x, y, z in rules)
    for mask in range(1, 127):
        s = {x for i, x in enumerate(b) if mask & (1 << i)}
        assert any((x in s) != (y in s and z in s) for x, y, z in rules)
    a = [[(2*(x == i) - (y == i) - (z == i)) for i in b[1:]] for x, y, z in rules[:6]]
    out = 0
    for perm in permutations(range(6)):
        t = 1
        for i, j in enumerate(perm):
            t *= a[i][j] * (-1)**sum(k > j for k in perm[:i])
        out += t
    assert abs(out) == 29
    return len(result)


def monomials(n, k):
    if n == 1:
        yield (k,)
    else:
        for i in range(k+1):
            for tail in monomials(n-1, k-i):
                yield (i,) + tail


def values(exps, point):
    out = []
    for powers in exps:
        val = 1
        for x, k in zip(point, powers):
            if k:
                val *= x**k
        out.append(val)
    return out


def shift(u, v, t):
    return [x + t*y for x, y in zip(u, v)]


def derivative(exps, u, v):
    # 12 times the exact directional derivative, valid in degrees up to four.
    plus = values(exps, shift(u, v, 1))
    minus = values(exps, shift(u, v, -1))
    upper = values(exps, shift(u, v, 2))
    lower = values(exps, shift(u, v, -2))
    return [8*(x-y) - z + w for x, y, z, w in zip(plus, minus, upper, lower)]


def signed_rows(points):
    # Each row is the directional derivative for one coordinate of one point.
    exps = list(monomials(8, 3))
    assert len(exps) == 120
    basis = [[int(j == i) for j in range(8)] for i in range(8)]
    return [derivative(exps, x, e) for x in points for e in basis]


def sign(rows):
    """Eliminate by positive integer scaling and divide out row contents."""
    a = [list(row) for row in rows]
    s = 1
    for j in range(len(a)):
        k = next((i for i in range(j, len(a)) if a[i][j]), None)
        if k is None:
            return 0
        if k != j:
            s *= -1
            a[k], a[j] = a[j], a[k]
        if a[j][j] < 0:
            s *= -1
            a[j] = [-x for x in a[j]]
        u = a[j][j]
        for i in range(j+1, len(a)):
            v = a[i][j]
            if v:
                w = [u*x - v*y for x, y in zip(a[i][j+1:], a[j][j+1:])]
                g = reduce(gcd, w, 0)
                if not g:
                    return 0
                a[i][j+1:] = [x//g for x in w]
    return s


def span(rows, p):
    """Incrementally extend a basis, reducing from the last column."""
    out = {}
    for row in rows:
        u = [x % p for x in row]
        while u:
            if u[-1] == 0:
                u.pop()
                continue
            j = len(u) - 1
            if j not in out:
                inv = pow(u[-1], p-2, p)
                out[j] = [(x*inv) % p for x in u]
                break
            q = u[-1]
            u = [(x - q*y) % p for x, y in zip(u, out[j])]
            assert not u.pop()
    return out


def orth(rows, p):
    n = len(rows[0])
    basis = span(rows, p)
    ans = []
    for k in range(n):
        if k not in basis:
            v = []
            for j in range(n):
                if j not in basis:
                    v.append(int(j == k))
                else:
                    v.append(-sum(x*y for x, y in zip(v, basis[j])) % p)
            assert all(sum(x*y for x, y in zip(v, row)) % p == 0 for row in rows)
            ans.append(v)
    return ans


def small_det(a, p):
    # Subset expansion along successive rows.
    vals = {0: 1}
    for row in a:
        new = {}
        for mask, val in vals.items():
            for j, x in enumerate(row):
                if (mask >> j) & 1:
                    continue
                key = mask | (1 << j)
                s = -1 if bin(mask >> j).count("1") % 2 else 1
                new[key] = (new.get(key, 0) + s*val*x) % p
        vals = new
    return vals[(1 << len(a))-1]


def factor_test(fixed, a, b, p):
    """A second irreducibility test using fixed vectors of Frobenius."""
    # Project out 112 constant rows. The moving 8-by-8 determinant is
    # proportional to the full determinant over this field.
    comp = orth(fixed, p)
    assert len(comp) == 8
    def projected(t):
        block = signed_rows([shift(a, b, t)])
        return [[sum(u*v for u, v in zip(x, z)) % p for z in comp] for x in block]
    samples = [small_det(projected(t), p) for t in range(18)]
    diffs = samples
    f, basis = [0]*17, [1]
    for i in range(17):
        for j, x in enumerate(basis):
            f[j] = (f[j] + diffs[0]*x) % p
        den = pow(i+1, p-2, p)
        basis = [(x - i*y)*den % p for x, y in zip([0]+basis, basis+[0])]
        diffs = [(y-x) % p for x, y in zip(diffs, diffs[1:])]
    assert diffs == [0] and f[16]
    for i, z in enumerate(samples):
        assert sum(v*pow(i, j, p) for j, v in enumerate(f)) % p == z
    f = [z*pow(f[-1], p-2, p) % p for z in f]
    # Square-free test via the Sylvester matrix.
    df = [(i+1)*x % p for i, x in enumerate(f[1:])]
    syl = [[0]*i + f + [0]*(14-i) for i in range(15)]
    syl += [[0]*i + df + [0]*(15-i) for i in range(16)]
    assert len(span(syl, p)) == 31
    basis = [1]+[0]*15
    rows = []
    for j in range(16):
        rows.append([x - (i == j) for i, x in enumerate(basis)])
        for _ in range(p):
            basis = [(x - basis[-1]*z) % p for x, z in zip([0]+basis, f[:-1])]
    assert len(span(rows, p)) == 15
    return f


def jets(x, y, k, p):
    s = list(monomials(7, k))
    return [[t % p for t in row] for row in [values(s, y[0])] +
            [r for u, w in zip(x[1:], y[1:]) for r in (values(s, u), derivative(s, u, w))]]


def independent(rows):
    assert len(rows) == 16 and all(len(r) == 8 for r in rows)
    assert rows[0] == [1] + [0]*7
    assert all(r[0] == 1 for r in rows[:-1]) and rows[-1][0] == 0
    assert all(-7 <= a <= 7 for r in rows for a in r)
    p, t = 10009, 7684
    for q in (79, 107, p):
        assert all(q % d for d in range(2, q))
    a, b = rows[-2:]
    fixed = signed_rows(rows[:-2])
    # The reversed monomial order is an even permutation on 120 entries.
    assert sign(fixed + signed_rows([a])) == -1
    assert sign(fixed + signed_rows([shift(a, b, 1)])) == 1
    f = factor_test(fixed, a, b, 79)
    factor_test(fixed, a, b, 107)
    supplied = (26, 40, 66, 73, 46, 23, 23, 14, 25, 64, 6, 42, 76, 27, 37, 69, 2)
    assert tuple(2*x % 79 for x in f) == supplied
    u = rows[:-2] + [shift(a, b, t)]
    full = fixed + signed_rows([u[-1]])
    ker = orth(list(zip(*full)), p)
    assert len(ker) == 1
    w, = ker
    plus = signed_rows([shift(a, b, t+1)])
    minus = signed_rows([shift(a, b, t-1)])
    extra = [sum((x-y)*z for x, y, z in zip(c, d, w[-8:])) % p
             for c, d in zip(zip(*plus), zip(*minus))]
    assert len(span(full + [extra], p)) == 120
    x = [r[1:] for r in u]
    y = [w[j+1:j+8] for j in range(0, 120, 8)]
    assert len(span(jets(x, y, 1, p), p)) == 7
    q2 = orth(jets(x, y, 2, p), p)
    assert len(q2) == 7 and len(span(jets(x, y, 4, p), p)) == 29
    idx = {s: i for i, s in enumerate(monomials(7, 5))}
    base = list(monomials(7, 2))
    products = []
    for q in q2:
        for m in monomials(7, 3):
            row = [0]*len(idx)
            for z, r in zip(q, base):
                row[idx[tuple(i+j for i, j in zip(r, m))]] = z
            products.append(row)
    assert (len(products), len(idx)) == (588, 462)
    assert len(span(zip(*products), p)) == 433
    return (len(ker), len(q2), len(idx)-433)


def negative_controls(rows):
    tests = 0
    def reject(fn, *args):
        nonlocal tests
        try:
            fn(*args)
        except AssertionError:
            tests += 1
        else:
            raise AssertionError("Corruption not detected")
    # A change invisible to all four modular tests must fail over the integers.
    for i, j, value in ((0, 2, 79*107*10007*10009), (0, 3, 1),
                        (4, 0, 0), (15, 0, 1), (6, 7, 8)):
        changed = [r[:] for r in rows]
        changed[i][j] = value
        reject(independent, changed)
    reject(check.cyclic, check.B[:-1])
    reject(check.cyclic, check.B[:-1] + (1,))
    reject(check.cyclic, check.B, check.H[:-1] + (0,))
    reject(check.cyclic, check.B, check.H, (0, 2, 1))
    reject(check.cyclic, check.B, check.H, (0, 3, 2))
    reject(check.irreducible, [0, 1]+[0]*14+[1], 79)
    reject(check.irreducible, [1]+[0]*15+[0], 79)
    reject(check.special, rows, 10007, 9168)
    reject(check.special, rows, 10005, 9167)
    bad = [r[:] for r in rows]
    bad[3][4] += 1
    reject(check.special, bad, 10007, 9167)
    reject(check.special, rows[:-2] + [rows[-2], [0]*8], 10007, 9167)
    p = 10007
    x, y = check.special(rows, p, 9167)
    assert len(check.kernel(check.evaluate((x, y), 3, p), p)) == 84-28
    reject(check.hilbert, (x, [[0]*7] + y[1:]), p)
    reject(check.hilbert, (x, y[:5] + [[0]*7] + y[6:]), p)
    reject(check.hilbert, (x[:2] + [x[1]] + x[3:], y), p)
    assert check.det([[0, 1], [1, 0]]) == -1 and check.det([[1, 2], [2, 4]]) == 0
    assert sign([[1, 2], [2, 4]]) == 0 and sign([[0, 1], [1, 0]]) == -1
    return tests


def refusal():
    for name in ("check", "stress"):
        for command in ([name+".py"], ["-c", "import "+name]):
            proc = subprocess.run([sys.executable, "-O", *command], capture_output=True,
                                  text=True, cwd=Path(__file__).resolve().parent)
            assert proc.returncode != 0 and "Verification requires assertions." in proc.stderr


if __name__ == "__main__":
    assert cyclic() == 148
    print("Cyclotomic traces and 126 excluded supports agree.")
    data = [list(map(int, r.split())) for r in Path(__file__).with_name("rows.txt").read_text().splitlines()]
    assert independent(data) == (1, 7, 29)
    print("Irreducible modulo 79 and 107. The ranks agree at 7684 modulo 10009.")
    assert negative_controls(data) == 19
    refusal()
    print("Rejected 19 mutations and checked optimized execution and import refusal.")

