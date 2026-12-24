"""Independent tuple and polynomial calculations, with negative controls."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from itertools import product
from math import prod
from pathlib import Path
import subprocess
import sys

import check  # Used only for negative controls and boundary checks.


def span(rows, p):
    """Sparse echelon form with pivots chosen from the right."""
    assert p > 1 and all(p % k for k in range(2, p))
    basis = {}
    for row in rows:
        v = {i: a % p for i, a in row.items() if a % p}
        while v:
            i = max(v)
            a = v.pop(i)
            if i not in basis:
                basis[i] = {j: (x*pow(a, p-2, p)) % p for j, x in v.items()}
                break
            for j, x in basis[i].items():
                r = (v.get(j, 0)-a*x) % p
                if r:
                    v[j] = r
                else:
                    v.pop(j, None)
    return len(basis)


def table(d, corrupt=False, order=None):
    assert d in (3, 4)
    axes = [[1, 0], [1, -1, 0], [1, -1, 0], [1, -1, 0]] if d == 3 else [[1, 0]]*5
    pts = [g for g in product(*axes) if any(g)]
    A = [tuple(x) for x in zip(*pts)]
    if d == 3:
        A += [tuple(t*t for t in a) for a in A[1:]]
        A += [tuple(x*y for x, y in zip(A[i], A[j])) for i in range(4) for j in range(i)]
    r, v = len(pts), len(A)
    assert (r, v) == ((53, 13) if d == 3 else (31, 5))
    if corrupt:
        A[2] = A[1]
    weights = []
    for x in pts:
        denom = prod(t-u for axis, t in zip(axes, x) for u in axis if u != t)
        assert 8 % denom == 0
        weights.append(-8 // denom)
    # The product of the node derivatives at zero can have either sign.
    mass = sum(weights)
    assert mass != 0 and all(weights)
    assert len(set(A)) == v and span((dict(enumerate(a)) for a in A), 103) == v
    count = 0
    for j in range(1, d+1):
        masks = {}
        for word in product(range(v), repeat=j):
            row = tuple(prod(values) for values in zip(*(A[i] for i in word)))
            assert sum(a*b for a, b in zip(weights, row)) == 0
            masks.setdefault(row, []).append(word)
            count += 1
        assert span((dict(enumerate(a)) for a in masks), 103) == len(masks)
        if j == d-1:
            assert len(masks) == r-1-v
            nz = 1+d*sum(map(len, masks.values()))
            # Linearize all equal-row identities at each of the r points.
            def diff(word, k):
                out = {}
                for l, a in enumerate(word):
                    rest = word[:l]+word[l+1:]
                    out[a] = out.get(a, 0)+prod(A[b][k] for b in rest)
                return out
            tested = []
            for k in range(r) if order is None else order:
                tested.append(pts[k])
                rows = []
                for group in masks.values():
                    ref = diff(group[0], k)
                    for word in group[1:]:
                        v1 = diff(word, k)
                        for i, value in ref.items():
                            v1[i] = v1.get(i, 0)-value
                        rows.append(v1)
                assert span(rows, 103) == v-1
            assert sorted(tested) == sorted(pts) and len(set(tested)) == r
        if j == d:
            assert len(masks) == r-1
    return count, nz, r


def univariate(length, degree, p):
    """Reduce 1, t, ..., t^degree by the monic node polynomial."""
    poly = [1]
    for i in range(length):
        poly = [(x-i*y) % p for x, y in zip([0]+poly, poly+[0])]
    assert poly[0] == 0 and poly[1] and poly[-1] == 1
    out = [[1]+[0]*(length-1)]
    for _ in range(degree):
        a = out[-1]
        out.append([(x-a[-1]*b) % p for x, b in zip([0]+a[:-1], poly)])
    for i, a in enumerate(out):
        assert all((sum(c*z**k for k, c in enumerate(a))-z**i) % p == 0 for z in range(length))
    return out


def rectangle(d, width, height):
    p = 103
    u = univariate(width, 2*d, p)
    v = univariate(height, 3*d, p)
    ranks = {}
    for j in range(1, d+1):
        def rows():
            for left in range(j+1):
                for x in range(left, 2*left+1):
                    for y in range(j-left, 3*(j-left)+1):
                        assert not u[x][-1] or not v[y][-1]
                        yield {(i, k): a*b for i, a in enumerate(u[x]) if a
                               for k, b in enumerate(v[y]) if b}
        ranks[j] = span(rows(), p)
    assert ranks[1] == 5 and ranks[d] == width*height-2
    assert ranks[d-1] == width*height-7
    return tuple(ranks.values())


def reject():
    cases = 0
    def must_fail(fn, *args):
        nonlocal cases
        try:
            fn(*args)
        except AssertionError:
            cases += 1
        else:
            raise AssertionError("mutation accepted")
    must_fail(table, 3, True)
    must_fail(table, 4, True)
    must_fail(table, 2)
    repeated = list(range(30)) + [0]
    must_fail(check.small, 4, (1, 1, 1, 1, 1), 1, repeated)
    must_fail(table, 4, False, repeated)
    must_fail(check.small, 3, (1, 1, 1, 1), 1)
    must_fail(check.small, 4, (1, 1, 1, 1), 1)
    must_fail(check.small, 3, (3, 2, 2), 2)
    must_fail(check.small, 4, (2, 2, 1), 1)
    must_fail(check.small, 3, (0, 2, 2, 2, 1), 2)
    must_fail(check.grid, 3, 3)
    must_fail(check.grid, 3, 5)
    must_fail(check.grid, 2, 3)
    must_fail(check.grid, 3, 4, 49)
    must_fail(rectangle, 6, 5, 11)
    must_fail(rectangle, 6, 6, 10)
    must_fail(span, [], 1001)
    assert span([{0: 1, 1: 1}, {0: 2, 1: 2}, {}], 103) == 1
    assert check.rank([[0, 0], [0, 1], [0, 1], [1, 0]], 1009) == 2
    for name in ("check", "stress"):
        for cmd in ([name+".py"], ["-c", "import "+name]):
            proc = subprocess.run([sys.executable, "-O", *cmd], capture_output=True, text=True,
                                  cwd=Path(__file__).resolve().parent)
            assert proc.returncode and "Verification requires assertions." in proc.stderr
    return cases


if __name__ == "__main__":
    assert table(3) == (2379, 508, 53) and table(4) == (780, 501, 31)
    print("Independent counts agree. Tangent ranks 12 at 53 labels and 4 at 31 labels modulo 103.")
    a = rectangle(6, 6, 11)
    b = rectangle(11, 10, 20)
    assert a == (5, 14, 28, 46, 59, 64)
    assert b == (5, 14, 28, 47, 71, 100, 133, 163, 182, 193, 198)
    print("Polynomial remainders confirm the grid ranks modulo 103.")
    assert reject() == 17
    print("Rejected 17 mutations and refused optimized execution and import.")
