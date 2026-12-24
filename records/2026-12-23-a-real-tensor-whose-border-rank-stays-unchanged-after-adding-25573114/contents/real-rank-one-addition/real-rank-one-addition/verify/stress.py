"""Independent interpolation, exterior algebra, perturbation and boundary tests."""
if not __debug__:
    raise SystemExit("Verification requires assertions")

import os
import subprocess
import sys
from itertools import combinations
from math import factorial, prod
from pathlib import Path

sys.dont_write_bytecode = True
import check

PTS = tuple(range(1, 22))
EXP = (0, 1, 3, 6, 9, 10, 11)
COEFF = (5, 13, 14, 18, 19, 20)
DEN = factorial(20)


def tables():
    # Direct Lagrange numerators. All columns use the same common denominator.
    data = []
    for x in PTS:
        other = [a for a in PTS if a != x]
        denominator = prod(x-y for y in other)
        assert DEN % denominator == 0
        c = [DEN // denominator] + [0]*20
        for t in other:
            for i in range(20, -1, -1):
                c[i] = (c[i-1] if i else 0) - t*c[i]
        for z in PTS:
            assert sum(a*z**i for i, a in enumerate(c)) == DEN*int(z == x)
        data.append(c)
    return data


def limit_test(tensor, data):
    lhs = [(i, 0) for i in EXP] + [(15, 3), (16, 3), (2, 1)]
    rhs = [(j, 0) for j in COEFF] + [(15, 3), (16, 3), (17, 3), (8, 1)]
    nonzero = 0
    for i, (a, s) in enumerate(lhs):
        for j, (b, t) in enumerate(rhs):
            samples = [x**a * c[b] for x, c in zip(PTS, data)]
            output = 0
            for g in range(21):
                h = {0: 6, 1: 6, 6: 2}.get(g, 0)
                value = sum(samples)
                if s+t < h:
                    assert value == 0
                if s+t > h:
                    value = 0
                if g == 6:
                    expected = int(i == j == 9)
                elif i == 9 or j == 9:
                    expected = 0
                else:
                    expected = tensor[output][i][j]
                assert value == DEN*expected
                nonzero += int(value != 0)
                output += int(g != 6)
                samples = [x*a for x, a in zip(PTS, samples)]
            assert output == 20
    assert nonzero == 283


def dimension(cols, p):
    # Eliminate using bottom pivots, working on the columns as a batch.
    vectors = [[e % p for e in col] for col in cols]
    total = 0
    for row in range(len(vectors[0])-1, -1, -1):
        k = next((k for k, v in enumerate(vectors) if v[row]), None)
        if k is None:
            continue
        a = vectors.pop(k)
        for j, b in enumerate(vectors):
            if b[row]:
                vectors[j] = [(a[row]*u - b[row]*v) % p for u, v in zip(b, a)]
        total += 1
        if not vectors:
            break
    return total


def exterior(u, v):
    return [u[i]*v[j] - v[i]*u[j] for i, j in combinations(range(len(u)), 2)]


def outer(u, v):
    return [s*t for s in u for t in v]


def profiles(data, p, points=PTS, check_wedges=True):
    left = [[pow(x, e, p) for e in EXP] for x in points]
    right = [[c[b] % p for b in COEFF] for c in data]
    products = [outer(u, v) for u, v in zip(left, right)]
    assert len(products) == 21 and dimension(products, p) == 18
    assert dimension([outer(u, u) for u in products], p) == 21
    if check_wedges:
        cols = [outer(exterior(left[i], left[j]), exterior(right[i], right[j]))
                for i, j in combinations(range(21), 2)]
        assert len(cols) == 210
        assert dimension(cols, p) == 150
    done = set()
    for t in points:
        indices = [i for i, x in enumerate(points) if x != t]
        assert len(indices) == 20
        assert dimension([products[i] for i in indices], p) == 18
        for arr, expected in ((left, 13), (right, 12)):
            cols = [[(points[i]**k-t**k)*a for k in (1, 6) for a in arr[i]]
                    for i in indices]
            assert dimension(cols, p) == expected
        for k in (1, 6):
            val = sum((x**k - t**k)*x*x*c[8] for x, c in zip(points, data))
            assert val == (DEN if k == 6 else 0)
        done.add(t)
    assert done == set(PTS)
    return len(done)


def boundary():
    # A zero node and deletion of zero lose a dimension on the left.
    for p in (101, 1009):
        w = [[pow(x, e+k, p) for k in (1, 6) for e in EXP] for x in range(1, 21)]
        assert dimension(w, p) == 12
        # Shifting a rank-two pencil to a rank-one line breaks the hypothesis.
        for a in (0, 1):
            for b in range(p):
                assert dimension([[a, b, 0], [0, a, b]], p) == (2 if a or b else 0)
        assert dimension([[1, 0, 0], [0, 0, 0]], p) == 1


def corruptions(tensor, data):
    num = 0
    def reject(f, *args, **kwargs):
        nonlocal num
        try:
            f(*args, **kwargs)
        except AssertionError:
            num += 1
            return
        raise AssertionError(f"accepted corruption in {f.__name__}")
    reject(check.concrete, PTS[:-1])
    reject(check.concrete, (1,) + PTS[:-1])
    reject(check.concrete, tuple(range(21)))
    reject(check.test_limit, tensor, left=EXP+(15, 17, 2))
    reject(check.test_limit, tensor, right=COEFF+(15, 16, 17, 7))
    reject(check.test_limit, tensor, u=(0,)*7 + (1, 3, 1))
    reject(check.test_limit, tensor, v=(0,)*6 + (3, 3, 3, 2))
    reject(check.test_quadratics, tensor, (101,))
    changed = tensor.copy()
    changed[2] = tensor[3]
    reject(check.test_quadratics, changed)
    reject(check.test_quadratics, changed, iter((101, 1009)))
    tensor[0][7][6] += 1
    reject(limit_test, tensor, data)
    reject(check.test_limit, tensor)
    tensor[0][7][6] -= 1
    bad = [c[:] for c in data]
    bad[1][8] += 1
    reject(limit_test, tensor, bad)
    reject(profiles, bad, 101, check_wedges=False)
    reject(check.test_identity, (0,)*21)
    return num


def optimized_refusal():
    d = Path(__file__).resolve().parent
    for name in ("check", "stress"):
        for args in ([name+".py"], ["-c", "import "+name]):
            run = subprocess.run([sys.executable, "-O", "-B"] + args, cwd=d,
                                 env=dict(os.environ), capture_output=True, text=True)
            assert run.returncode != 0
            assert "Verification requires assertions" in run.stderr


def main():
    data = tables()
    tensor = check.concrete()
    limit_test(tensor, data)
    count = sum(profiles(data, p) for p in (101, 1009))
    assert count == 42
    boundary()
    mutations = corruptions(tensor, data)
    assert mutations == 15
    optimized_refusal()
    print(f"Lagrange sums agree. Exterior rank 150. Checked {count} deletions in two fields.")
    print(f"Rejected {mutations} corruptions and checked boundaries and optimized refusal.")


if __name__ == "__main__":
    main()
